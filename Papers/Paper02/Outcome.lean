module

public import Papers.Paper02.FourthDrift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats Trials
variable {V W I : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {X Y : Finset V} {U : Finset W} {x y : V} {u v : W} {i k : I}
  {M n m d b : ℝ} {j : ℕ}

variable [Fintype I] [Fintype V] [Fintype W] {F : Board V W I} {S T : Finset I}

variable {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {Φ : ℝ → ℝ}


structure Accurate (F : Board V W I) (P : Draw A)
    (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ) (ω : ∀ i, A i) (δ : ℝ) : Prop where
  lines : ∀ x ∈ kept F.row F.X (P.chosen ω),
    |line (kept F.col F.U (P.chosen ω)) (hat ω) Φ F.n x -
      (1-theta F.M)*P.dist.avg (fun τ => line F.U (hat τ) Φ F.n x)| ≤ δ
  edges : ∀ x ∈ kept F.row F.X (P.chosen ω), ∀ y ∈ kept F.row F.X (P.chosen ω),
    F.H.Adj x y →
    |edge F.G (kept F.col F.U (P.chosen ω)) (hat ω) F.b F.n x y -
      (1-theta F.M)^2*P.dist.avg (fun τ => edge F.G F.U (hat τ) F.b F.n x y)| ≤ δ

structure Outcome (F : Board V W I) (P : Draw A) (w : V → W → ℝ)
    (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ) (j : ℕ) (ω : ∀ i, A i) (δ : ℝ) : Prop where
  positive : 0 < P.dist.mass ω
  free : F.NoClash (P.chosen ω)
  shape : Shape F.H F.G (kept F.row F.X (P.chosen ω)) (kept F.col F.U (P.chosen ω))
    F.M F.d F.b F.n (j+1)
  bound : fourth (hat ω) (kept F.row F.X (P.chosen ω)) (kept F.col F.U (P.chosen ω)) F.n ≤
    fourth w F.X F.U F.n + gamma F.M
  rows : Accurate F P hat Φ ω δ
  cols : Accurate F.rev P (fun τ => flip (hat τ)) Φ ω δ

variable {ω : ∀ i, A i}

namespace Tests

omit [Fintype V] [Fintype W] in
theorem count_safe (h : ∀ i, ¬ (side F P hat Φ i).bad ω) :
    ∀ x ∈ F.X, ¬ Miss P F.M (countOn P F.row (nb F.H F.X x) F.d) ω := by
  intro x hx
  simpa only [side,Sum.elim_inl,row,ite_eq_left hx] using h (.inl x)

theorem precise (hf : F.Valid) (ht : TrialsFor F P) (hw : Update F P w hat Φ)
    (h0 : F.NoClash (P.chosen ω)) (h : ∀ i, ¬ (side F P hat Φ i).bad ω)
    (h' : ∀ i, ¬ (after F P hat Φ i).bad ω) {δ : ℝ} (hd : tolerance F.M ≤ δ) :
    Accurate F P hat Φ ω δ := by
  constructor
  · intro x hx
    have hx' := (mem_kept.mp hx).1
    have ha := h (.inr (.inl x))
    have hb := h' (.inl x)
    simp only [side,after,Sum.elim_inl,Sum.elim_inr,lines,ite_eq_left hx',inside,outside] at ha hb
    have h₀ := (scanLine_local hf hw hx').transfer hf ht hx' hx' h0 ha hb
    rw [scanLine_post,show (scanLine F.U hat Φ F.M F.n x).arity = 1 from rfl,pow_one] at h₀
    have he : (scanLine F.U hat Φ F.M F.n x).total = fun τ => line F.U (hat τ) Φ F.n x :=
      funext fun τ => scanLine_total τ
    rw [he] at h₀
    exact h₀.trans hd
  intro x hx y hy had
  have hx' := (mem_kept.mp hx).1
  have hy' := (mem_kept.mp hy).1
  have he : (x,y) ∈ pairs F.H F.X := mem_pairs.mpr ⟨⟨hx',hy'⟩,had⟩
  have ha := h (.inr (.inr (x,y)))
  have hb := h' (.inr (x,y))
  simp only [side,after,Sum.elim_inr,edges,ite_eq_left he,inside,outside] at ha hb
  have h₀ := (scanEdge_local hf hw hx' hy').transfer hf ht hx' hy' h0 ha hb
  rw [scanEdge_post] at h₀
  have hq : (scanEdge F.G F.U hat F.M F.b F.n x y).total =
      fun τ => edge F.G F.U (hat τ) F.b F.n x y := funext fun τ => scanEdge_total τ
  rw [hq] at h₀
  exact h₀.trans hd

end Tests

/-- Deterministic verification after selecting a successful positive atom. -/
theorem outcome_of_selection (hf : F.Valid)
    (hs : Shape F.H F.G F.X F.U F.M F.d F.b F.n j) (ht : TrialsFor F P)
    (hw : Update F P w hat Φ) {δ : ℝ} (hd : tolerance F.M ≤ δ)
    (hp : 0 < P.dist.mass ω) (he : Tests.successful F P hat Φ ω)
    (hb : fourth (hat ω) F.X F.U F.n ≤ fourth w F.X F.U F.n + gamma F.M) :
    Outcome F P w hat Φ j ω δ := by
  have ha := fun i => he i (Finset.mem_univ _)
  have ho : F.NoClash (P.chosen ω) :=
    no_conflicts (fun i => ha (.inl i))
  have h₁ : ∀ i, ¬ (Tests.side F P hat Φ i).bad ω := fun i => ha (.inr (.inl i))
  have h₂ : ∀ i, ¬ (Tests.side F.rev P (fun τ => flip (hat τ)) Φ i).bad ω :=
    fun i => ha (.inr (.inr (.inl i)))
  refine ⟨hp,ho,next_shape hf ht ho hs (Tests.count_safe h₁) (Tests.count_safe h₂)
    (ha (.inr (.inr (.inr (.inl ()))))),
    (fourth_delete (hat ω) (kept_sub ..) (kept_sub ..) F.n).trans hb,
    Tests.precise hf ht hw ho h₁ (fun i => ha (.inr (.inr (.inr (.inr (.inl i)))))) hd,
    Tests.precise hf.rev ht.rev hw.rev ho.rev h₂
      (fun i => ha (.inr (.inr (.inr (.inr (.inr i)))))) hd⟩

/-- The same positive atom satisfies every estimate in both orientations. -/
theorem round_outcome (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (hs : Shape F.H F.G F.X F.U F.M F.d F.b F.n j) (ht : TrialsFor F P)
    (hw : Update F P w hat Φ) {δ : ℝ} (hd : tolerance F.M ≤ δ) :
    ∃ ω, Outcome F P w hat Φ j ω δ := by
  obtain ⟨ω,hp,he,hb⟩ := Tests.select_outcome hf hr ht hw
  exact ⟨ω,outcome_of_selection hf hs ht hw hd hp he hb⟩

end Papers.Paper02
