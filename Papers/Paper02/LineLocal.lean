module

public import Papers.Paper02.LineSums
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


omit [Fintype V] [Fintype W] in
theorem Update.away (hw : Update F P w hat Φ) (hx : x ∈ F.X) (hu : u ∈ F.U)
    (ha : ¬ F.G.Adj u (F.col i)) (ω : ∀ i, A i) (a : A i) :
    hat ω x u = hat (Function.update ω i a) x u := by
  apply hw.localize x hx u hu ω _
  intro k hk
  have hn : k ≠ i := by
    rintro rfl
    exact ha (Board.mem_linked.mp hk).2.2
  exact (Function.update_of_ne hn _ _).symm

theorem scanLine_local (hf : F.Valid) (hw : Update F P w hat Φ) (hx : x ∈ F.X) :
    (scanLine F.U hat Φ F.M F.n x).Local F x x := by
  have hm := hf.large.pos
  have hn := hf.np
  refine ⟨.inl rfl,fun _ _ => Finset.card_singleton _,fun _ hu => Finset.singleton_subset_iff.mpr hu,
    div_nonneg hm.le hn.le,?_,?_,?_,?_,?_⟩
  · intro u hu ω
    have h := hw.discounted ω x hx u hu
    exact ⟨div_nonneg h.1 hn.le,div_le_div_of_nonneg_right h.2 hn.le⟩
  · change F.U.card * (F.M/F.n) ≤ F.M^2
    rw [hf.um,← mul_div_assoc,div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right hf.mn hm.le,
      mul_le_mul_of_nonneg_right (hf.large.pow (k := 2) (by decide)) hn.le]
  · intro u hu
    have he : (scanLine F.U hat Φ F.M F.n x).incident u = {u} := by
      ext z; simp [Score.incident,scanLine,eq_comm]; rintro rfl; exact hu
    rw [he,Finset.card_singleton,Nat.cast_one,one_mul]
    exact div_le_div_of_nonneg_right (by
      linarith only [hf.large.pow (k := 2) (by decide),hm]) hn.le
  · intro u hu ω τ he
    change Φ (hat ω x u)/_ = Φ (hat τ x u)/_
    exact congrArg (fun a => Φ a / F.n)
      (hw.localize x hx u hu ω τ (fun i hi => he i (F.linked_strip _ _ _ hi)))
  intro i u hu hd ω a
  have hn' : ¬F.G.Adj u (F.col i) := fun t =>
    Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) (mem_nb.mpr ⟨hu,t.symm⟩)
  change Φ (hat ω x u)/_ = Φ (hat _ x u)/_
  rw [hw.away hx hu hn' ω a]

theorem scanEdge_local (hf : F.Valid) (hw : Update F P w hat Φ) (hx : x ∈ F.X) (hy : y ∈ F.X) :
    (scanEdge F.G F.U hat F.M F.b F.n x y).Local F x y := by
  have hm := hf.large.pos
  have hn := hf.np
  have hb := hf.bp
  refine ⟨.inr rfl,?_,?_,show 0 ≤ F.M^2/(F.b*F.n) by positivity,?_,?_,?_,?_,?_⟩
  · intro e he
    exact Finset.card_pair (mem_pairs.mp he).2.ne
  · intro e he
    exact Finset.insert_subset (mem_pairs.mp he).1.1
      (Finset.singleton_subset_iff.mpr (mem_pairs.mp he).1.2)
  · intro e he ω
    have a := hw.range ω x hx _ (mem_pairs.mp he).1.1
    have b := hw.range ω y hy _ (mem_pairs.mp he).1.2
    exact ⟨div_nonneg (mul_nonneg a.1 b.1) (mul_pos hb hn).le,
      div_le_div_of_nonneg_right ((mul_le_mul a.2 b.2 b.1 hm.le).trans_eq (sq _).symm)
        (mul_pos hb hn).le⟩
  · change (pairs F.G F.U).card * (F.M^2/(F.b*F.n)) ≤ F.M^2
    apply (mul_le_mul_of_nonneg_right (pairs_card hf.dg) (by positivity)).trans
    rw [hf.um]
    field_simp
    exact hf.mn
  · intro u hu
    apply (mul_le_mul_of_nonneg_right (pairs_at hf.dg hu)
      (show 0 ≤ F.M^2/(F.b*F.n) by positivity)).trans
    field_simp
    exact le_rfl
  · intro e he ω τ h
    have h₁ := hw.localize x hx _ (mem_pairs.mp he).1.1 ω τ
      (fun i hi => h i (F.linked_strip x y _ hi))
    have h₂ := hw.localize y hy _ (mem_pairs.mp he).1.2 ω τ (fun i hi =>
      h i (mem_tracks.mpr (Finset.mem_union_right _ (Finset.mem_inter.mp hi |>.1 |> mem_tracks.mp))))
    simp only [scanEdge,h₁,h₂]
  intro i e he hd ω a
  have h₁ := (mem_pairs.mp he).1.1
  have h₂ := (mem_pairs.mp he).1.2
  have hn₁ : ¬F.G.Adj e.1 (F.col i) := fun t => Finset.disjoint_left.mp hd
    (Finset.mem_insert_self _ _) (mem_nb.mpr ⟨h₁,t.symm⟩)
  have hn₂ : ¬F.G.Adj e.2 (F.col i) := fun t => Finset.disjoint_left.mp hd
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (mem_nb.mpr ⟨h₂,t.symm⟩)
  simp only [scanEdge,hw.away hx h₁ hn₁ ω a,hw.away hy h₂ hn₂ ω a]

end Papers.Paper02
