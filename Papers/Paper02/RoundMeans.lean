module

public import Papers.Paper02.LineLoss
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


variable {r : ℝ} {k : ℕ}

/-- The two moment estimates needed before any lines are removed. -/
structure Controlled (F : Board V W I) (P : Draw A) (w : V → W → ℝ)
    (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ) (k : ℕ) : Prop where
  single : ∀ x ∈ F.X, ∀ u ∈ F.U, Φ (w x u) - 2*theta F.M/k*w x u*F.weight (F.linked x u) ≤
    P.dist.avg (fun ω => Φ (hat ω x u))
  pair : ∀ x ∈ F.X, ∀ y ∈ F.X, F.H.Adj x y →
    ∀ u ∈ F.U, ∀ v ∈ F.U, F.G.Adj u v →
      P.dist.avg (fun ω => hat ω x u*hat ω y v) ≤ w x u*w y v

omit [Fintype V] [Fintype W] in
theorem Controlled.rev (h : Controlled F P w hat Φ k) :
    Controlled F.rev P (flip w) (fun ω => flip (hat ω)) Φ k := by
  refine ⟨?_,fun u hu v hv a x hx y hy b => h.pair x hx y hy b u hu v hv a⟩
  intro u hu x hx
  rw [Board.linked_rev]
  exact h.single x hx u hu

theorem Masks.controlled (masks : Masks F r) (hf : F.Valid) (hr : 2 ≤ r)
    (hg : ∀ x ∈ F.X, ∀ u ∈ F.U, OnGrid r k (w x u)) :
    Controlled F (masks.draw hf) w (F.reweight r k w) (discount r k) k :=
  ⟨fun x hx u hu => masks.mean_discount hf hr (hg x hx u hu),
    fun x hx y hy hxy u hu v hv huv =>
      masks.play_pair hf hr (hg x hx u hu) (hg y hy v hv)
        hxy huv (Finset.nodup_toList Finset.univ)⟩

theorem Controlled.edge_mean (h : Controlled F P w hat Φ k) (hf : F.Valid)
    (hx : x ∈ F.X) (hy : y ∈ F.X) (hxy : F.H.Adj x y) :
    P.dist.avg (fun ω => edge F.G F.U (hat ω) F.b F.n x y) ≤ edge F.G F.U w F.b F.n x y := by
  have hn := hf.np
  have hb := hf.bp
  simp only [edge,div_eq_mul_inv]
  rw [mul_right,Law.avg_sum _ (pairs F.G F.U) (fun p ω => hat ω x p.1 * hat ω y p.2)]
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
  intro p hp
  obtain ⟨⟨hu,hv⟩,ha⟩ := mem_pairs.mp hp
  exact h.pair x hx y hy hxy _ hu _ hv ha

theorem Controlled.line_mean (h : Controlled F P w hat Φ k) (hf : F.Valid)
    (hw : InBox F.X F.U w F.M) (hq : Thin F w) (hk : 0 < k)
    (hρ : 128*(F.d*F.b) ≤ (k:ℝ)*F.n) (hx : x ∈ F.X) :
    line F.U w Φ F.n x - theta F.M * worst F.H F.G F.X F.U w F.b F.n x / 16 ≤
      P.dist.avg (fun ω => line F.U (hat ω) Φ F.n x) := by
  let E := worst F.H F.G F.X F.U w F.b F.n x
  have he : 0 ≤ E := worst_nonneg
  have hn := hf.np
  have ht := hf.large.th
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hs := Finset.sum_le_sum (h.single x hx)
  have hc : 2*theta F.M/k * (∑ u ∈ F.U, w x u*F.weight (F.linked x u)) ≤
      theta F.M * E/16 * F.n := by
    apply (mul_le_mul_of_nonneg_left (hf.paired_cost hw hq hx) (by positivity :
      0 ≤ 2*theta F.M/k)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hk']
    change 2*theta F.M*(4*(F.d*F.b)*E) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hρ (mul_nonneg ht.le he)]
  rw [Finset.sum_sub_distrib] at hs
  simp only [mul_assoc (2*theta F.M/k),← Finset.mul_sum] at hs
  simp only [line,div_eq_mul_inv]
  rw [mul_right,Law.avg_sum _ _ (fun u ω => Φ (hat ω x u)),← div_eq_mul_inv _ F.n,← div_eq_mul_inv _ F.n,
    sub_le_iff_le_add,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  unfold E at hc
  linarith only [hc,hs]

end Papers.Paper02
