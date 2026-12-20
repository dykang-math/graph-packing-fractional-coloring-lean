module

public import Papers.Paper02.Cells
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
theorem exchange_four (X : Finset V) (U : Finset W) (f : V → V → W → W → I → ℝ) :
    (∑ x ∈ X, ∑ y ∈ X, ∑ u ∈ U, ∑ v ∈ U, ∑ i, f x y u v i) =
    ∑ i, ∑ x ∈ X, ∑ y ∈ X, ∑ u ∈ U, ∑ v ∈ U, f x y u v i := by
  simp_rw [Finset.sum_comm (s := U) (t := (Finset.univ : Finset I)),
    Finset.sum_comm (s := X) (t := (Finset.univ : Finset I))]

theorem overlap_total (hf : F.Valid) (hr : Regime F.M F.d F.b F.n) :
    ∑ x ∈ F.X, ∑ y ∈ F.X, ∑ u ∈ F.U, ∑ v ∈ F.U, F.weight (F.overlap x y u v)
      ≤ 4*F.n^2*F.d*F.b^2 := by
  have e (x y u v) : F.weight (F.overlap x y u v) =
      ∑ i, flag (F.multiple x y u v i) * F.q i := by
    simp [Board.weight,Board.overlap,flag,Finset.sum_filter]
  simp_rw [e]
  rw [exchange_four]
  simp only [← Finset.sum_mul]
  apply (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (hf.multiple_sum i) (hf.q0 i))).trans
  rw [← Finset.mul_sum]
  have hu : (∑ i, F.q i) ≤ F.n := hf.total.le.trans hf.mn
  have hn := hf.np
  have hd := hf.dp
  have hb := hf.bp
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left hr.db (show 0 ≤ F.n^2*F.d*F.b by positivity)]

theorem aggregate_small (hr : Regime M d b n) :
    20*M^4*theta M * (4*n^2*d*b^2) ≤ gamma M/2*n^4 := by
  have hm := hr.large.pos
  have hn := hr.np
  have hd := hr.dp
  have h₁ := pow_le_pow_left₀ (mul_nonneg hd.le hr.bp.le) hr.product 2
  have h₂ : 160*M^36 ≤ d := by
    apply le_trans _ hr.low
    rw [show (99:ℕ) = 63+36 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((show 160 ≤ M by linarith only [hr.large.size]).trans (hr.large.pow (by decide))) (by positivity)
  unfold gamma theta
  field_simp
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 160*M^34 by positivity),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg n)]

namespace Tests

theorem conditional_fourth (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ)
    (hp : 0 < P.dist.prob (successful F P hat Φ)) :
    (P.dist.after _ hp).avg (fun ω => fourth (hat ω) F.X F.U F.n) ≤
      fourth w F.X F.U F.n + gamma F.M := by
  let p := P.dist.after _ hp
  let c := 20*F.M^4*theta F.M
  let g := gamma F.M/2
  have hc : 0 ≤ c := by have := hf.large.th; unfold c; positivity
  have hg : 0 ≤ g := by have := hf.large.gam; unfold g; positivity
  have hsum : p.avg (fun ω => raw4 (center (hat ω)) F.X F.U) ≤
      raw4 (center w) F.X F.U + gamma F.M*F.n^4 := by
    simp only [raw4_expansion,Law.avg_sum]
    have hcell (x) (hx : x ∈ F.X) (y) (hy : y ∈ F.X) (u) (hu : u ∈ F.U) (v) (hv : v ∈ F.U) :
        p.avg (cell hat x y u v) ≤ cell4 (center w) x y u v +
          (c * F.weight (F.overlap x y u v) + g) := by
      have h₁ := (abs_le.mp (conditional_cell hf hr ht hw hx hy hu hv hp)).2
      have h₂ := (abs_le.mp (cell_bias hf ht hw hx hy hu hv)).2
      unfold p c g
      linarith only [h₁,h₂]
    apply (Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy =>
      Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (hcell x hx y hy u hu))))).trans
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hf.xm,hf.um]
    apply add_le_add le_rfl
    have ht' := (mul_le_mul_of_nonneg_left (overlap_total hf hr) hc).trans (aggregate_small hr)
    have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf.mp.le hf.mn 4) hg
    unfold g at hpow ⊢
    linarith only [ht',hpow]
  have hn := hf.np
  change p.avg _ ≤ _
  unfold fourth
  simp only [div_eq_mul_inv]
  rw [mul_right,← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ (by positivity),add_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact hsum

theorem select_outcome (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ) :
    ∃ ω, 0 < P.dist.mass ω ∧ successful F P hat Φ ω ∧
      fourth (hat ω) F.X F.U F.n ≤ fourth w F.X F.U F.n + gamma F.M := by
  have hp : 0 < P.dist.prob (successful F P hat Φ) := good_prob hf hr ht hw
  obtain ⟨ω,hω,h⟩ := exists_le_avg (P.dist.after _ hp) fun ω => fourth (hat ω) F.X F.U F.n
  obtain ⟨hs,h₀⟩ := after_support _ hω
  exact ⟨ω,h₀,hs,h.trans (conditional_fourth hf hr ht hw hp)⟩

end Tests

end Papers.Paper02
