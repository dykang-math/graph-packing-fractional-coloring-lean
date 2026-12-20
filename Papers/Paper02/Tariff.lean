module

public import Papers.Paper02.LocalCosts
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


namespace Tests

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem dues_all {J : Type} [Fintype J] (a : J → Notice A) (c : ℝ)
    (hc : ∀ j, (a j).cost S ≤ c) : dues a S ≤ Fintype.card J*c := by
  simpa [dues] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)

theorem after_dues (hf : F.Valid) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ)
    (Φ : ℝ → ℝ) (S : Finset I) :
    dues (after F P hat Φ) S ≤ 2*smallCost F.M := by
  have h : dues (after F P hat Φ) S ≤ Fintype.card (V ⊕ V × V) * price F.M F.n := by
    apply dues_all
    intro j
    rcases j with x|e
    · simp only [after,Sum.elim_inl,lines]
      split
      · exact price_cost ..
      rw [quiet_cost]; exact (price_pos ..).le
    simp only [after,Sum.elim_inr,edges]
    split
    · exact price_cost ..
    rw [quiet_cost]; exact (price_pos ..).le
  rw [Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul,hf.nv] at h
  have h₁ := price_tiny_lower hf.large (hf.dl.trans hf.dn) (show 1 ≤ 4 by decide)
  have h₂ := price_tiny_lower hf.large (hf.dl.trans hf.dn) (show 2 ≤ 4 by decide)
  linarith only [h,h₁,h₂]

theorem size_dues (hf : F.Valid) (P : Draw A) (S : Finset I) :
    dues (fun _ : Unit => size F P) S ≤ smallCost F.M := by
  have h := dues_all (S := S) (fun _ : Unit => size F P) (price F.M F.n)
    (fun _ => price_cost ..)
  simpa using h.trans (by
    simpa using price_tiny_lower hf.large (hf.dl.trans hf.dn) (show 0 ≤ 4 by decide) :
      Fintype.card Unit * price F.M F.n ≤ smallCost F.M)

theorem row_dues (hf : F.Valid) (hr : Regime F.M F.d F.b F.n) (P : Draw A)
    (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ)
    {t : ℝ} (ht : 1 ≤ t) (hc : Cheap F S t) :
    dues (side F P hat Φ) S ≤ 8*t*smallCost F.M := by
  have hm := hf.large.tiny
  rcases hc with h|h
  · exact (side_few hf P hat Φ h).trans
      (by linarith only [mul_le_mul_of_nonneg_right ht hm.le])
  have h1 := side_all hf P hat Φ S
  have h2 := mul_le_mul_of_nonneg_right hr.dense (mul_nonneg hr.dp.le (price_pos F.M F.d).le)
  have h3 := mul_le_mul_of_nonneg_left
    (price_tiny_lower hf.large hr.low (show 2 ≤ 4 by decide)) hr.bp.le
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right h hm.le]

theorem col_dues (hf : F.Valid) (hr : Regime F.M F.d F.b F.n) (P : Draw A)
    (hat : (∀ i, A i) → W → V → ℝ) (Φ : ℝ → ℝ) (S : Finset I) :
    dues (side F.rev P hat Φ) S ≤ 8*smallCost F.M := by
  have h : dues (side F.rev P hat Φ) S ≤ 4*F.n*F.b*price F.M F.b := side_all hf.rev P hat Φ S
  have h1 : F.n ≤ 2*F.b*F.b := hr.dense.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.db (by norm_num)) hr.bp.le)
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hr.bp.le (price_pos F.M F.b).le)
  linarith only [h,h2,price_tiny_lower hf.large hf.bl (show 3 ≤ 4 by decide)]

theorem ledger_tariff (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ) :
    Tariff F (ledger F P hat Φ) := by
  intro S t ht hc
  let flipHat := fun ω => flip (hat ω)
  have hA : dues (after F.rev P flipHat Φ) S ≤ 2*smallCost F.M :=
    after_dues hf.rev P flipHat Φ S
  change dues (Sum.elim (conflictEvent F P) (Sum.elim (side F P hat Φ)
    (Sum.elim (side F.rev P flipHat Φ)
      (Sum.elim (fun _ : Unit => size F P)
        (Sum.elim (after F P hat Φ) (after F.rev P flipHat Φ)))))) S ≤ _
  rw [dues_join,dues_join,dues_join,dues_join,dues_join,budget]
  linarith only [conflict_dues hf P S,row_dues hf hr P hat Φ ht hc,
    col_dues hf hr P flipHat Φ S,size_dues hf P S,after_dues hf P hat Φ S,hA,
    mul_le_mul_of_nonneg_right ht hf.large.tiny.le,hf.large.tiny]

theorem good_prob (hf : F.Valid) (hr : Regime F.M F.d F.b F.n) (ht : TrialsFor F P)
    (hw : Update F P w hat Φ) :
    0 < P.dist.prob (avoid (fun j => (ledger F P hat Φ j).bad) Finset.univ) :=
  (hf.criterion (ledger_ok hf ht hw) (ledger_tariff hf hr P hat Φ)).pos _

end Tests

end Papers.Paper02
