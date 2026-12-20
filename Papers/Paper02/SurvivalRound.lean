module

public import Papers.Paper02.Rescale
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

open Papers.Shared
variable {B : Arena V W} {s s' : Stage V W} {Φ : ℝ → ℝ} {Q : V → W → ℝ} {e : V ≃ W}


variable [Fintype V] [Fintype W]

section
variable [Fintype I] {F : Board V W I} {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {ω : ∀ i, A i}

omit [Fintype V] [Fintype W] in
theorem Update.mean_line (h : Update F P w hat id) (hx : x ∈ F.X) :
    P.dist.avg (fun ω => line F.U (hat ω) id F.n x) = line F.U w id F.n x := by
  simp only [line,div_eq_mul_inv,id_eq]
  rw [mul_right,Law.avg_sum _ _ (fun u ω => hat ω x u)]
  exact congrArg (· * F.n⁻¹) (Finset.sum_congr rfl fun u hu => h.mean x hx u hu)

omit [Fintype V] [Fintype W] in
theorem Accurate.ample (ha : Accurate F P hat id ω (tolerance F.M)) (hm : Large F.M)
    (h : Update F P w hat id) (hr : Ample F.X F.U w F.M F.n j) :
    Ample (kept F.row F.X (P.chosen ω)) (kept F.col F.U (P.chosen ω)) (hat ω) F.M F.n (j+1) := by
  intro x hx
  have e := (mem_kept.mp hx).1
  have he := (abs_le.mp (ha.lines x hx)).1
  rw [h.mean_line e] at he
  rw [time_succ,Nat.cast_add,Nat.cast_one]
  linarith only [he,hm.tolerance_le,hm.sig,mul_le_mul_of_nonneg_left (hr x e) hm.step.le,
    mul_nonneg hm.th.le (mul_nonneg (Nat.cast_nonneg j) hm.sig.le)]

end

theorem Survival.step (h : Survival B s j) (hb : B.Valid) (hj : j < last B.M)
    (hρ : B.d*B.b ≤ (1-2/B.M)*B.n) :
    ∃ t, Next s t ∧ Survival B t (j+1) := by
  obtain ⟨Q,hq,hcap⟩ := h.matrix hb hj.le
  have hw := hb.window hj.le h.core.shape
  have ⟨hq',hpos⟩ := (h.prepare hb hj.le).support hw hw.large.fee hcap
  let F := B.board s.X s.U Q
  have hf : F.Valid := hb.board hj.le h.core.shape hq hq'
  have hg : BudgetOK F j := fun _ hx _ hu => h.linked_mass hb hj.le hf hcap hρ hx hu
  have ha := rescale_update hf hf.trials hg h.budget
  obtain ⟨ω,ho⟩ := matrix_outcome hb hj h.core.shape hq hq' hf.trials ha le_rfl
  obtain ⟨z,hn,hc⟩ := h.core.commit hf hpos ho
    (fun _ hx _ hu => rescale_permitted hf hf.trials hg ω hx hu)
  have hr := rescale_budget hf hf.trials hg h.budget ω
  refine ⟨_,hn,hc,?_,ho.rows.ample hw.large ha h.rows,ho.cols.ample hw.large ha.rev h.cols⟩
  intro x hx u hu
  exact hr x (mem_kept.mp hx).1 u (mem_kept.mp hu).1

theorem polynomial_process (hb : B.Valid) (hρ : B.d*B.b ≤ (1-2/B.M)*B.n) :
    Packs B.H B.G :=
  run_rounds hb (Survival B) (survival_initial hb) (fun _ hj _ h => h.step hb hj hρ)
    (fun _ h => (h.prepare hb le_rfl).finish hb)

end Papers.Paper02
