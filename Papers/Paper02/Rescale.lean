module

public import Papers.Paper02.Survival
public import Papers.Paper02.Silence
public import Papers.Shared.Probability.FiniteSimplex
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


theorem Board.Valid.amount (hf : F.Valid) (i : I) :
    theta F.M*F.q i ∈ Set.Icc (0:ℝ) (1/2) :=
  ⟨mul_nonneg hf.large.th.le (hf.q0 i),
    (mul_le_of_le_one_right hf.large.th.le (hf.one i)).trans hf.large.th_le⟩

def Board.Valid.coins (hf : F.Valid) : Draw (fun _ : I => Bool) where
  law i := (Law.point false).blend (Law.point true)
    (show theta F.M*F.q i ∈ Set.Icc (0:ℝ) 1 from
      ⟨(hf.amount i).1,(hf.amount i).2.trans (by norm_num)⟩)
  off _ := false
  yes _ b := b = true

theorem Board.Valid.trials (hf : F.Valid) : TrialsFor F hf.coins := by
  refine ⟨fun _ => by simp [coins],fun i => ?_,fun i => ?_⟩
  · simp [coins,Law.prob,Law.blend_avg,Law.point_avg,flag]
  simp only [active,Law.prob,coins,Law.blend_avg,Law.point_avg]
  simp [flag]
  linarith only [(hf.amount i).1]

omit [Fintype V] [Fintype W] in
theorem TrialsFor.silence_product (h : TrialsFor F P) (S : Finset I) :
    P.dist.prob (P.silent S) = ∏ i ∈ S, (1-theta F.M*F.q i) := by
  induction S using Finset.induction_on with
  | empty => simp [Law.prob,Draw.silent,flag,Law.avg_const]
  | @insert i S hi ih => rw [h.silence_insert hi,Finset.prod_insert hi,ih]

def BudgetOK (F : Board V W I) (j : ℕ) :=
  ∀ x ∈ F.X, ∀ u ∈ F.U, guardWeight F.M j*F.weight (F.linked x u) ≤
    (1-1/F.M)*time F.M j

/-- The original weight divided by the probability that no blocker proposes. -/
def rescale (F : Board V W I) (P : Draw A) (w : V → W → ℝ)
    (ω : ∀ i, A i) (x : V) (u : W) :=
  w x u / P.dist.prob (P.silent (F.linked x u)) * flag (P.silent (F.linked x u) ω)

variable (hf : F.Valid) (ht : TrialsFor F P) (hb : BudgetOK F j)
include hf ht hb

theorem survival_inequality (hx : x ∈ F.X) (hu : u ∈ F.U) :
    guardWeight F.M (j+1) ≤ guardWeight F.M j*P.dist.prob (P.silent (F.linked x u)) := by
  rw [guardWeight_drop]
  apply le_trans _ (mul_le_mul_of_nonneg_left (ht.silence_bounds hf _).1
    (hf.large.guard_pos j).le)
  linarith only [mul_le_mul_of_nonneg_left (hb x hx u hu) hf.large.th.le]

theorem survival_positive (hx : x ∈ F.X) (hu : u ∈ F.U) :
    0 < P.dist.prob (P.silent (F.linked x u)) :=
  pos_of_mul_pos_right ((hf.large.guard_pos _).trans_le (survival_inequality hf ht hb hx hu))
    (hf.large.guard_pos _).le

theorem rescale_budget (hr : InBox F.X F.U w (1/guardWeight F.M j)) (ω : ∀ i, A i) :
    InBox F.X F.U (rescale F P w ω) (1/guardWeight F.M (j+1)) := by
  intro x hx u hu
  have hp := survival_positive hf ht hb hx hu
  have h₀ := (hr x hx u hu).1
  have h₂ := hf.large.guard_pos (j+1)
  by_cases hs : P.silent (F.linked x u) ω
  · simp only [rescale,flag,ite_eq_left hs,mul_one]
    refine ⟨div_nonneg h₀ hp.le, (div_le_div_of_nonneg_right (hr x hx u hu).2 hp.le).trans ?_⟩
    rw [div_div]
    exact one_div_le_one_div_of_le h₂ (survival_inequality hf ht hb hx hu)
  simp only [rescale,flag,ite_eq_right hs,mul_zero]
  exact ⟨le_rfl,by positivity⟩

theorem rescale_update (hr : InBox F.X F.U w (1/guardWeight F.M j)) :
    Update F P w (rescale F P w) id := by
  have h : InBox F.X F.U w F.M := fun x hx u hu => ⟨(hr x hx u hu).1,
    (hr x hx u hu).2.trans (hf.large.budget j)⟩
  have hh (ω) : InBox F.X F.U (rescale F P w ω) F.M := by
    have e := rescale_budget hf ht hb hr ω
    exact fun x hx u hu => ⟨(e x hx u hu).1,(e x hx u hu).2.trans (hf.large.budget _)⟩
  refine ⟨h,hh,?_,?_,h,hh⟩
  · intro x hx u hu
    unfold rescale
    rw [Law.avg_mul]
    exact div_mul_cancel₀ _ (survival_positive hf ht hb hx hu).ne'
  intro x _ u _ ω τ e
  dsimp only [rescale]
  rw [P.reads_silent _ ω τ e]

theorem rescale_permitted (ω : ∀ i, A i) (hx : x ∈ F.X) (hu : u ∈ F.U)
    (h : 0 < rescale F P w ω x u) : 0 < w x u ∧ P.silent (F.linked x u) ω := by
  by_cases hs : P.silent (F.linked x u) ω
  · simp only [rescale,flag,ite_eq_left hs,mul_one] at h
    exact ⟨(div_pos_iff_of_pos_right (survival_positive hf ht hb hx hu)).mp h,hs⟩
  simp [rescale,flag,hs] at h

end Papers.Paper02
