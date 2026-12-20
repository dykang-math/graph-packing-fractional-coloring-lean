module

public import Papers.Shared.Probability.LawMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open PermutationStats

variable {Ω V I U J : Type*} [Fintype Ω] [Fintype V] [Fintype U]
  [Nonempty U] {X S T : Finset V} {x y : V} {A : Finset I} {K : Finset J}
  {a b : ℝ} {m d k : ℕ}

def equip (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    simp

theorem equip_avg (f : U → ℝ) :
    (equip U).avg f = (∑ u, f u) / Fintype.card U := by
  simp only [Law.avg,equip,← Finset.sum_mul,div_eq_mul_inv]

theorem equip_perm (e : Equiv.Perm U) (f : U → ℝ) :
    (equip U).avg (fun x => f (e x)) = (equip U).avg f := by
  rw [equip_avg,equip_avg,Equiv.sum_comp e f]

theorem equip_pair [Nonempty Ω] (f : U × Ω → ℝ) :
    (equip (U × Ω)).avg f = (equip U).avg (fun x => (equip Ω).avg (fun y => f (x,y))) := by
  simp only [equip_avg,Fintype.card_prod,Fintype.sum_prod_type,div_eq_mul_inv,← Finset.sum_mul,Nat.cast_mul,mul_inv]
  ring

/-- Swap all coordinates in S between two independent copies. -/
def trade (S : Finset V) : Equiv.Perm ((V → U) × (V → U)) :=
  let e := fun p : (V → U) × (V → U) =>
    ((fun i => if i ∈ S then p.2 i else p.1 i),fun i => if i ∈ S then p.1 i else p.2 i)
  have h : Function.Involutive e := by
    intro p
    ext i <;> by_cases hi : i ∈ S <;> simp [e,hi]
  ⟨e,e,h,h⟩

def Reads (S : Finset V) (f : (V → U) → ℝ) : Prop :=
  ∀ σ τ, (∀ i ∈ S, σ i = τ i) → f σ = f τ

theorem Reads.independent {f g : (V → U) → ℝ} (hf : Reads S f)
    (hg : Reads T g) (hd : Disjoint S T) :
    (equip _).avg (fun σ => f σ * g σ) = (equip _).avg f * (equip _).avg g := by
  let F (p : (V → U) × (V → U)) := f p.2 * g p.1
  have he : (fun p => F (trade S p)) = fun p => f p.1 * g p.1 := by
    funext p
    exact congrArg₂ (· * ·) (hf _ _ (fun i hi => ite_eq_left hi))
      (hg _ _ (fun i hi => ite_eq_right (Finset.disjoint_right.mp hd hi)))
  have hh := equip_perm (trade S) F
  rw [he,equip_pair,equip_pair] at hh
  simp only [Law.avg_const,F] at hh
  rw [hh,← Law.avg_mul]
  refine (equip _).avg_congr fun σ _ => ?_
  rw [mul_comm,← Law.avg_mul]
  exact (equip _).avg_congr fun τ _ => mul_comm _ _


/-- Exchange a single coordinate with a fresh independent value. -/
theorem equip_refresh (x : V) (f : (V → U) → ℝ) :
    (equip _).avg f = (equip _).avg fun σ => (equip _).avg fun u => f (Function.update σ x u) := by
  let sw := fun p : (V → U) × U => (Function.update p.1 x p.2,p.1 x)
  have h : Function.Involutive sw := by
    intro p
    simp [sw]
  let e : Equiv.Perm ((V → U) × U) := ⟨sw,sw,h,h⟩
  have he := (equip_perm e (fun p => f p.1)).symm
  rw [equip_pair,equip_pair] at he
  simp only [Law.avg_const] at he
  exact he

theorem equip_coordinate (x : V) (f : U → ℝ) :
    (equip (V → U)).avg (fun σ => f (σ x)) = (equip U).avg f := by
  rw [equip_refresh x]
  simp [Law.avg_const]

theorem equip_tie (U : Type*) [Fintype U] [Nonempty U] (hne : x ≠ y) :
    (equip (V → U)).prob (fun σ => σ x = σ y) = 1/(Fintype.card U:ℝ) := by
  rw [Law.prob,equip_refresh x]
  simp_rw [Function.update_self,Function.update_of_ne hne.symm]
  apply Eq.trans _ ((equip (V → U)).avg_const _)
  refine (equip _).avg_congr fun σ _ => ?_
  simp [equip_avg,flag]

end Papers.Shared.Draws
