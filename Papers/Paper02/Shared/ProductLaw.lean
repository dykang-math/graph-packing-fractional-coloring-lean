module

public import Papers.Shared.Probability.LawMixture
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
  (p : ∀ i, Law (A i)) {S T : Finset I} {i : I}
  {f g : (∀ i, A i) → ℝ}

/-- Product of finite, possibly different coordinate laws. -/
def joint : Law (∀ i, A i) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (p i).nonneg _
  total := by rw [← Fintype.prod_sum (fun i => (p i).mass)]; simp [Law.total]

def Reads {B : Sort*} (S : Finset I) (f : (∀ i, A i) → B) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def fill (S : Finset I) (x y : ∀ i, A i) : ∀ i, A i :=
  fun i => if i ∈ S then x i else y i

theorem product_mean (u : ∀ i, A i → ℝ) :
    (joint p).avg (fun x => ∏ i, u i (x i)) = ∏ i, (p i).avg (u i) := by
  simp only [Law.avg,joint,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => u i a * (p i).mass a)).symm

theorem coordinate_mean (i : I) (u : A i → ℝ) :
    (joint p).avg (fun x => u (x i)) = (p i).avg u := by
  let v := Function.update (fun (j : I) (_ : A j) => (1:ℝ)) i u
  have hv (x : ∀ i, A i) : ∏ j, v j (x j) = u (x i) := by
    rw [Finset.prod_eq_single i]
    · simp [v]
    · intro j _ hj
      simp [v,hj]
    simp
  simp_rw [← hv]
  rw [product_mean,Finset.prod_eq_single i]
  · simp [v]
  · intro j _ hj
    simp [v,hj,Law.avg_const]
  simp

theorem coordinate_prob (i : I) (E : A i → Prop) :
    (joint p).prob (fun x => E (x i)) = (p i).prob E :=
  coordinate_mean p i (fun a => flag (E a))

def exchange (S : Finset I) : Equiv.Perm ((∀ i, A i) × (∀ i, A i)) :=
  let w := fun xy : (∀ i, A i) × (∀ i, A i) =>
    (fill S xy.1 xy.2, fill S xy.2 xy.1)
  have h : Function.Involutive w := by
    intro z
    ext j <;> by_cases hj : j ∈ S <;> simp [w,fill,hj]
  ⟨w,w,h,h⟩

theorem exchange_mass (S : Finset I) (x y : ∀ i, A i) :
    (joint p).mass (fill S x y) * (joint p).mass (fill S y x) =
      (joint p).mass x * (joint p).mass y := by
  simp only [joint,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by
    by_cases hj : j ∈ S <;> simp [fill,hj,mul_comm]

theorem refresh (S : Finset I) (f : (∀ i, A i) → ℝ) :
    (joint p).avg (fun x => (joint p).avg (fun y => f (fill S x y))) = (joint p).avg f := by
  let F := fun z : (∀ i, A i) × (∀ i, A i) =>
    f z.1 * ((joint p).mass z.1 * (joint p).mass z.2)
  have he := Equiv.sum_comp (exchange S) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ x, ∑ y, f (fill S x y) *
    ((joint p).mass (fill S x y) * (joint p).mass (fill S y x))) =
    ∑ x, ∑ y, f x * ((joint p).mass x * (joint p).mass y) at he
  simp only [exchange_mass,← Finset.mul_sum,Law.total,mul_one] at he
  apply Eq.trans _ he
  unfold Law.avg
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem refresh_one (i : I) (f : (∀ i, A i) → ℝ) :
    (joint p).avg f =
      (joint p).avg (fun x => (p i).avg fun a => f (Function.update x i a)) := by
  rw [← refresh p ({i}ᶜ) f]
  apply Law.avg_congr
  intro x _
  rw [← coordinate_mean p i (fun a => f (Function.update x i a))]
  refine Law.avg_congr _ ?_
  intro y _
  apply congrArg f
  funext j
  by_cases hij : j = i
  · subst j
    simp [fill]
  simp [fill,hij]

theorem Reads.independent (hf : Reads S f) (hg : Reads T g) (hd : Disjoint S T) :
    (joint p).avg (fun x => f x * g x) = (joint p).avg f * (joint p).avg g := by
  rw [← refresh p S (fun x => f x * g x)]
  have he (x y : ∀ i, A i) : f (fill S x y) * g (fill S x y) = f x * g y :=
    congrArg₂ (· * ·) (hf _ _ (fun j hj => ite_eq_left hj))
      (hg _ _ (fun j hj => ite_eq_right (Finset.disjoint_right.mp hd hj)))
  simp only [he,Law.avg_mul]
  simp only [Law.avg,Finset.sum_mul,mul_right_comm]

def Fixed (S : Finset I) (x y : ∀ i, A i) : Prop := ∀ i ∈ S, y i = x i

def exposed (S : Finset I) (x : ∀ i, A i) (f : (∀ i, A i) → ℝ) :=
  (joint p).avg fun y => f (fill S x y)

theorem exposure_eq (f : (∀ i, A i) → ℝ) {x y : ∀ i, A i} (h : Fixed S x y) :
    exposed p S y f = exposed p S x f := by
  apply Law.avg_congr
  intro z _
  apply congrArg f
  funext j
  by_cases hj : j ∈ S
  · simp [fill,hj,h j hj]
  simp [fill,hj]

theorem condition (S : Finset I) (x : ∀ i, A i) (f : (∀ i, A i) → ℝ) :
    (joint p).avg (fun w => flag (Fixed S x w) * f w) =
      (joint p).prob (Fixed S x) * exposed p S x f := by
  have hr : Reads S (fun w => flag (Fixed S x w)) := by
    intro a b hab
    have hiff : Fixed S x a ↔ Fixed S x b :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hab j hj]
    exact congrArg flag (propext hiff)
  rw [← refresh p S (fun w => flag (Fixed S x w) * f w)]
  have he (y z : ∀ i, A i) := hr (fill S y z) y (fun j hj => ite_eq_left hj)
  simp only [he,Law.avg_mul]
  have ha : (joint p).prob (Fixed S x) * exposed p S x f =
      (joint p).avg (fun y => flag (Fixed S x y) * exposed p S x f) := by
    simp only [Law.prob,Law.avg,Finset.sum_mul,mul_right_comm]
  rw [ha]
  apply Law.avg_congr
  intro y _
  by_cases hy : Fixed S x y
  · exact congrArg (flag (Fixed S x y) * ·) (exposure_eq p f hy)
  simp [flag,hy]

end Papers.Paper02.Trials
