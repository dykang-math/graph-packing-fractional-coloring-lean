module

public import Papers.Paper02.Sharp.Rules
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}

variable {P Q : Axis t s → Rule t} {X : Finset V} {R C : V → Axis t s}
  {A : V → Fin t} {h : ℕ}

theorem half_sqrt (ht : 2 ≤ t) : 1/2 + Real.sqrt t ≤ t := by
  have h : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have hh : Real.sqrt t ≤ (t:ℝ)-1/2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith only [h,sq_nonneg ((t:ℝ)-2)]⟩
  linarith only [hh]

/-- Base charges for one orientation, extra charges on target constraints,
and a reserve for the source-color groups. -/
theorem line_charge [Fintype V] (ht : 2 ≤ t) (cp : Capacity R C h)
    (hf : ∀ x ∈ X, fits (A x) (tone (R x) (C x)) (P (R x))) :
    (X.card:ℝ)/2 + Real.sqrt t * (targetSlice X R P).card +
       (sourceRows P).card * ((t:ℝ)*s*h)/2 ≤ (t:ℝ)*s*(t*s*h) := by
  have hs : (X \ targetSlice X R P).card ≤ (sourceRows P).card*(t*s*h) := by
    apply cp.line.count
    intro x hx
    have he := Finset.mem_sdiff.mp hx
    exact not_not.mp (fun hn => he.2 (Finset.mem_filter.mpr ⟨he.1,hn⟩))
  have hx : (X.card:ℝ) ≤ (sourceRows P).card*((t:ℝ)*s*h) + (targetSlice X R P).card := by
    have eq := Finset.card_sdiff_add_card_eq_card
      (show targetSlice X R P ⊆ X from Finset.filter_subset _ _)
    exact_mod_cast (eq.symm.le.trans (Nat.add_le_add_right hs _))
  have hbc : ((targetSlice X R P).card:ℝ) ≤
      ((sourceRows P)ᶜ).card*((s:ℝ)*h) := by exact_mod_cast target_card cp hf
  have he : (((sourceRows P)ᶜ).card:ℝ) + (sourceRows P).card = (t:ℝ)*s := by
    exact_mod_cast (show ((sourceRows P)ᶜ).card + (sourceRows P).card = t*s by
      simp [Axis])
  have ht' := mul_le_mul_of_nonneg_right (half_sqrt ht)
    (Nat.cast_nonneg (α := ℝ) (targetSlice X R P).card)
  linarith only [hx,ht',mul_le_mul_of_nonneg_left hbc (Nat.cast_nonneg t),
    congrArg (fun z : ℝ => z*(t*s*h:ℝ)) he]

def jointSource (X : Finset V) (A : V → Fin t) (R C : V → Axis t s)
    (P Q : Axis t s → Rule t) (c : Fin t) :=
  X.filter fun x => A x = c ∧ P (R x) = .inl c ∧ Q (C x) = .inl c

/-- The geometric mean of the class and intersection bounds. -/
theorem group_charge [Fintype V] (cp : Capacity R C h) (ha : Bounded A (t*s*(s*h)))
    (X : Finset V) (P Q : Axis t s → Rule t) (c : Fin t) :
    Real.sqrt t * (jointSource X A R C P Q c).card ≤
      ((classOf P (.inl c)).card + ((classOf Q (.inl c)).card:ℝ))*((t:ℝ)*s*h)/2 := by
  let T := jointSource X A R C P Q c
  let I := classOf P (.inl c)
  let J := classOf Q (.inl c)
  have hi : T.card ≤ I.card*J.card*h := cp.rectangle
    (fun _ hx => mem_classOf.mpr (Finset.mem_filter.mp hx).2.2.1)
    (fun _ hx => mem_classOf.mpr (Finset.mem_filter.mp hx).2.2.2)
  have hj : T.card ≤ t*s*(s*h) := (Finset.card_le_card (t := classOf A c)
    (show T ⊆ classOf A c from fun _ hx => mem_classOf.mpr (Finset.mem_filter.mp hx).2.1)).trans
      (ha c)
  have hp : (T.card:ℝ)^2 ≤ (I.card*(J.card:ℝ)*h)*(t*s*(s*h:ℝ)) := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hi hj
  change Real.sqrt t * (T.card:ℝ) ≤ (I.card+(J.card:ℝ))*((t:ℝ)*s*h)/2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg t)]
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg t),
    sq_nonneg (((I.card:ℝ)-J.card)*(t*s*h:ℝ))]

theorem charge_cover (hf : ∀ x ∈ X, eligible A R C (P,Q) x) :
    X.card ≤ (targetSlice X R P).card + (targetSlice X C Q).card +
      ∑ c, (jointSource X A R C P Q c).card := by
  have sub : X ⊆ (targetSlice X R P ∪ targetSlice X C Q) ∪
      Finset.univ.biUnion (jointSource X A R C P Q) := by
    intro x hx
    by_cases hp : R x ∈ sourceRows P
    · by_cases hq : C x ∈ sourceRows Q
      · exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨A x,Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hx,rfl,source_eq (hf x hx).1 hp,source_eq (hf x hx).2 hq⟩⟩))
      exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inr (Finset.mem_filter.mpr ⟨hx,hq⟩))))
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
      (.inl (Finset.mem_filter.mpr ⟨hx,hp⟩))))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_union_le ..) Finset.card_biUnion_le))

def root4 (t : ℕ) := Real.sqrt (Real.sqrt t)

theorem root4_power (t : ℕ) : root4 t ^ 4 = t := by
  rw [show 4 = 2*2 by decide,pow_mul,root4,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem eligible_bound [Fintype V] (ht : 2 ≤ t) (cp : Capacity R C h)
    (ha : Bounded A (t*s*(s*h))) (J : Checks t s)
    (hf : ∀ x ∈ X, eligible A R C J x) :
    root4 t*X.card ≤ (t:ℝ)*s*(t*s*h) := by
  obtain ⟨P,Q⟩ := J
  have hr := line_charge ht cp (A := A) (P := P) (X := X) fun x hx => (hf x hx).1
  have hc := line_charge ht cp.swap (A := A) (P := Q) (X := X) fun x hx => by
    rw [tone_comm]
    exact (hf x hx).2
  have ht' := Finset.sum_le_sum (s := Finset.univ)
    (fun c _ => group_charge cp ha X P Q c)
  simp only [← Finset.mul_sum,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,
    ← Nat.cast_sum,source_sum] at ht'
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (charge_cover hf))
    (Real.sqrt_nonneg t)
  rw [Nat.cast_add,Nat.cast_add] at hu
  have he : 2*root4 t ≤ 1+Real.sqrt t := by
    have hsq : root4 t ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg _)
    linarith only [hsq,sq_nonneg (root4 t-1)]
  linarith only [hr,hc,ht',hu,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg X.card)]

end Papers.Paper02.Sharp
