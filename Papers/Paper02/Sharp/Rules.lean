module

public import Papers.Paper02.Sharp.Grid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


/-- A constraint specifies one source color or one target color. -/
abbrev Rule (t : ℕ) := Fin t ⊕ Fin t

def fits (a b : Fin t) (j : Rule t) := j = .inl a ∨ j = .inr b

abbrev Checks (t s : ℕ) := (Axis t s → Rule t) × (Axis t s → Rule t)

def eligible (A : V → Fin t) (R C : V → Axis t s) (J : Checks t s) (x : V) :=
  fits (A x) (tone (R x) (C x)) (J.1 (R x)) ∧ fits (A x) (tone (R x) (C x)) (J.2 (C x))

def sourceRows (P : Axis t s → Rule t) :=
  Finset.univ.filter fun i => ∃ c, P i = Sum.inl c

def targetSlice (X : Finset V) (R : V → Axis t s) (P : Axis t s → Rule t) :=
  X.filter fun x => R x ∉ sourceRows P

theorem source_eq {P : Axis t s → Rule t} {a b : Fin t} {i : Axis t s}
    (h : fits a b (P i)) (hi : i ∈ sourceRows P) : P i = .inl a := by
  rcases h with h|h
  · exact h
  obtain ⟨c,hc⟩ := (Finset.mem_filter.mp hi).2
  simp [h] at hc

variable {P : Axis t s → Rule t} {X : Finset V} {R C : V → Axis t s}
  {A : V → Fin t} {h : ℕ}

/-- Two distinct source colors force a common target color over the entire set. -/
theorem compatible_rule [NeZero t] (A B : V → Fin t) (U : V → Prop)
    (h : ∀ x, U x → ∀ y, U y → A x ≠ A y → B x = B y) :
    ∃ z, ∀ x, U x → fits (A x) (B x) z := by
  by_cases hv : ∃ x, U x
  · obtain ⟨x,hx⟩ := hv
    by_cases ha : ∀ y, U y → A x = A y
    · exact ⟨.inl (A x),fun y hy => .inl (congrArg _ (ha y hy))⟩
    push Not at ha
    obtain ⟨y,hy,he⟩ := ha
    refine ⟨.inr (B x),fun z hz => .inr (congrArg _ ?_)⟩
    by_cases e : A x = A z
    · exact (h x hx y hy he).trans (h y hy z hz (fun a => he (e.trans a.symm)))
    exact h x hx z hz e
  exact ⟨.inl 0,fun x hx => (hv ⟨x,hx⟩).elim⟩

def rook (R C : V → Axis t s) : SimpleGraph V where
  Adj x y := (R x = R y ∨ C x = C y) ∧ tone (R x) (C x) ≠ tone (R y) (C y)
  symm := ⟨fun _ _ a => ⟨a.1.imp Eq.symm Eq.symm,a.2.symm⟩⟩
  loopless := ⟨fun _ a => a.2 rfl⟩

theorem Capacity.degree [Fintype V] (cp : Capacity R C h) (x : V) :
    (nbr (rook R C) x).card ≤ 2*(t*s*h) := by
  have hs : nbr (rook R C) x ⊆ classOf R (R x) ∪ classOf C (C x) := by
    intro y hy
    have he := (mem_nbr.mp hy).1
    exact Finset.mem_union.mpr (he.imp (fun a => mem_classOf.mpr a.symm)
      (fun b => mem_classOf.mpr b.symm))
  rw [two_mul]
  exact (Finset.card_le_card hs).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (cp.line _) (cp.swap.line _)))

theorem rule_pair [NeZero t] (A : V → Fin t) (R C : V → Axis t s) (U : V → Prop)
    (h : ∀ x, U x → ∀ y, U y → A x ≠ A y → ¬ (rook R C).Adj x y) :
    ∃ J, ∀ x, U x → eligible A R C J x := by
  let B := fun x => tone (R x) (C x)
  have hh (T : V → Axis t s)
      (he : ∀ x y, T x = T y → R x = R y ∨ C x = C y) (i : Axis t s) :
      ∃ z, ∀ x, (U x ∧ T x = i) → fits (A x) (B x) z := by
    apply compatible_rule
    intro x hx y hy ha
    exact not_not.mp fun hne => h x hx.1 y hy.1 ha ⟨he _ _ (hx.2.trans hy.2.symm),hne⟩
  choose P hp using hh R (fun _ _ e => .inl e)
  choose Q hq using hh C (fun _ _ e => .inr e)
  exact ⟨⟨P,Q⟩,fun x hx => ⟨hp _ _ ⟨hx,rfl⟩,hq _ _ ⟨hx,rfl⟩⟩⟩

theorem source_sum (P : Axis t s → Rule t) :
    ∑ c : Fin t, (classOf P (.inl c)).card = (sourceRows P).card := by
  have e : (Finset.univ.biUnion fun c => classOf P (.inl c)) = sourceRows P := by
    ext
    simp [sourceRows]
  rw [← e,Finset.card_biUnion]
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  intro x hi hj
  exact h (Sum.inl.inj ((mem_classOf.mp hi).symm.trans (mem_classOf.mp hj)))

theorem target_card [Fintype V] (cp : Capacity R C h)
    (hf : ∀ x ∈ X, fits (A x) (tone (R x) (C x)) (P (R x))) :
    (targetSlice X R P).card ≤ ((sourceRows P)ᶜ).card * (s*h) := by
  let T := targetSlice X R P
  let f := fun i => T.filter fun x => R x = i
  have hs : T ⊆ ((sourceRows P)ᶜ).biUnion f := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨R x,Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2,
      Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  apply (Finset.card_le_card hs).trans
  apply Finset.card_biUnion_le_card_mul
  intro i hi
  have hi' := Finset.mem_compl.mp hi
  cases e : P i with
  | inl c => exact (hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,e⟩)).elim
  | inr c =>
    refine cp.tinted_line (i := i) (c := c) (fun _ hx => (Finset.mem_filter.mp hx).2) ?_
    intro x hx
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp hx
    have ha := hf x (Finset.mem_filter.mp ht).1
    simpa [fits,he,e,eq_comm] using ha

end Papers.Paper02.Sharp
