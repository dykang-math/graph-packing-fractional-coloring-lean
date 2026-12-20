module

public import Papers.Paper02.Sharp.Completion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


variable {h : ℕ} [Fintype V]

/-- All fibers have at most h vertices. -/
def Bounded {D : Type} (f : V → D) (h : ℕ) := ∀ y, (classOf f y).card ≤ h

theorem Bounded.count {D : Type} {f : V → D} (hc : Bounded f h)
    {T : Finset V} {L : Finset D} (hm : ∀ x ∈ T, f x ∈ L) : T.card ≤ L.card * h := by
  have sub : T ⊆ L.biUnion (classOf f) :=
    fun x hx => Finset.mem_biUnion.mpr ⟨f x,hm x hx,mem_classOf.mpr rfl⟩
  exact (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => hc _))

theorem Bounded.compose {D : Type} [Fintype W] {f : V → D} (hc : Bounded f h) (e : W ≃ V) :
    Bounded (fun x => f (e x)) h := by
  intro y
  apply le_trans _ (hc y)
  exact Finset.card_le_card_of_injOn e (fun x hx => by simpa using hx)
    e.injective.injOn

theorem bounded_exists (D : Type) [Fintype D] (ha : Fintype.card V ≤ Fintype.card D*h) :
    ∃ f : V → D, Bounded f h := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := D × Fin h) (by simpa)
  refine ⟨fun x => (e x).1,?_⟩
  intro c
  apply le_trans (b := (Finset.univ : Finset (Fin h)).card) _ (by simp)
  exact Finset.card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => Finset.mem_univ _)
    fun x hx y hy he => e.injective (Prod.ext ((show (e x).1 = c by simpa using hx).trans
      (show (e y).1 = c by simpa using hy).symm) he)

/-- The side of length q is split into s copies of each of t residues. -/
abbrev Axis (t s : ℕ) := Fin t × Fin s

abbrev Cell (t s : ℕ) := Axis t s × Axis t s

def tone (a b : Axis t s) := a.1+b.1

def Capacity (R C : V → Axis t s) (h : ℕ) := Bounded (fun x => (R x,C x)) h

variable {R C : V → Axis t s}

theorem Capacity.swap (a : Capacity R C h) : Capacity C R h := by
  intro p
  have e : classOf (fun x => (C x,R x)) p = classOf (fun x => (R x,C x)) (p.2,p.1) := by
    ext
    simp [Prod.ext_iff,and_comm]
  rw [e]
  exact a _

theorem Capacity.rectangle (a : Capacity R C h)
    {T : Finset V} {I J : Finset (Axis t s)} (hi : ∀ x ∈ T, R x ∈ I) (hj : ∀ x ∈ T, C x ∈ J) :
    T.card ≤ I.card*J.card*h := by
  rw [← Finset.card_product]
  exact Bounded.count a fun x hx => Finset.mem_product.mpr ⟨hi x hx,hj x hx⟩

theorem Capacity.line (a : Capacity R C h) : Bounded R (t*s*h) := by
  intro i
  have ha := a.rectangle (I := {i}) (J := Finset.univ) (T := classOf R i)
    (fun _ hx => Finset.mem_singleton.mpr (mem_classOf.mp hx)) (fun _ _ => Finset.mem_univ _)
  simpa [Axis] using ha

theorem tone_comm (a b : Axis t s) : tone a b = tone b a := by
  cases t with
  | zero => exact Fin.elim0 a.1
  | succ _ => exact add_comm ..

theorem tone_count (a : Axis t s) (c : Fin t) : (classOf (tone a) c).card ≤ s := by
  apply le_trans (b := (Finset.univ : Finset (Fin s)).card) _ (by simp)
  refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
  intro x hx y hy he
  exact Prod.ext (add_left_cancel ((show a.1+x.1 = c by simpa [tone] using hx).trans
    (show a.1+y.1 = c by simpa [tone] using hy).symm)) he

theorem Capacity.tinted_line (a : Capacity R C h)
    {T : Finset V} {i : Axis t s} {c : Fin t} (hi : ∀ x ∈ T, R x = i)
    (hc : ∀ x ∈ T, tone (R x) (C x) = c) :
    T.card ≤ s*h := by
  have he := a.rectangle (I := {i}) (J := classOf (tone i) c) (T := T)
    (fun _ hx => Finset.mem_singleton.mpr (hi _ hx))
    (fun x hx => mem_classOf.mpr (by rw [← hi x hx]; exact hc x hx))
  rw [Finset.card_singleton,one_mul] at he
  exact he.trans (Nat.mul_le_mul_right _ (tone_count i c))

theorem Capacity.tinted (a : Capacity R C h) :
    Bounded (fun x => tone (R x) (C x)) (t*s*(s*h)) := by
  intro c
  let T := classOf (fun x => tone (R x) (C x)) c
  have e := Finset.sum_fiberwise T R (fun _ : V => (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at e
  change T.card ≤ _
  rw [← e]
  apply (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => s*h) ?_).trans
  · simp [Axis]
  intro i _
  exact a.tinted_line (i := i) (c := c) (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun _ hx => by simpa [T] using (Finset.mem_filter.mp hx).1)

end Papers.Paper02.Sharp
