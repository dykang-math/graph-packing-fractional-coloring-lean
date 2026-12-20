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


abbrev Slots (N k : ℕ) := Fin N × Fin k

abbrev Orders (V : Type) (ℓ : ℕ) := Fin ℓ → Equiv.Perm V

variable {a : Slots N k ↪ V} {π : Equiv.Perm V} {A : V → Fin t} {σ : Orders V ℓ}

def group (a : Slots N k ↪ V) (π : Equiv.Perm V) (j : Fin N) : Finset V :=
  Finset.univ.image fun i => π (a (j,i))

theorem group_member (a : Slots N k ↪ V) (π : Equiv.Perm V) (p : Slots N k) :
    π (a p) ∈ group a π p.1 := Finset.mem_image.mpr ⟨p.2,Finset.mem_univ _,rfl⟩

theorem group_size (a : Slots N k ↪ V) (π : Equiv.Perm V) (j : Fin N) :
    (group a π j).card = k := by
  unfold group
  rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
  intro i i' h
  exact congrArg Prod.snd (a.injective (π.injective h))

theorem same_bin {x : V} {j j' : Fin N} (h : x ∈ group a π j) (h' : x ∈ group a π j') :
    j = j' := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l,_,e⟩ := Finset.mem_image.mp h'
  exact congrArg Prod.fst (a.injective (π.injective e.symm))

def mates (a : Slots N k ↪ V) (π : Equiv.Perm V) (x : V) :=
  Finset.univ.biUnion fun j : Fin N =>
    if x ∈ group a π j then (group a π j).erase x else ∅

theorem mate_bound (a : Slots N k ↪ V) (π : Equiv.Perm V) (x : V) :
    (mates a π x).card ≤ k-1 := by
  by_cases h : ∃ j, x ∈ group a π j
  · obtain ⟨j,hj⟩ := h
    have hs : mates a π x ⊆ (group a π j).erase x := by
      intro y hy
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hy
      split at hi
      next hx => rwa [same_bin hx hj] at hi
      exact (Finset.notMem_empty _ hi).elim
    apply (Finset.card_le_card hs).trans
    rw [Finset.card_erase_of_mem hj,group_size]
  push Not at h
  have e : mates a π x = ∅ := by ext; simp [mates,h]
  simp [e]

def bins (a : Slots N k ↪ V) (A : V → Fin t) (σ : Orders V ℓ) : SimpleGraph V where
  Adj x y := A x ≠ A y ∧ ∃ l j, x ∈ group a (σ l) j ∧ y ∈ group a (σ l) j
  symm := ⟨fun _ _ h => by
    obtain ⟨he,l,j,hx,hy⟩ := h
    exact ⟨he.symm,l,j,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem bin_degree [Fintype V] (a : Slots N k ↪ V) (A : V → Fin t) (σ : Orders V ℓ)
    (x : V) : (nbr (bins a A σ) x).card ≤ ℓ*(k-1) := by
  let f := fun i => mates a (σ i) x
  have sub : nbr (bins a A σ) x ⊆ Finset.univ.biUnion f := by
    intro y hy
    obtain ⟨hc,l,j,hx,h⟩ := mem_nbr.mp hy
    refine Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,?_⟩⟩
    rw [ite_eq_left hx]
    exact Finset.mem_erase.mpr ⟨fun e => hc (congrArg A e.symm),h⟩
  apply (Finset.card_le_card sub).trans
  simpa using Finset.card_biUnion_le_card_mul Finset.univ f (k-1) (fun _ _ => mate_bound ..)

abbrev Certificate (V : Type) (t s ℓ N : ℕ) :=
  (V → Cell t s) × (Fin ℓ × Fin N → Checks t s)

/-- An assignment stores the cell of each vertex. -/
def satisfies [Fintype V] (h : ℕ) (a : Slots N k ↪ V) (A : V → Fin t)
    (e : Certificate V t s ℓ N) (σ : Orders V ℓ) :=
  Bounded e.1 h ∧ ∀ l (p : Slots N k), eligible A (fun x => (e.1 x).1) (fun x => (e.1 x).2)
    (e.2 (l,p.1)) (σ l (a p))

theorem packing_certificate [Fintype V] [NeZero t] {R C : V → Axis t s} {h : ℕ}
    (cp : Capacity R C h) (hp : Packs (bins a A σ) (rook R C)) :
    ∃ e : Certificate V t s ℓ N, satisfies h a A e σ := by
  obtain ⟨z,hz⟩ := hp
  let R' := R ∘ z
  let C' := C ∘ z
  have each (l : Fin ℓ) (j : Fin N) :
      ∃ J, ∀ x ∈ group a (σ l) j, eligible A R' C' J x := by
    apply rule_pair
    intro x hx y hy he
    exact hz x y ⟨he,l,j,hx,hy⟩
  choose J hj using each
  exact ⟨⟨fun x => (R' x,C' x),fun p => J p.1 p.2⟩,Bounded.compose cp z,
    fun l p => hj l p.1 _ (group_member ..)⟩

theorem certificate_size [Fintype V] :
    Fintype.card (Certificate V t s ℓ N) =
      (t*s)^(2*Fintype.card V)*(2*t)^(2*(t*s)*N*ℓ) := by
  simp only [Certificate,Cell,Axis,Checks,Rule,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_sum]
  rw [pow_mul _ 2 (Fintype.card V),pow_two (t*s),show 2*(t*s)*N*ℓ = (t*s*2)*(ℓ*N) by ring,
    pow_mul _ (t*s*2),pow_mul (2*t) (t*s),pow_two ((2*t)^(t*s)),two_mul t]

end Papers.Paper02.Sharp
