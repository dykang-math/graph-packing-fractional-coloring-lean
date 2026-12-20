module

public import Papers.Paper02.GraphSetting
public import Mathlib.Data.Fintype.Perm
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
variable {e z : V ≃ W} {B : Arena V W} {φ : V → W → ℝ}


/-- Only the restriction to the complement of X has been committed. -/
structure Placed (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V) (U : Finset W)
    (e : V ≃ W) : Prop where
  maps : ∀ x, x ∈ X ↔ e x ∈ U
  safe : ∀ x ∉ X, ∀ y ∉ X, H.Adj x y → ¬ G.Adj (e x) (e y)

def Compatible (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V)
    (e : V ≃ W) (x : V) (u : W) :=
  ∀ y ∉ X, H.Adj x y → ¬ G.Adj u (e y)

def Ready (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V)
    (U : Finset W) (e : V ≃ W) (φ : V → W → ℝ) :=
  ∀ x ∈ X, ∀ u ∈ U, 0 < φ x u → Compatible H G X e x u

def Extends (X : Finset V) (e z : V ≃ W) :=
  ∀ x ∉ X, z x = e x

theorem Extends.refl (X : Finset V) (e : V ≃ W) : Extends X e e := fun _ _ => rfl

theorem Extends.trans {f : V ≃ W} (h : Extends X e z) (g : Extends Y z f) (hy : Y ⊆ X) :
    Extends X e f :=
  fun x hx => (g x (fun ht => hx (hy ht))).trans (h x hx)

theorem Placed.image (he : Placed H G X U e) : X.image e = U := by
  ext u
  rw [Finset.mem_image]
  exact ⟨fun ⟨x,hx,h⟩ => h ▸ (he.maps x).mp hx,
    fun hu => ⟨e.symm u,(he.maps _).mpr (by simpa),e.apply_symm_apply _⟩⟩

theorem Placed.maps_inv (he : Placed H G X U e) (u : W) : e.symm u ∈ X ↔ u ∈ U := by
  rw [he.maps,e.apply_symm_apply]

theorem Placed.extend (he : Placed H G X U e) (ha : Extends X e z) :
    Placed H G X U z := by
  constructor
  · intro x
    by_cases hx : x ∈ X
    · refine iff_of_true hx ?_
      have h : e.symm (z x) ∈ X := by
        by_contra h
        have hh := (ha _ h).trans (e.apply_symm_apply _)
        exact h ((z.injective hh).symm ▸ hx)
      exact (he.maps_inv _).mp h
    rw [ha x hx,he.maps]
  intro x hx y hy h
  rw [ha _ hx,ha _ hy]
  exact he.safe _ hx _ hy h

theorem Ready.compatible (hx : x ∈ X) (hu : u ∈ U)
    (hr : Ready H G X U e φ) (hh : 0 < φ x u) (ha : Extends X e z) :
    Compatible H G X z x u := by
  intro y hy h
  rw [ha _ hy]
  exact hr x hx u hu hh _ hy h

/-- A partial injection on any domain can be represented by a full equivalence. -/
theorem placed_of_partial [Fintype V] [Fintype W] (hc : Fintype.card V = Fintype.card W)
    (f : {x // x ∉ X} ↪ W)
    (hf : ∀ x y : {x // x ∉ X}, H.Adj x.val y.val → ¬ G.Adj (f x) (f y)) :
    ∃ (e : V ≃ W) (U : Finset W), Placed H G X U e ∧ ∀ x : {x // x ∉ X}, e x.val = f x := by
  let e := Fintype.equivOfCardEq hc
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun x : {x // x ∉ X} => e x.val)
    f (e.injective.comp Subtype.val_injective) f.injective
  let z := e.trans π
  have he (x : {x // x ∉ X}) : z x.val = f x := hπ x
  refine ⟨z,X.image z,⟨fun x => ?_,?_⟩,he⟩
  · simp [z.injective.eq_iff]
  intro x hx y hy a
  rw [he ⟨x,hx⟩,he ⟨y,hy⟩]
  exact hf _ _ a

variable [Fintype I] [Fintype V] [Fintype W] {F : Board V W I} {S : Finset I}

theorem attach_matching (hf : F.Valid) (he : Placed F.H F.G F.X F.U e)
    (hc : F.NoClash S) :
    ∃ z, Extends F.X e z ∧ ∀ i ∈ S, z (F.row i) = F.col i := by
  let a (i : ↥S) : ↥F.U := ⟨e (F.row i),(he.maps _).mp (hf.rx _)⟩
  let c (i : ↥S) : ↥F.U := ⟨F.col i,hf.cu _⟩
  have h₁ : Function.Injective a := fun i k h =>
    Subtype.ext (hc.inj i.property k.property (e.injective (congrArg Subtype.val h)))
  have h₂ : Function.Injective c := fun i k h =>
    Subtype.ext (hc.rev.inj i.property k.property (congrArg Subtype.val h))
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair a c h₁ h₂
  refine ⟨e.trans (Equiv.Perm.ofSubtype π),?_,?_⟩
  · intro x hx
    exact Equiv.Perm.ofSubtype_apply_of_not_mem π (mt (he.maps x).mpr hx)
  intro i hi
  exact (Equiv.Perm.ofSubtype_apply_of_mem π ((he.maps _).mp (hf.rx i))).trans
    (congrArg Subtype.val (hπ ⟨i,hi⟩))

omit [Fintype V] in
theorem not_kept {r : I → V} (hx : x ∉ kept r X S) :
    x ∉ X ∨ ∃ i ∈ S, r i = x := by
  by_cases h : x ∈ X
  · right
    have hn : ¬ ∀ i ∈ S, r i ≠ x := fun t => hx (mem_kept.mpr ⟨h,t⟩)
    push Not at hn
    exact hn
  exact .inl h

end Papers.Paper02
