module

public import Papers.Paper02.RotationMatrix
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


namespace Rotation

def usable (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V) (φ : V → W → ℝ)
    (e : V ≃ W) := clip H H (G.comap e) X (pull φ e)

def clean (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V) (φ : V → W → ℝ)
    (e : V ≃ W) (x : V) :=
  0 < φ x (e x) ∧ ∀ y ∈ X, H.Adj x y → ¬ G.Adj (e x) (e y)

def defects (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V) (φ : V → W → ℝ)
    (e : V ≃ W) := X.filter fun x => ¬ clean H G X φ e x

variable {R : Finset V} {π : Equiv.Perm V}

theorem Turn.ext (ht : Turn H X (usable H G X φ e) R π) :
    Extends X e (π.trans e) :=
  fun _ hi => congrArg e (ht.fix _ fun h => hi (ht.sub h))

theorem Turn.clean (ht : Turn H X (usable H G X φ e) R π) (hx : x ∈ R) :
    clean H G X φ (π.trans e) x := by
  have h := clip_pos (ht.step x hx)
  refine ⟨h.1,fun y hy had => ?_⟩
  have hn : y ∉ R := fun h => ht.indep x hx y h had
  rw [Equiv.trans_apply,Equiv.trans_apply,ht.fix y hn]
  exact h.2.2.2 y hy had

theorem Turn.better (ht : Turn H X (usable H G X φ e) R π) (hx : x ∈ R)
    (hb : x ∈ defects H G X φ e) :
    (defects H G X φ (π.trans e)).card < (defects H G X φ e).card := by
  have hs : defects H G X φ (π.trans e) ⊆ defects H G X φ e := by
    intro y hy
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
    have hny : y ∉ R := fun h => hc (ht.clean h)
    refine Finset.mem_filter.mpr ⟨hy,fun ho => hc ⟨?_,?_⟩⟩
    · rw [Equiv.trans_apply,ht.fix y hny]
      exact ho.1
    intro z hz ha
    by_cases h : z ∈ R
    · exact fun t => (ht.clean h).2 y hy ha.symm t.symm
    rw [Equiv.trans_apply,Equiv.trans_apply,ht.fix y hny,ht.fix z h]
    exact ho.2 z hz ha
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
    ⟨x,hb,fun h => (Finset.mem_filter.mp h).2 (ht.clean hx)⟩)

theorem usable_rich {r c : ℝ} (he : Placed H G X U e) (hw : InBox X U φ M)
    (hs : Spread X U φ m M) (ht : Spread U X (flip φ) m M)
    (hx : Heavy X U φ m (1/8)) (hu : Heavy U X (flip φ) m (1/8))
    (hd : Deg H X d) (hr : Deg H X r) (hc : Deg G U c)
    (hp : 0 ≤ r) (hp' : 0 ≤ c) (hm : 0 < M) (hl : M*(d+1+r*c) ≤ m/16) :
    Rich X (usable H G X φ e) M m ∧ Rich X (flip (usable H G X φ e)) M m := by
  have ⟨h1,h2⟩ := pulled_spread he hs ht
  have hw' := pulled_bounds he hw
  have hc' := pulled_deg he hc
  have h0 : (1-(1:ℝ)/8)*m = 7*m/8 := by ring
  unfold usable
  rw [flip_clip]
  refine ⟨clip_rich hd hr hc' hp' hm hl hw' h1 ?_,
    clip_rich hd hc' hr hp hm (by rwa [mul_comm c r]) hw'.transpose h2 ?_⟩
  · intro x h
    have t := hx x h
    rw [h0,← he.image,Finset.sum_image e.injective.injOn] at t
    exact t
  intro x h
  rw [← h0]
  exact hu _ ((he.maps _).mp h)

end Rotation

open Rotation

/-- The rotation argument uses the two rectangle bounds, independently of the update rule. -/
theorem finish_rotation [Fintype V] [Fintype W] {r c : ℝ}
    (he : Placed H G X U e) (hready : Ready H G X U e φ) (hw : InBox X U φ M)
    (hs : Spread X U φ m M) (ht : Spread U X (flip φ) m M)
    (hx : Heavy X U φ m (1/8)) (hu : Heavy U X (flip φ) m (1/8))
    (hd : Deg H X d) (hr : Deg H X r) (hc : Deg G U c)
    (hp : 0 ≤ r) (hp' : 0 ≤ c) (hm : 2 ≤ M) (hm' : 0 < m) (hd' : 0 ≤ d)
    (heq : (X.card:ℝ) = m) (hl : M*(d+1+r*c) ≤ m/16) (hn : 32*M^2*(d+1) ≤ m) :
    ∃ z, Extends X e z ∧ IsPacking H G z := by
  let T := Finset.univ.filter (Extends X e)
  have ht' : T.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Extends.refl _ _⟩⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image T (fun z => (defects H G X φ z).card) ht'
  have ha : Extends X e z := (Finset.mem_filter.mp hz).2
  have hall (x : V) (h : x ∈ X) : clean H G X φ z x := by
    by_contra he'
    obtain ⟨h1,h2⟩ := usable_rich (he.extend ha) hw hs ht hx hu hd hr hc hp hp'
      (by linarith only [hm]) hl
    obtain ⟨R,hr',π,hπ⟩ := four_cycle heq hm hm' hd' hn hd h h1 h2 (clip_arcs H H (G.comap z) X (pull φ z))
    have ht'' : π.trans z ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ha.trans hπ.ext (Finset.Subset.refl _)⟩
    exact (hπ.better hr' (Finset.mem_filter.mpr ⟨h,he'⟩)).not_ge (hmin _ ht'')
  exact ⟨z,ha,packing_of_clean he hready ha (fun x h => (hall x h).1)
    (fun x h => (hall x h).2)⟩

end Papers.Paper02
