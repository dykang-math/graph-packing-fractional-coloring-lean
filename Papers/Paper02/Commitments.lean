module

public import Papers.Paper02.Placement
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


variable [Fintype I] [Fintype V] [Fintype W] {F : Board V W I} {S : Finset I}

/-- New positive cells inherit old permission and avoid each proposed rectangle. -/
theorem place_proposals (hf : F.Valid) (he : Placed F.H F.G F.X F.U e)
    (hc : F.NoClash S) (hp : ∀ i ∈ S, Compatible F.H F.G F.X e (F.row i) (F.col i))
    (hr : ∀ x ∈ F.X, ∀ u ∈ F.U, 0 < φ x u →
      Compatible F.H F.G F.X e x u ∧ ∀ i ∈ S, F.H.Adj x (F.row i) → ¬F.G.Adj u (F.col i)) :
    ∃ z, Extends F.X e z ∧
      Placed F.H F.G (kept F.row F.X S) (kept F.col F.U S) z ∧
      Ready F.H F.G (kept F.row F.X S) (kept F.col F.U S) z φ := by
  obtain ⟨z,ha,hz⟩ := attach_matching hf he hc
  have hg := he.extend ha
  refine ⟨z,ha,⟨?_,?_⟩,?_⟩
  · intro x
    rw [mem_kept,mem_kept,hg.maps]
    refine and_congr_right fun _ => ?_
    exact forall_congr' fun i => forall_congr' fun hi => by rw [← hz i hi,z.injective.ne_iff]
  · intro x hx y hy a
    rcases not_kept hx with hx|⟨i,hi,rfl⟩ <;> rcases not_kept hy with hy|⟨k,hk,rfl⟩
    · exact hg.safe _ hx _ hy a
    · rw [ha x hx,hz k hk]
      exact fun h => hp k hk _ hx a.symm h.symm
    · rw [hz i hi,ha y hy]
      exact hp i hi _ hy a
    rw [hz i hi,hz k hk]
    intro h
    exact a.ne (congrArg F.row (hc i hi k hk (.inr (.inr ⟨a,h⟩))))
  intro x hx u hu h y hy a
  have h₀ := hr _ (mem_kept.mp hx).1 _ (mem_kept.mp hu).1 h
  rcases not_kept hy with hy|⟨k,hk,rfl⟩
  · rw [ha _ hy]
    exact h₀.1 y hy a
  rw [hz k hk]
  exact h₀.2 k hk a

omit [Fintype V] [Fintype W] in
/-- A changed image is checked in full, and all old committed images are respected. -/
theorem packing_of_clean (he : Placed H G X U e) (hr : Ready H G X U e φ) (ha : Extends X e z)
    (hpos : ∀ x ∈ X, 0 < φ x (z x))
    (hfree : ∀ x ∈ X, ∀ y ∈ X, H.Adj x y → ¬G.Adj (z x) (z y)) :
    IsPacking H G z := by
  have hz := he.extend ha
  have hk (x) (hx : x ∈ X) : Compatible H G X z x (z x) :=
    hr.compatible hx ((hz.maps x).mp hx) (hpos x hx) ha
  intro x y h
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
  · exact hfree x hx y hy h
  · exact hk x hx y hy h
  · exact fun a => hk y hy x hx h.symm a.symm
  exact hz.safe x hx y hy h

end Papers.Paper02
