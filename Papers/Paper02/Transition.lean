module

public import Papers.Paper02.Commitments
public import Papers.Paper02.Finish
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
variable {B : Arena V W} {s s' : Stage V W} {Φ : ℝ → ℝ} {Q : V → W → ℝ} {e : V ≃ W}


variable [Fintype V] [Fintype W]

/-- Candidate trials have positive old weight. Every surviving cell retains
permission and rules out every proposal that could block it. -/
theorem Core.commit (h : Core B s j Φ)
    (hf : (B.board s.X s.U Q).Valid)
    (hp : ∀ x ∈ s.X, ∀ u ∈ s.U, 0 < Q x u → 0 < s.weights Φ x u)
    {A : Entry s.X s.U Q → Type} [∀ i, Fintype (A i)] {P : Draw A}
    {hat : (∀ i, A i) → V → W → ℝ} {ω : ∀ i, A i} {δ : ℝ}
    (ho : Outcome (B.board s.X s.U Q) P s.w hat Φ j ω δ)
    (hl : ∀ x ∈ s.X, ∀ u ∈ s.U, 0 < Φ (hat ω x u) →
      0 < s.weights Φ x u ∧ P.silent ((B.board s.X s.U Q).linked x u) ω) :
    let F := B.board s.X s.U Q
    ∃ z, let t : Stage V W :=
      ⟨kept F.row s.X (P.chosen ω),kept F.col s.U (P.chosen ω),z,hat ω⟩
    Next s t ∧ Core B t (j+1) Φ := by
  let F := B.board s.X s.U Q
  have ha (i) (_ : i ∈ P.chosen ω) : Compatible B.H B.G s.X s.e (F.row i) (F.col i) :=
    h.ready _ (entry_spec i).1.1 _ (entry_spec i).1.2
      (hp _ (entry_spec i).1.1 _ (entry_spec i).1.2 (entry_spec i).2)
  have hr (x) (hx : x ∈ s.X) (u) (hu : u ∈ s.U) (hw : 0 < Φ (hat ω x u)) :
      Compatible B.H B.G s.X s.e x u ∧
      ∀ i ∈ P.chosen ω, B.H.Adj x (F.row i) → ¬B.G.Adj u (F.col i) := by
    obtain ⟨e,a⟩ := hl x hx u hu hw
    refine ⟨h.ready x hx u hu e,?_⟩
    intro i hi h₁ h₂
    exact a i (Board.mem_linked.mpr ⟨⟨(entry_spec i).1.1,h₁⟩,
      (entry_spec i).1.2,h₂⟩) (Draw.mem_chosen.mp hi)
  obtain ⟨z,hz,hg,ht⟩ := place_proposals (φ := fun x u => Φ (hat ω x u))
    hf h.placed ho.free ha hr
  refine ⟨z,⟨kept_sub ..,kept_sub ..,hz⟩,hg,ho.shape,ht,ho.bound.trans ?_⟩
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add_left h.bound _

end Papers.Paper02
