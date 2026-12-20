module

public import Papers.Paper02.GraphSetting
public import Papers.Paper02.Outcome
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

variable [Fintype I] [Fintype V] [Fintype W] {F : Board V W I} {S T : Finset I}

variable {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {Φ : ℝ → ℝ}


/-- A quantitative form with a uniform error across every line and edge in one atom. -/
theorem matrix_outcome {B : Arena V W} (hb : B.Valid) (hj : j < last B.M)
    (hs : B.shape X U j) {Q : V → W → ℝ} (hq : Doubly X U Q)
    (hu : ∀ x ∈ X, ∀ u ∈ U, Q x u ≤ 2*B.M/X.card)
    {C : Entry X U Q → Type} [∀ i, Fintype (C i)] {D : Draw C}
    {f : (∀ i, C i) → V → W → ℝ}
    (ht : TrialsFor (B.board X U Q) D) (hw : Update (B.board X U Q) D w f Φ)
    {δ : ℝ} (hd : tolerance B.M ≤ δ) :
    ∃ ω, Outcome (B.board X U Q) D w f Φ j ω δ :=
  round_outcome (hb.board hj.le hs hq hu) hb.bounds hs ht hw hd

/-- Manuscript Lemma 4.1. Density bounds are multiplied through by n.
Every tolerance selects its threshold before either graph, round, matrix or law. -/
def Lemma41 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 0 < D ∧
    ∀ {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
      [DecidableRel H.Adj] [DecidableRel G.Adj],
      Fintype.card V = Fintype.card W →
      D ≤ H.maxDegree → H.maxDegree ≤ G.maxDegree →
      (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree →
      (H.maxDegree:ℝ)*G.maxDegree ≤ Real.log H.maxDegree * Fintype.card V →
      let B := Arena.ofGraphs H G
      ∀ j < last B.M, ∀ (X : Finset V) (U : Finset W), B.shape X U j →
        ∀ Q : V → W → ℝ, Doubly X U Q →
        (∀ x ∈ X, ∀ u ∈ U, Q x u ≤ 2*B.M/X.card) →
        ∀ (A : Entry X U Q → Type) [∀ i, Fintype (A i)] (P : Draw A),
        TrialsFor (B.board X U Q) P →
        ∀ (w : V → W → ℝ) (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ),
        Update (B.board X U Q) P w hat Φ →
        ∃ ω, Outcome (B.board X U Q) P w hat Φ j ω (ε*sigma B.M)

theorem lemma41 : Lemma41 := by
  intro ε he
  obtain ⟨D,hD,hM⟩ := scale_eventually (max (2^200) (4/ε))
  refine ⟨D,hD,?_⟩
  intro V W _ _ H G _ _ heq hd ho hl hu B j hj X U hs Q hq hc A _ P hp w hat Φ hw
  have ⟨hm,he'⟩ := max_le_iff.mp (hM _ hd)
  have hb : B.Valid := Arena.ofGraphs_valid H G heq ho hm hl hu
  exact matrix_outcome hb hj hs hq hc hp hw (tolerance_uniform he he')

end Papers.Paper02
