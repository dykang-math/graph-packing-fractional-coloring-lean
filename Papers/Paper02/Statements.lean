module

public import Papers.Paper02.Fractional
public import Papers.Shared.GraphTheory.SauerSpencer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace Papers.Paper02

open Papers.Shared
open scoped Classical

/-- At zero the lower truncation gives 1, as for the extended logarithm. -/
def L (r s : ℝ) := max 1 (Real.log s / Real.log r)

def PackingAt (c : ℝ) (C : ∀ {V : Type} [Fintype V], SimpleGraph V → ℝ → Prop) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ r : ℝ, 2 ≤ r →
    ∀ (V W : Type) [Fintype V] [Fintype W], Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
      C H r → (H.maxDegree : ℝ) * G.maxDegree ≤ c*n*L r (min H.maxDegree G.maxDegree : ℕ) →
      Packs H G

def GlobalAt (c : ℝ) := PackingAt c FractionalLE
def LocalAt (c : ℝ) := PackingAt c LocallyFractional

/-- Witnesses have exactly the required maximum degrees. -/
def Counterexample (n d b : ℕ) (r : ℝ) :=
  ∃ H G : SimpleGraph (Fin n), H.maxDegree = d ∧ G.maxDegree = b ∧
    H.Colorable ⌊r⌋₊ ∧ G.Colorable ⌊r⌋₊ ∧ ¬ Packs H G

def ExamplesAt (C : ℝ) (scale : ℕ → ℕ → ℕ → ℝ) :=
  ∀ (n : ℕ), 0 < n → ∀ r : ℝ, 2 ≤ r → ∀ d b : ℕ,
    1 ≤ d → d < n → 1 ≤ b → b < n →
    C*n*L r (scale n d b) ≤ (d:ℝ)*b → Counterexample n d b r

def NonpackingAt (C : ℝ) := ExamplesAt C (fun _ d b => ↑(min d b))

def SharpAt (C : ℝ) := ExamplesAt C (fun n d b => (n:ℝ) / (max d b : ℕ))

def MainPartI := ∃ c : ℝ, 0 < c ∧ GlobalAt c
def MainPartII := ∃ C : ℝ, 1 ≤ C ∧ NonpackingAt C

/-- The two absolute constants precede all orders, color bounds and graphs. -/
def Theorem12 := ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ GlobalAt c ∧ NonpackingAt C

def Theorem13 := ∃ c : ℝ, 0 < c ∧ LocalAt c

def Theorem14 :=
  ∃ D : ℕ, 0 < D ∧ ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
      D ≤ min H.maxDegree G.maxDegree →
      (H.maxDegree:ℝ)*G.maxDegree ≤
        (1-Real.rpow (min H.maxDegree G.maxDegree : ℕ) (-(1:ℝ)/100))*n → Packs H G

def Theorem71 := ∃ C : ℝ, 1 ≤ C ∧ SharpAt C

end Papers.Paper02
