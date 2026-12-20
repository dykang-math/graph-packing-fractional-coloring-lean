module

public import Papers.Paper02.TrialIndex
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

/-- Data that remain fixed while entries are proposed and lines removed. -/
structure Arena (V W : Type) where
  H : SimpleGraph V
  G : SimpleGraph W
  M : ℝ
  d : ℝ
  b : ℝ
  n : ℝ

namespace Arena

def board (B : Arena V W) (X : Finset V) (U : Finset W) (Q : V → W → ℝ) :=
  matrixBoard B.H B.G X U B.M B.d B.b B.n Q

def shape (B : Arena V W) (X : Finset V) (U : Finset W) (j : ℕ) :=
  Shape B.H B.G X U B.M B.d B.b B.n j

variable [Fintype V] [Fintype W] {B : Arena V W}

structure Valid (B : Arena V W) : Prop where
  bounds : Regime B.M B.d B.b B.n
  nv : (Fintype.card V:ℝ) = B.n
  nw : (Fintype.card W:ℝ) = B.n
  dh : Deg B.H Finset.univ B.d
  dg : Deg B.G Finset.univ B.b

theorem Valid.window (h : B.Valid) (hj : j ≤ last B.M) (hs : B.shape X U j) :
    Window B.M B.n X.card j := ⟨h.bounds.large,h.bounds.np,hj,hs.2.1⟩

theorem Valid.board (h : B.Valid) (hj : j ≤ last B.M) (hs : B.shape X U j)
    {Q : V → W → ℝ} (hq : Doubly X U Q)
    (hu : ∀ x ∈ X, ∀ u ∈ U, Q x u ≤ 2*B.M/X.card) : (B.board X U Q).Valid :=
  matrix_valid h.nv h.nw (h.dh.mono (Finset.subset_univ _) le_rfl)
    (h.dg.mono (Finset.subset_univ _) le_rfl) h.bounds hj hs hq hu

def ofGraphs (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] :
    Arena V W := ⟨H,G,scale H.maxDegree,H.maxDegree,G.maxDegree,Fintype.card V⟩

theorem ofGraphs_valid (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj] (he : Fintype.card V = Fintype.card W)
    (ho : H.maxDegree ≤ G.maxDegree) (hm : Large (scale H.maxDegree))
    (hl : (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree)
    (hu : (H.maxDegree:ℝ)*G.maxDegree ≤ Real.log H.maxDegree * Fintype.card V) :
    (ofGraphs H G).Valid :=
  ⟨regime_of_scale hm (Nat.cast_le.mpr ho)
    (Nat.cast_le.mpr ((max_card G).trans_eq he.symm)) hu hl,
    rfl,congrArg Nat.cast he.symm,deg_max H _,deg_max G _⟩

end Arena

end Papers.Paper02
