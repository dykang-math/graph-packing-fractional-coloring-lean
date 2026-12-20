module

public import Papers.Shared.GraphTheory.Packing
public import Papers.Paper02.Spread
public import Papers.Paper02.Deviation
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats Trials
variable {V W I : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {X Y : Finset V} {U : Finset W} {x y : V} {u v : W} {i k : I}
  {M n m d b : ℝ} {j : ℕ}

def nb (H : SimpleGraph V) (X : Finset V) (x : V) := X.filter (H.Adj x)

@[simp] theorem mem_nb : y ∈ nb H X x ↔ y ∈ X ∧ H.Adj x y := Finset.mem_filter

theorem nb_sub (H : SimpleGraph V) (X : Finset V) (x : V) : nb H X x ⊆ X :=
  Finset.filter_subset _ _

def Deg (H : SimpleGraph V) (X : Finset V) (d : ℝ) :=
  ∀ x ∈ X, ((nb H X x).card:ℝ) ≤ d

def Shape (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V) (U : Finset W)
    (M d b n : ℝ) (j : ℕ) :=
  X.card = U.card ∧ Sized M n X.card j ∧
    Deg H X ((time M j+j*sigma M)*d) ∧ Deg G U ((time M j+j*sigma M)*b)

theorem Shape.transpose (h : Shape H G X U M d b n j) : Shape G H U X M b d n j :=
  ⟨h.1.symm,h.1 ▸ h.2.1,h.2.2.2,h.2.2.1⟩

theorem Deg.mono (h : Deg H X d) (ht : Y ⊆ X) (hd : d ≤ b) : Deg H Y b :=
  fun x hx => (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.filter_subset_filter _ ht))).trans ((h x (ht hx)).trans hd)

theorem deg_max [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) :
    Deg H X H.maxDegree := by
  intro x _
  have hs : nb H X x ⊆ H.neighborFinset x := fun y hy =>
    H.mem_neighborFinset _ _ |>.mpr (mem_nb.mp hy).2
  exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans
    ((H.card_neighborFinset_eq_degree x).le.trans (H.degree_le_maxDegree x)))

theorem Deg.tight (h : Deg H X ((time M j+j*sigma M)*d)) (hw : Window M n m j) (hd : 0 ≤ d) :
    Deg H X (2*m*d/n) := h.mono (Finset.Subset.refl X) (by
  rw [le_div_iff₀ hw.np]
  linarith only [mul_le_mul_of_nonneg_right hw.degree hd])

/-- The orientation is arbitrary. The trial index may omit all zero entries. -/
structure Board (V W I : Type) where
  H : SimpleGraph V
  G : SimpleGraph W
  X : Finset V
  U : Finset W
  M : ℝ
  n : ℝ
  m : ℝ
  d : ℝ
  b : ℝ
  row : I → V
  col : I → W
  q : I → ℝ

def tracks [Fintype I] (r : I → V) (Y : Finset V) := Finset.univ.filter (fun i => r i ∈ Y)

@[simp] theorem mem_tracks [Fintype I] {r : I → V} : i ∈ tracks r X ↔ r i ∈ X := by
  simp [tracks]

theorem tracks_mono [Fintype I] (r : I → V) (h : X ⊆ Y) : tracks r X ⊆ tracks r Y :=
  fun _ hi => mem_tracks.mpr (h (mem_tracks.mp hi))

theorem tracks_sum [Fintype I] (r : I → V) (f : I → ℝ) (Y : Finset V) :
    ∑ i ∈ tracks r Y, f i = ∑ x ∈ Y, ∑ i ∈ tracks r {x}, f i := by
  simp only [tracks,Finset.sum_filter,Finset.mem_singleton]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

namespace Board

variable (F : Board V W I)

def rev : Board W V I :=
  ⟨F.G,F.H,F.U,F.X,F.M,F.n,F.m,F.b,F.d,F.col,F.row,F.q⟩

@[simp] theorem rev_rev : F.rev.rev = F := rfl

def Conflict (i k : I) :=
  F.row i = F.row k ∨ F.col i = F.col k ∨ F.H.Adj (F.row i) (F.row k) ∧ F.G.Adj (F.col i) (F.col k)

theorem Conflict.symm {F : Board V W I} (h : F.Conflict i k) : F.Conflict k i := by
  rcases h with e|e|⟨a,b⟩
  · exact .inl e.symm
  · exact .inr (.inl e.symm)
  exact .inr (.inr ⟨a.symm,b.symm⟩)

theorem Conflict.rev {F : Board V W I} (h : F.Conflict i k) : F.rev.Conflict i k := by
  rcases h with e|e|⟨a,b⟩
  · exact .inr (.inl e)
  · exact .inl e
  exact .inr (.inr ⟨b,a⟩)

def NoClash (S : Finset I) := ∀ i ∈ S, ∀ k ∈ S, F.Conflict i k → i = k

theorem NoClash.rev {F : Board V W I} {S : Finset I} (h : F.NoClash S) : F.rev.NoClash S :=
  fun i hi k hk he => h i hi k hk he.rev

variable [Fintype I]

def weight (S : Finset I) := ∑ i ∈ S, F.q i
def area (R : Finset V) (C : Finset W) := tracks F.row R ∩ tracks F.col C
def linked (x : V) (u : W) := F.area (nb F.H F.X x) (nb F.G F.U u)
def vicinity (x y : V) := nb F.H F.X x ∪ nb F.H F.X y
def strip (x y : V) := tracks F.row (F.vicinity x y)

structure Valid [Fintype V] [Fintype W] : Prop where
  large : Large F.M
  dl : F.M^99 ≤ F.d
  bl : F.M^99 ≤ F.b
  dn : F.d ≤ F.n
  bn : F.b ≤ F.n
  db : F.d*F.b ≤ F.M*F.n
  nv : (Fintype.card V:ℝ) = F.n
  nw : (Fintype.card W:ℝ) = F.n
  xm : (F.X.card:ℝ) = F.m
  um : (F.U.card:ℝ) = F.m
  nm : F.n ≤ 4*F.M^2*F.m
  dh : Deg F.H F.X F.d
  dg : Deg F.G F.U F.b
  dh' : Deg F.H F.X (2*F.m*F.d/F.n)
  dg' : Deg F.G F.U (2*F.m*F.b/F.n)
  rx : ∀ i, F.row i ∈ F.X
  cu : ∀ i, F.col i ∈ F.U
  inj : ∀ i k, F.row i = F.row k → F.col i = F.col k → i = k
  q0 : ∀ i, 0 ≤ F.q i
  q1 : ∀ i, F.q i ≤ 2*F.M/F.m
  rq : ∀ x ∈ F.X, F.weight (tracks F.row {x}) = 1
  cq : ∀ u ∈ F.U, F.weight (tracks F.col {u}) = 1

variable {F} [Fintype V] [Fintype W]

theorem Valid.rev (h : F.Valid) : F.rev.Valid :=
  ⟨h.large,h.bl,h.dl,h.bn,h.dn,(mul_comm _ _).le.trans h.db,h.nw,h.nv,h.um,h.xm,h.nm,
    h.dg,h.dh,h.dg',h.dh',h.cu,h.rx,(fun i k e f => h.inj i k f e),h.q0,h.q1,h.cq,h.rq⟩

end Board

end Papers.Paper02
