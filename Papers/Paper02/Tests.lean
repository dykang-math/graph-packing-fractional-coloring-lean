module

public import Papers.Paper02.Conflicts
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


namespace Tests

def row (F : Board V W I) (P : Draw A) (x : V) : Notice A :=
  if x ∈ F.X then ⟨tracks F.row (nb F.H F.X x),
    Miss P F.M (countOn P F.row (nb F.H F.X x) F.d),price F.M F.d⟩ else quiet A

def size (F : Board V W I) (P : Draw A) : Notice A :=
  ⟨Finset.univ,Miss P F.M (countOn P F.col F.U F.n),price F.M F.n⟩

variable {K : Type}

def inside (F : Board V W I) (P : Draw A) (s : Score W (∀ i, A i) K) (x y : V) : Notice A :=
  ⟨F.strip x y,Miss P F.M s.total,price F.M F.d⟩

def outside (F : Board V W I) (P : Draw A) (s : Score W (∀ i, A i) K) (x y : V) : Notice A :=
  ⟨Finset.univ,Score.outerMiss F P s x y,price F.M F.n⟩

def lines (F : Board V W I) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ)
    (Φ : ℝ → ℝ) (op : Board V W I → Draw A → Score W (∀ i, A i) W → V → V → Notice A)
    (x : V) : Notice A :=
  if x ∈ F.X then op F P (scanLine F.U hat Φ F.M F.n x) x x else quiet A

def edges (F : Board V W I) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ)
    (op : Board V W I → Draw A → Score W (∀ i, A i) (W × W) → V → V → Notice A)
    (e : V × V) : Notice A :=
  if e ∈ pairs F.H F.X then op F P (scanEdge F.G F.U hat F.M F.b F.n e.1 e.2) e.1 e.2
    else quiet A

def side (F : Board V W I) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ)
    (Φ : ℝ → ℝ) : V ⊕ V ⊕ V × V → Notice A :=
  Sum.elim (row F P) (Sum.elim (lines F P hat Φ inside) (edges F P hat inside))

def after (F : Board V W I) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ)
    (Φ : ℝ → ℝ) : V ⊕ V × V → Notice A :=
  Sum.elim (lines F P hat Φ outside) (edges F P hat outside)

def ledger (F : Board V W I) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ)
    (Φ : ℝ → ℝ) :=
  Sum.elim (conflictEvent F P) (Sum.elim (side F P hat Φ)
    (Sum.elim (side F.rev P (fun ω => flip (hat ω)) Φ)
      (Sum.elim (fun _ : Unit => size F P)
        (Sum.elim (after F P hat Φ) (after F.rev P (fun ω => flip (hat ω)) Φ)))))

def TwoWays (F : Board V W I) (P : Draw A) (e : Notice A) :=
  Admissible F P e ∧ Admissible F.rev P e

theorem both_quiet (hf : F.Valid) (P : Draw A) : TwoWays F P (quiet A) :=
  ⟨quiet_ok hf P,quiet_ok hf.rev P⟩

omit [Fintype V] [Fintype W] in
theorem both_dev {t : ℝ} (hd : F.d ≤ t) (ht : 1 ≤ t) (hg : 1 ≤ t*gamma F.M)
    (hc : Cheap F S t) (hw : F.weight S ≤ 2*t)
    {E : (∀ i, A i) → Prop} (hr : Reads S E)
    (he : P.dist.prob E ≤ Real.exp (-2*t*gamma F.M)) :
    TwoWays F P ⟨S,E,price F.M t⟩ :=
  ⟨deviation_ok ht hg hc hw hr he,
    deviation_ok (F := F.rev) ht hg (.inr hd) hw hr he⟩

variable (hf : F.Valid) (ht : TrialsFor F P)

include hf ht

theorem row_ok (hc : FewRows F S ∨ F.b ≤ F.d) (he : S = tracks F.row (nb F.H F.X x))
    (hx : x ∈ F.X) : TwoWays F P (row F P x) := by
  subst S
  rw [row,ite_eq_left hx]
  have hd := hf.large.one.trans hf.md
  have hw : F.weight (tracks F.row (nb F.H F.X x)) ≤ F.d :=
    (hf.rows (nb_sub ..)).le.trans (hf.dh x hx)
  exact both_dev le_rfl hd (hf.room le_rfl) hc (by linarith only [hw,hd])
    (reads_miss _ _ (count_reads P _ _ _)) (count_dev hf ht (nb_sub ..) le_rfl (hf.dh x hx))

theorem size_ok : Admissible F P (size F P) := by
  have hn := hf.large.one.trans (hf.md.trans hf.dn)
  have hd := count_dev (F := F.rev) (P := P) (X := F.U) (b := F.n)
    hf.rev ht.rev (Finset.Subset.refl F.U) hf.bn (hf.um.le.trans hf.mn)
  refine deviation_ok (t := F.n) (S := Finset.univ) (F := F) (P := P)
    (E := Miss P F.M (countOn P F.col F.U F.n)) hn (hf.room hf.dn) (.inr hf.bn)
    ((hf.mass_le _).trans (by linarith only [hn])) ?_ hd
  intro x y e
  exact congrArg _ (funext fun i => e i (Finset.mem_univ _))

theorem inside_ok {s : Score W (∀ i, A i) K} (hl : s.Local F x y)
    (hx : x ∈ F.X) (hy : y ∈ F.X) : TwoWays F P (inside F P s x y) :=
  both_dev le_rfl (hf.large.one.trans hf.md) (hf.room le_rfl)
    (.inl (FewRows.strip hf hx hy)) (hf.strip_le hx hy)
    (reads_miss _ _ hl.total_reads) (hl.total_prob hf ht hx hy)

theorem outside_ok {s : Score W (∀ i, A i) K} (hl : s.Local F x y) :
    TwoWays F P (outside F P s x y) := by
  have hn := hf.large.one.trans (hf.md.trans hf.dn)
  refine both_dev hf.dn hn (hf.room hf.dn) (.inr hf.bn)
    ((hf.mass_le _).trans (by linarith only [hn])) ?_ (hl.outer_prob hf ht)
  intro x y e
  exact congrArg _ (funext fun i => e i (Finset.mem_univ _))

variable (hw : Update F P w hat Φ)
include hw

theorem side_ok (j) : TwoWays F P (side F P hat Φ j) := by
  rcases j with x|x|e
  · by_cases hx : x ∈ F.X
    · refine row_ok hf ht (.inl ⟨_,nb_sub ..,?_,Finset.Subset.refl _⟩) rfl hx
      linarith only [hf.dh x hx,hf.dp]
    simpa [side,row,hx] using both_quiet hf P
  · simp only [side,Sum.elim_inr,Sum.elim_inl,lines]
    split
    · rename_i hx
      exact inside_ok hf ht (scanLine_local hf hw hx) hx hx
    exact both_quiet hf P
  simp only [side,Sum.elim_inr,edges]
  split
  · rename_i he
    obtain ⟨⟨hx,hy⟩,_⟩ := mem_pairs.mp he
    exact inside_ok hf ht (scanEdge_local hf hw hx hy) hx hy
  exact both_quiet hf P

theorem after_ok (j) : TwoWays F P (after F P hat Φ j) := by
  rcases j with x|e
  · simp only [after,Sum.elim_inl,lines]
    split
    · rename_i hx
      exact outside_ok hf ht (scanLine_local hf hw hx)
    exact both_quiet hf P
  simp only [after,Sum.elim_inr,edges]
  split
  · rename_i he
    obtain ⟨⟨hx,hy⟩,_⟩ := mem_pairs.mp he
    exact outside_ok hf ht (scanEdge_local hf hw hx hy)
  exact both_quiet hf P

theorem ledger_ok (j) : Admissible F P (ledger F P hat Φ j) := by
  rcases j with j|j|j|j|j|j
  · exact conflict_ok hf ht j
  · exact (side_ok hf ht hw j).1
  · exact (side_ok hf.rev ht.rev hw.rev j).2
  · exact size_ok hf ht
  · exact (after_ok hf ht hw j).1
  exact (after_ok hf.rev ht.rev hw.rev j).2

end Tests

end Papers.Paper02
