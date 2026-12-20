module

public import Papers.Paper02.ProposalCount
public import Papers.Paper02.Silence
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


/-- Each summand uses one or two perpendicular lines. -/
structure Score (W Ω K : Type) where
  keys : Finset K
  arity : ℕ
  slots : K → Finset W
  term : K → Ω → ℝ
  cap : ℝ

namespace Score

variable {K Ω : Type} (s : Score W Ω K)
def total (ω : Ω) := ∑ k ∈ s.keys, s.term k ω
def incident (u : W) := s.keys.filter (fun k => u ∈ s.slots k)
def touched (U : Finset W) := U.biUnion s.incident

variable (s : Score W (∀ i, A i) K)

def masked (P : Draw A) (r : I → W) (D : Finset I) (k : K) (ω : ∀ i, A i) :=
  s.term k ω * flag (P.silent (tracks r (s.slots k) \ D) ω)

def post (P : Draw A) (r : I → W) (D : Finset I) (ω : ∀ i, A i) :=
  ∑ k ∈ s.keys, s.masked P r D k ω

structure Local (F : Board V W I) (x y : V) : Prop where
  pair : s.arity = 1 ∨ s.arity = 2
  ar : ∀ k ∈ s.keys, (s.slots k).card = s.arity
  sub : ∀ k ∈ s.keys, s.slots k ⊆ F.U
  cap0 : 0 ≤ s.cap
  val : ∀ k ∈ s.keys, ∀ ω, s.term k ω ∈ Set.Icc 0 s.cap
  sum : s.keys.card * s.cap ≤ F.M^2
  bound : ∀ u ∈ F.U, (s.incident u).card * s.cap ≤ 2*F.M^2/F.n
  reads : ∀ k ∈ s.keys, Reads (F.strip x y) (s.term k)
  change : ∀ i, ∀ k ∈ s.keys, Disjoint (s.slots k) (nb F.G F.U (F.col i)) →
    ∀ ω a, s.term k ω = s.term k (Function.update ω i a)

variable {s}

omit [Fintype I] [Fintype W] [∀ i, Fintype (A i)] in
theorem in_touched {k : K} (hk : k ∈ s.keys) (h : ¬Disjoint (s.slots k) U) :
    k ∈ s.touched U := by
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp h
  exact Finset.mem_biUnion.mpr ⟨z,hz',Finset.mem_filter.mpr ⟨hk,hz⟩⟩

namespace Local

variable (hl : s.Local F x y)
include hl

omit [Fintype V] [Fintype W] in
theorem masked_val (P : Draw A) (r : I → W) (D : Finset I) (k) (hk : k ∈ s.keys) (ω) :
    s.masked P r D k ω ∈ Set.Icc 0 s.cap := by
  unfold masked flag
  split
  · simpa only [mul_one] using hl.val k hk ω
  simpa using hl.cap0

omit [Fintype V] [Fintype W] [∀ i, Fintype (A i)] in
theorem lipschitz (hu : U ⊆ F.U) (f g : K → ℝ)
    (hf : ∀ k ∈ s.keys, f k ∈ Set.Icc 0 s.cap) (hg : ∀ k ∈ s.keys, g k ∈ Set.Icc 0 s.cap)
    (hc : ∀ k ∈ s.keys, Disjoint (s.slots k) U → f k = g k) :
    |∑ k ∈ s.keys, f k - ∑ k ∈ s.keys, g k| ≤ U.card * (2*F.M^2/F.n) := by
  have ht : s.touched U ⊆ s.keys := by
    intro k hk
    obtain ⟨u,_,h⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp h).1
  rw [← Finset.sum_sub_distrib,← Finset.sum_subset ht (f := fun k => f k-g k)
    (fun k hk hn => sub_eq_zero.mpr (hc k hk (Classical.byContradiction fun h => hn (in_touched hk h))))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hc' : ∀ k ∈ s.touched U, |f k-g k| ≤ s.cap := by
    intro k hk
    have ha := hf k (ht hk)
    have hb := hg k (ht hk)
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  apply (Finset.sum_le_sum hc').trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have he : ((s.touched U).card:ℝ) ≤ ∑ u ∈ U, ((s.incident u).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := U) (t := s.incident))
  apply (mul_le_mul_of_nonneg_right he hl.cap0).trans
  rw [Finset.sum_mul]
  simpa using Finset.sum_le_sum (s := U) (fun u h => hl.bound u (hu h))

omit [Fintype V] [Fintype W] [∀ i, Fintype (A i)] in
theorem total_reads : Reads (F.strip x y) s.total :=
  fun _ _ he => Finset.sum_congr rfl fun k hk => hl.reads k hk _ _ he

omit [∀ i, Fintype (A i)] in
theorem total_sensitive (hf : F.Valid) (off : ∀ i, A i) :
    Sensitive off (F.strip x y) s.total (sensitivity F.M F.d) := by
  intro i _ ω
  refine (hl.lipschitz (nb_sub F.G F.U (F.col i)) (fun k => s.term k ω)
    (fun k => s.term k (Function.update ω i (off i)))
    (fun k hk => hl.val k hk _) (fun k hk => hl.val k hk _) (fun k hk hd => hl.change i k hk hd ω _)).trans ?_
  have hm := hf.large.pos
  have hn := hf.np
  have hd := hf.dp
  apply (mul_le_mul_of_nonneg_right (hf.dg _ (hf.cu i)) (by positivity)).trans
  unfold sensitivity
  field_simp
  linarith only [hf.db]

theorem total_prob (hf : F.Valid) (ht : TrialsFor F P) (hx : x ∈ F.X) (hy : y ∈ F.X) :
    P.dist.prob (Miss P F.M s.total) ≤ Real.exp (-2*F.d*gamma F.M) :=
  deviation_bound (by linarith only [hf.large.size]) hf.dp (hf.room le_rfl)
    (active_sum hf.large.pos (fun i _ => ht.rate i) (hf.strip_le hx hy))
    hl.total_reads (hl.total_sensitive hf _)

end Local
end Score

end Papers.Paper02
