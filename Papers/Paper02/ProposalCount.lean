module

public import Papers.Paper02.RoundData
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


def Miss (P : Draw A) (M : ℝ) (f : (∀ i, A i) → ℝ) (ω : ∀ i, A i) :=
  sigma M / M < |f ω - P.dist.avg f|

def countOn (P : Draw A) (r : I → V) (X : Finset V) (b : ℝ) (ω : ∀ i, A i) :=
  P.count (tracks r X) ω / b

omit [Fintype V] [Fintype W] in
theorem reads_miss {f : (∀ i, A i) → ℝ} (P : Draw A) (M : ℝ) (hr : Reads S f) :
    Reads S (Miss P M f) := by
  intro x y h
  unfold Miss
  rw [hr _ _ h]

omit [Fintype V] in
theorem count_reads (P : Draw A) (r : I → V) (X : Finset V) (b : ℝ) :
    Reads (tracks r X) (countOn P r X b) :=
  fun _ _ h => congrArg (· / b) (P.reads_count _ _ _ h)

theorem count_dev (hf : F.Valid) (ht : TrialsFor F P) (hx : X ⊆ F.X) (hb : F.d ≤ b)
    (hsize : (X.card:ℝ) ≤ b) :
    P.dist.prob (Miss P F.M (countOn P F.row X b)) ≤ Real.exp (-2*b*gamma F.M) := by
  have hp := hf.dp.trans_le hb
  refine deviation_bound (by linarith only [hf.large.size]) hp (hf.room hb)
    (active_sum hf.large.pos (fun i _ => ht.rate i) ?_) (count_reads P F.row X b) ?_
  · exact (hf.rows hx).le.trans (by linarith only [hp,hsize])
  intro i hi ω
  unfold countOn sensitivity
  rw [← sub_div,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  exact (P.count_lipschitz _ _ hi ω).trans
    (by linarith only [one_le_pow₀ (n := 3) hf.large.one])

variable {ω : ∀ i, A i}

omit [Fintype V] in
theorem kept_count {r : I → V} (hin : Set.InjOn r ↑(P.chosen ω)) (X : Finset V) :
    ((kept r X (P.chosen ω)).card:ℝ) + P.count (tracks r X) ω = X.card := by
  rw [Draw.count_card]
  exact_mod_cast kept_size hin X

theorem count_kept (hf : F.Valid) (ht : TrialsFor F P) (h0 : F.NoClash (P.chosen ω))
    (hx : X ⊆ F.X) (hb : 0 < b)
    (ho : ¬ Miss P F.M (countOn P F.row X b) ω) :
    |((kept F.row X (P.chosen ω)).card:ℝ) / b - (1-theta F.M)*((X.card:ℝ)/b)| ≤
      sigma F.M / F.M := by
  have he : P.dist.avg (countOn P F.row X b) = (theta F.M*X.card)/b := by
    unfold countOn
    simp only [div_eq_mul_inv,mul_right,ht.mean_count,hf.rows hx]
  have h := le_of_not_gt ho
  rw [he,countOn] at h
  have hh := kept_count h0.inj X
  rwa [show ((kept F.row X (P.chosen ω)).card:ℝ) / b - (1-theta F.M)*((X.card:ℝ)/b)
        = -(P.count (tracks F.row X) ω/b-theta F.M*X.card/b) by
          field_simp; linarith only [hh],abs_neg]

theorem next_error (hl : Large M) {a c : ℝ} (h : |a-time M j| ≤ j*sigma M)
    (hc : |c - (1-theta M)*a| ≤ sigma M / M) :
    |c-time M (j+1)| ≤ ((j+1:ℕ):ℝ)*sigma M := by
  rw [time_succ,Nat.cast_add,Nat.cast_one]
  have h1 := (mul_le_mul_of_nonneg_left (abs_le.mp h).1 hl.step.le)
  have h2 := (mul_le_mul_of_nonneg_left (abs_le.mp h).2 hl.step.le)
  have h3 := div_le_self hl.sig.le hl.one
  have h4 := mul_nonneg hl.th.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hl.sig.le)
  rw [abs_le] at hc ⊢
  constructor <;> linarith only [h1,h2,h3,h4,hc.1,hc.2]

theorem next_degree (hf : F.Valid) (ht : TrialsFor F P) (h0 : F.NoClash (P.chosen ω))
    (hd : Deg F.H F.X ((time F.M j+j*sigma F.M)*F.d))
    (ho : ∀ x ∈ F.X, ¬ Miss P F.M (countOn P F.row (nb F.H F.X x) F.d) ω) :
    Deg F.H (kept F.row F.X (P.chosen ω))
      ((time F.M (j+1)+((j+1:ℕ):ℝ)*sigma F.M)*F.d) := by
  intro x hx
  have hx' := (mem_kept.mp hx).1
  rw [nb_kept,← div_le_iff₀ hf.dp,time_succ,Nat.cast_add,Nat.cast_one]
  have h := (abs_le.mp (count_kept hf ht h0 (nb_sub ..) hf.dp (ho x hx'))).2
  have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hf.dp).mpr (hd x hx')) hf.large.step.le
  have h2 := div_le_self hf.large.sig.le hf.large.one
  have h3 := mul_nonneg hf.large.th.le
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hf.large.sig.le)
  linarith only [h,h1,h2,h3]

theorem next_shape (hf : F.Valid) (ht : TrialsFor F P) (h0 : F.NoClash (P.chosen ω))
    (hs : Shape F.H F.G F.X F.U F.M F.d F.b F.n j)
    (ho : ∀ x ∈ F.X, ¬ Miss P F.M (countOn P F.row (nb F.H F.X x) F.d) ω)
    (hu : ∀ u ∈ F.U, ¬ Miss P F.M (countOn P F.col (nb F.G F.U u) F.b) ω)
    (hm : ¬ Miss P F.M (countOn P F.col F.U F.n) ω) :
    Shape F.H F.G (kept F.row F.X (P.chosen ω)) (kept F.col F.U (P.chosen ω))
      F.M F.d F.b F.n (j+1) := by
  have hx := kept_size h0.inj F.X
  have hy := kept_size h0.rev.inj F.U
  have e₁ : tracks F.row F.X = Finset.univ :=
    Finset.eq_univ_of_forall fun i => mem_tracks.mpr (hf.rx i)
  have e₂ : tracks F.rev.row F.U = Finset.univ :=
    Finset.eq_univ_of_forall fun i => mem_tracks.mpr (hf.cu i)
  rw [e₁,Finset.inter_univ,hs.1] at hx
  rw [e₂,Finset.inter_univ] at hy
  have e : (kept F.row F.X (P.chosen ω)).card = (kept F.col F.U (P.chosen ω)).card :=
    Nat.add_right_cancel (hx.trans hy.symm)
  refine ⟨e,?_,next_degree hf ht h0 hs.2.2.1 ho,next_degree hf.rev ht.rev h0.rev hs.2.2.2 hu⟩
  rw [e]
  exact next_error hf.large hs.transpose.2.1
    (count_kept (F := F.rev) (P := P) (b := F.n) (X := F.U) (ω := ω)
      hf.rev ht.rev h0.rev (Finset.Subset.refl F.U) hf.np hm)

end Papers.Paper02
