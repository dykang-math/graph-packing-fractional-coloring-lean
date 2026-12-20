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


namespace TrialsFor

variable (h : TrialsFor F P)
include h

omit [Fintype V] [Fintype W] in
theorem prob_proposes (i : I) :
    P.dist.prob (P.proposes i) = theta F.M*F.q i :=
  (coordinate_prob P.law i (P.yes i)).trans (h.proposal i)

omit [Fintype V] [Fintype W] in
theorem silence_insert (hi : i ∉ S) :
    P.dist.prob (P.silent (insert i S)) =
      (1-theta F.M*F.q i) * P.dist.prob (P.silent S) := by
  have e (ω) : flag (P.silent (insert i S) ω) =
      flag (¬ P.proposes i ω) * flag (P.silent S ω) := by
    have he : P.silent (insert i S) ω ↔ ¬ P.proposes i ω ∧ P.silent S ω := by
      simp [Draw.silent]
    by_cases a : P.proposes i ω <;> by_cases b : P.silent S ω <;> simp [flag,he,a,b]
  have hh : Reads {i} (fun ω => ¬ P.proposes i ω) := by
    intro x y he
    simp only [Draw.proposes,he i (Finset.mem_singleton_self _)]
  rw [← h.prob_proposes,← prob_not]
  simp only [Law.prob,e,Draw.dist]
  exact Reads.independent _ hh.flag (P.reads_silent S).flag (by simpa using hi)

theorem silence_bounds (hf : F.Valid) (S : Finset I) :
    1-theta F.M * F.weight S ≤ P.dist.prob (P.silent S) ∧
    P.dist.prob (P.silent S) ≤ 1-theta F.M * F.weight S + (theta F.M*F.weight S)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [Board.weight,Law.prob,Draw.silent,flag,Law.avg_const]
  | @insert i S hi ih =>
    rw [h.silence_insert hi,Board.weight,Finset.sum_insert hi]
    change 1-theta F.M*(F.q i+F.weight S) ≤ _ ∧
      _ ≤ 1-theta F.M*(F.q i+F.weight S) + (theta F.M*(F.q i+F.weight S))^2
    have h0 := mul_nonneg hf.large.th.le (hf.q0 i)
    have h1 := mul_nonneg hf.large.th.le (hf.w0 S)
    have h2 := mul_le_mul_of_nonneg_left ih.1 h0
    have h3 := mul_le_mul_of_nonneg_left (prob_le_one P.dist (P.silent S)) h0
    constructor
    · linarith only [ih.1,h3]
    linarith only [ih.2,h2,mul_nonneg h0 h1,sq_nonneg (theta F.M*F.q i)]

theorem keep_probability (hf : F.Valid) (hx : x ∈ F.X) (hy : y ∈ F.X)
    (hu : U ⊆ F.U) (hq : U.card = 1 ∨ U.card = 2) :
    |P.dist.prob (P.silent (tracks F.col U \ F.strip x y)) - (1-theta F.M)^U.card| ≤
      6*theta F.M^2 := by
  let T := tracks F.col U
  let D := F.strip x y
  have ht : F.weight T = U.card := hf.rev.rows hu
  have hd : F.weight (D ∩ T) ≤ U.card * theta F.M := by
    have he : F.weight (D ∩ T) =
        ∑ u ∈ U, F.weight (D ∩ tracks F.col {u}) := by
      have h₀ (C : Finset W) : F.weight (D ∩ tracks F.col C) =
          ∑ i ∈ tracks F.col C, if i ∈ D then F.q i else 0 := by
        rw [← Finset.sum_filter,show (tracks F.col C).filter (· ∈ D) = D ∩ tracks F.col C
          from by ext; simp [and_comm]]
        rfl
      unfold T
      simp_rw [h₀]
      exact tracks_sum F.col _ U
    rw [he]
    simpa using Finset.sum_le_sum (s := U) (fun u _ => hf.strip_line hx hy u)
  have hs : F.weight (T \ D) + F.weight (D ∩ T) = U.card := by
    rw [← ht]
    have h' := Finset.sum_sdiff (f := F.q) (show D ∩ T ⊆ T from Finset.inter_subset_right)
    rwa [show T \ (D ∩ T) = T \ D by ext; simp] at h'
  have hu₁ : F.weight (T \ D) ≤ U.card := (hf.mono Finset.sdiff_subset).trans_eq ht
  have hu₂ := mul_le_mul_of_nonneg_left hu₁ hf.large.th.le
  have hu₃ := mul_le_mul_of_nonneg_left (show (U.card:ℝ)-U.card * theta F.M ≤ F.weight (T \ D)
    by linarith only [hs,hd]) hf.large.th.le
  have hu₄ := pow_le_pow_left₀ (mul_nonneg hf.large.th.le (hf.w0 _)) hu₂ 2
  have ⟨h₁,h₂⟩ := h.silence_bounds hf (T \ D)
  change |P.dist.prob (P.silent (T \ D)) - _| ≤ _
  rcases hq with e|e <;> rw [e] at hu₂ hu₃ hu₄ ⊢ <;>
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at hu₂ hu₃ hu₄ <;>
    rw [abs_le] <;> constructor <;>
    linarith only [hu₂,hu₃,hu₄,h₁,h₂,sq_nonneg (theta F.M)]

end TrialsFor

end Papers.Paper02
