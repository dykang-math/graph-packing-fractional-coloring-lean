module

public import Papers.Paper02.RoundMeans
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


variable {ω : ∀ i, A i} {k : ℕ}

theorem Accurate.worst (h : Accurate F P hat Φ ω (tolerance F.M))
    (hf : F.Valid) (hc : Controlled F P w hat Φ k)
    (hx : x ∈ kept F.row F.X (P.chosen ω)) :
    Papers.Paper02.worst F.H F.G (kept F.row F.X (P.chosen ω))
        (kept F.col F.U (P.chosen ω)) (hat ω) F.b F.n x ≤
      (1-theta F.M)^2*Papers.Paper02.worst F.H F.G F.X F.U w F.b F.n x + tolerance F.M := by
  have ht : 0 ≤ tolerance F.M := by
    have := hf.large.sig
    have := hf.large.pos
    unfold tolerance
    positivity
  apply worst_le (add_nonneg (mul_nonneg (sq_nonneg _) worst_nonneg) ht)
  intro y hy hxy
  have he := (abs_le.mp (h.edges x hx y hy hxy)).2
  have hp := (hc.edge_mean hf (mem_kept.mp hx).1 (mem_kept.mp hy).1 hxy).trans
    (edge_le_worst (mem_kept.mp hy).1 hxy)
  linarith only [he,mul_le_mul_of_nonneg_left hp (sq_nonneg (1-theta F.M))]

theorem Accurate.reserve (h : Accurate F P hat Φ ω (tolerance F.M))
    (hf : F.Valid) (hc : Controlled F P w hat Φ k)
    (hw : InBox F.X F.U w F.M) (hq : Thin F w) (hk : 0 < k)
    (hρ : 128*(F.d*F.b) ≤ (k:ℝ)*F.n)
    (old : Reserve F.H F.G F.X F.U w Φ F.b F.n F.M j) :
    Reserve F.H F.G (kept F.row F.X (P.chosen ω)) (kept F.col F.U (P.chosen ω))
      (hat ω) Φ F.b F.n F.M (j+1) := by
  intro x hx
  have ha := (mem_kept.mp hx).1
  have h₁ := (abs_le.mp (h.lines x hx)).1
  have h₂ := h.worst hf hc hx
  have h₃ := mul_le_mul_of_nonneg_left (hc.line_mean hf hw hq hk hρ ha) hf.large.step.le
  have h₄ := mul_le_mul_of_nonneg_left (old x ha) hf.large.step.le
  rw [time_succ,Nat.cast_add,Nat.cast_one]
  linarith only [h₁,h₂,h₃,h₄,hf.large.tolerance_le,hf.large.sig,
    mul_nonneg hf.large.th.le (mul_nonneg (Nat.cast_nonneg j) hf.large.sig.le)]

end Papers.Paper02
