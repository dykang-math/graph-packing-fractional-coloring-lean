module

public import Papers.Paper02.Score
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

variable {K : Type} {s : Score W (∀ i, A i) K}


namespace Score

def outer (F : Board V W I) (P : Draw A) (s : Score W (∀ i, A i) K) (x y : V) :=
  s.post P F.col (F.strip x y)

def outerMiss (F : Board V W I) (P : Draw A) (s : Score W (∀ i, A i) K) (x y : V)
    (ω : ∀ i, A i) :=
  sigma F.M / F.M < |outer F P s x y ω - exposed P.law (F.strip x y) ω (outer F P s x y)|

namespace Local

variable (hl : s.Local F x y)
include hl

omit [Fintype V] [Fintype W] in
theorem eval_outer (P : Draw A) (ω τ) (k) (hk : k ∈ s.keys) :
    s.masked P F.col (F.strip x y) k (fill (F.strip x y) ω τ) =
      s.term k ω * flag (P.silent (tracks F.col (s.slots k) \ F.strip x y) τ) := by
  unfold masked
  rw [hl.reads k hk _ ω (fun i hi => by simp [fill,hi])]
  have e := P.reads_silent (tracks F.col (s.slots k) \ F.strip x y)
    (fill (F.strip x y) ω τ) τ (fun i hi => by simp [fill,(Finset.mem_sdiff.mp hi).2])
  rw [e]

theorem outer_sensitive (hf : F.Valid) (P : Draw A) (ω) :
    Sensitive P.off (F.strip x y)ᶜ
      (fun τ => outer F P s x y (fill (F.strip x y) ω τ)) (sensitivity F.M F.n) := by
  intro i _ τ
  have hs : {F.col i} ⊆ F.U := Finset.singleton_subset_iff.mpr (hf.cu i)
  let f (τ : ∀ i, A i) (k : K) := s.masked P F.col (F.strip x y) k (fill (F.strip x y) ω τ)
  refine (hl.lipschitz hs (f τ) (f (Function.update τ i (P.off i)))
    (fun k hk => hl.masked_val _ _ _ k hk _) (fun k hk => hl.masked_val _ _ _ k hk _) ?_).trans ?_
  swap
  · have hn := hf.np
    rw [Finset.card_singleton,Nat.cast_one,one_mul,sensitivity]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hf.large.one (show 2 ≤ 3 by decide)) (by norm_num)) hn.le
  intro k hk hd
  unfold f
  rw [hl.eval_outer _ _ _ _ hk,hl.eval_outer _ _ _ _ hk]
  have he : P.silent (tracks F.col (s.slots k) \ F.strip x y) τ =
      P.silent (tracks F.col (s.slots k) \ F.strip x y) (Function.update τ i (P.off i)) := by
    refine P.reads_silent _ _ _ (fun j hj => ?_)
    have hn : j ≠ i := by
      rintro rfl
      exact Finset.disjoint_left.mp hd (mem_tracks.mp (Finset.mem_sdiff.mp hj).1)
        (Finset.mem_singleton_self _)
    exact (Function.update_of_ne hn _ _).symm
  rw [he]

theorem outer_prob (hf : F.Valid) (ht : TrialsFor F P) :
    P.dist.prob (outerMiss F P s x y) ≤ Real.exp (-2*F.n*gamma F.M) := by
  apply deviation_of_fibers P.law (F.strip x y) (outer F P s x y)
  intro ω
  refine deviation_bound (by linarith only [hf.large.size]) hf.np (hf.room hf.dn)
    (active_sum hf.large.pos (fun i _ => ht.rate i) ((hf.mass_le _).trans
      (by linarith only [hf.np]))) ?_ (hl.outer_sensitive hf P ω)
  intro τ ν he
  have e : fill (F.strip x y) ω τ = fill (F.strip x y) ω ν := by
    funext i
    by_cases h : i ∈ F.strip x y
    · simp [fill,h]
    simp [fill,h,he i (Finset.mem_compl.mpr h)]
  exact congrArg (outer F P s x y) e

theorem outer_mean (hf : F.Valid) (ht : TrialsFor F P) (hx : x ∈ F.X) (hy : y ∈ F.X) (ω) :
    |exposed P.law (F.strip x y) ω (outer F P s x y) -
      (1-theta F.M)^s.arity * s.total ω| ≤ 6 * theta F.M^2 * F.M^2 := by
  let a (k) := s.term k ω
  let S (k) := tracks F.col (s.slots k) \ F.strip x y
  have e : exposed P.law (F.strip x y) ω (outer F P s x y) =
      ∑ k ∈ s.keys, a k * P.dist.prob (P.silent (S k)) := by
    unfold exposed outer post
    rw [Law.avg_sum _ _ (fun k τ => s.masked _ _ _ k (fill (F.strip x y) ω τ))]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp_rw [hl.eval_outer P ω _ k hk]
    exact Law.avg_mul _ _ _
  rw [e,total,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => 6 * theta F.M^2 * s.cap) ?_).trans
  · rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl.sum (by positivity)
  intro k hk
  have hp := ht.keep_probability hf hx hy (hl.sub k hk) (by rw [hl.ar k hk]; exact hl.pair)
  rw [hl.ar k hk] at hp
  rw [mul_comm (a k),← sub_mul,abs_mul,abs_of_nonneg (hl.val k hk ω).1]
  exact mul_le_mul hp (hl.val k hk ω).2 (hl.val k hk ω).1 (by positivity)

theorem inner_cost (hf : F.Valid) (hx : x ∈ F.X) (hy : y ∈ F.X)
    {ω} (h0 : F.NoClash (P.chosen ω)) :
    |s.post P F.col ∅ ω - outer F P s x y ω| ≤ 2*F.d * (2*F.M^2/F.n) := by
  let D := P.chosen ω ∩ F.strip x y
  let C := D.image F.col
  have hs : C ⊆ F.U := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact hf.cu _
  have hc : (C.card:ℝ) ≤ 2*F.d := by
    have ht : D.image F.row ⊆ F.vicinity x y := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact mem_tracks.mp (Finset.mem_inter.mp hi).2
    have hi : (D.image F.row).card = D.card :=
      Finset.card_image_of_injOn (h0.inj.mono (fun _ hi => (Finset.mem_inter.mp hi).1))
    apply le_trans _ (hf.vicinity_card hx hy)
    exact Nat.cast_le.mpr (Finset.card_image_le.trans
      (hi.symm.le.trans (Finset.card_le_card ht)))
  refine (hl.lipschitz hs (fun k => s.masked P F.col ∅ k ω)
    (fun k => s.masked P F.col (F.strip x y) k ω)
    (fun k hk => hl.masked_val _ _ _ k hk ω) (fun k hk => hl.masked_val _ _ _ k hk ω) ?_).trans
      (mul_le_mul_of_nonneg_right hc (by have := hf.np; positivity))
  intro k _ hd
  unfold masked
  rw [Finset.sdiff_empty]
  suffices hh : P.silent (tracks F.col (s.slots k)) ω =
      P.silent (tracks F.col (s.slots k) \ F.strip x y) ω by rw [hh]
  apply propext
  refine ⟨fun h i hi => h i (Finset.mem_sdiff.mp hi).1,fun h i hi t => ?_⟩
  have hn : i ∉ F.strip x y := fun hi' => Finset.disjoint_left.mp hd (mem_tracks.mp hi)
    (Finset.mem_image.mpr ⟨i,Finset.mem_inter.mpr ⟨Draw.mem_chosen.mpr t,hi'⟩,rfl⟩)
  exact h i (Finset.mem_sdiff.mpr ⟨hi,hn⟩) t

end Local
end Score

end Papers.Paper02
