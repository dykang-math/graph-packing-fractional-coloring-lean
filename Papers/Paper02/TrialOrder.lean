module

public import Papers.Paper02.Coupled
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

variable {r a c : ℝ} {k : ℕ} [Fintype I] [Fintype V] [Fintype W] {F : Board V W I}
  (masks : Masks F r) (hf : F.Valid) (hr : 2 ≤ r)


/-- Tail first. Prepending a fresh coordinate performs the next trial. -/
def Board.play (F : Board V W I) (r : ℝ) (k : ℕ) (x : V) (u : W) (a : ℝ)
    (l : List I) (ω : I → Signal V W) : ℝ :=
  l.foldr (fun i b => changeWeight r k x u b (i ∈ F.linked x u) (ω i)) a

variable {l : List I} {ω τ : I → Signal V W}

omit [Fintype V] [Fintype W] in
theorem Board.play_cons (F : Board V W I) (i : I) :
    F.play r k x u a (i::l) ω =
      changeWeight r k x u (F.play r k x u a l ω) (i ∈ F.linked x u) (ω i) := rfl

omit [Fintype V] [Fintype W] in
theorem Board.play_grid (F : Board V W I) (x : V) (u : W) (hg : OnGrid r k a)
    (l : List I) (ω : I → Signal V W) : OnGrid r k (F.play r k x u a l ω) := by
  induction l with
  | nil => exact hg
  | cons i l ih => exact ih.change ..

omit [Fintype V] [Fintype W] in
theorem Board.play_reads (he : ∀ i ∈ l, i ∈ F.linked x u → ω i = τ i) :
    F.play r k x u a l ω = F.play r k x u a l τ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [play_cons,play_cons,ih (fun k h => he k (List.mem_cons_of_mem i h))]
    by_cases h : i ∈ F.linked x u
    · rw [he i List.mem_cons_self h]
    simp [changeWeight,Movable,h]

omit [Fintype V] [Fintype W] in
theorem Board.play_fresh (hi : i ∉ l) (z : Signal V W) :
    F.play r k x u a (i::l) (Function.update ω i z) =
      changeWeight r k x u (F.play r k x u a l ω) (i ∈ F.linked x u) z := by
  rw [play_cons,Function.update_self]
  exact congrArg (fun b => changeWeight r k x u b (i ∈ F.linked x u) z)
    (play_reads fun j hj _ => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _)

omit [Fintype V] [Fintype W] in
theorem Board.play_allowed (hg : OnGrid r k a) (hr : 2 ≤ r) (hk : 0 < k)
    (hp : 0 < discount r k (F.play r k x u a l ω)) :
    0 < discount r k a ∧ ∀ i ∈ l, i ∈ F.linked x u → ω i ≠ some none := by
  induction l with
  | nil => exact ⟨hp,by simp⟩
  | cons i l ih =>
    rw [play_cons] at hp
    obtain ⟨hs,hn⟩ := (F.play_grid x u hg l ω).allowed hr hk hp
    obtain ⟨h,h'⟩ := ih hs
    exact ⟨h,by simpa using And.intro hn h'⟩

include masks hf hr

theorem Masks.play_mean (x : V) (u : W) (a : ℝ) (k : ℕ) (hl : l.Nodup) :
    (masks.draw hf).dist.avg (F.play r k x u a l) = a := by
  induction l with
  | nil => exact Law.avg_const _ _
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
    rw [Draw.dist,refresh_one _ i]
    refine (Law.avg_congr _ ?_).trans (ih h)
    intro τ _
    simp only [Board.play_fresh hi]
    exact masks.mean_change hf hr x u i k _

theorem Masks.play_pair (hg : OnGrid r k a) (hg' : OnGrid r k c)
    (hxy : F.H.Adj x y) (huv : F.G.Adj u v) (hl : l.Nodup) :
    (masks.draw hf).dist.avg (fun ω =>
      F.play r k x u a l ω * F.play r k y v c l ω) ≤ a*c := by
  induction l with
  | nil => exact ((masks.draw hf).dist.avg_const (a*c)).le
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
    rw [Draw.dist,refresh_one _ i]
    apply le_trans _ (ih h)
    apply Law.avg_mono
    intro τ _
    simp only [Board.play_fresh hi]
    exact masks.mean_two hf hr (F.play_grid x u hg _ _) (F.play_grid y v hg' _ _) i hxy huv

end Papers.Paper02
