module

public import Papers.Paper02.TrialOrder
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


include masks hf hr

theorem Masks.play_discount (hg : OnGrid r k a) (x : V) (u : W)
    {l : List I} (hl : l.Nodup) :
    discount r k a - (2*theta F.M/k)*a *
      (∑ i ∈ l.toFinset, if i ∈ F.linked x u then F.q i else 0) ≤
    (masks.draw hf).dist.avg (fun ω => discount r k (F.play r k x u a l ω)) := by
  induction l with
  | nil =>
    simp [Board.play,Law.avg_const]
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
    let D := (masks.draw hf).dist
    let q := if i ∈ F.linked x u then F.q i else 0
    let C := 2*theta F.M/k
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),Draw.dist,refresh_one _ i]
    apply le_trans (b := D.avg fun τ => discount r k (F.play r k x u a l τ) -
      C*F.play r k x u a l τ*q)
    · rw [Law.avg_sub,mul_right,Law.avg_mul]
      change _ ≤ _ - C*((masks.draw hf).dist.avg (F.play r k x u a l))*q
      rw [masks.play_mean hf hr x u a k h]
      unfold C q D
      linarith only [ih h]
    apply Law.avg_mono
    intro τ _
    simp only [Board.play_fresh hi]
    exact masks.discount_change hf hr (F.play_grid x u hg l τ) x u i

/-- Apply all trials once, using the same order for every cell. -/
def Board.reweight (F : Board V W I) (r : ℝ) (k : ℕ) (w : V → W → ℝ)
    (ω : I → Signal V W) (x : V) (u : W) :=
  F.play r k x u (w x u) Finset.univ.toList ω

variable {w : V → W → ℝ}

theorem Masks.mean_discount (hg : OnGrid r k (w x u)) :
    discount r k (w x u) - (2*theta F.M/k)*w x u*F.weight (F.linked x u) ≤
      (masks.draw hf).dist.avg (fun ω => discount r k (F.reweight r k w ω x u)) := by
  have he := masks.play_discount hf hr hg x u (Finset.nodup_toList Finset.univ)
  rw [Finset.toList_toFinset,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter] at he
  exact he

theorem Masks.update (hlim : topWeight r k ≤ F.M)
    (hg : ∀ x ∈ F.X, ∀ u ∈ F.U, OnGrid r k (w x u)) :
    Update F (masks.draw hf) w (F.reweight r k w) (discount r k) := by
  have b (a) (ha : OnGrid r k a) : a ∈ Set.Icc 0 F.M :=
    ⟨(ha.bounds hr).1,(ha.bounds hr).2.trans hlim⟩
  have d (a) (ha : OnGrid r k a) : discount r k a ∈ Set.Icc 0 F.M :=
    ⟨(ha.discounted hr).1,(ha.discounted hr).2.trans (b a ha).2⟩
  have g (ω) (x) (hx : x ∈ F.X) (u) (hu : u ∈ F.U) :
      OnGrid r k (F.reweight r k w ω x u) := F.play_grid _ _ (hg _ hx _ hu) _ _
  exact ⟨fun x hx u hu => b _ (hg x hx u hu),fun ω x hx u hu => b _ (g ω x hx u hu),
    fun x _ u _ => masks.play_mean hf hr x u _ _ (Finset.nodup_toList _),
    fun _ _ _ _ _ _ he => Board.play_reads fun i _ hi => he i hi,
    fun x hx u hu => d _ (hg x hx u hu),fun ω x hx u hu => d _ (g ω x hx u hu)⟩

omit masks hf hr in
theorem Board.reweight_allowed (hg : OnGrid r k (w x u)) (hr : 2 ≤ r) (hk : 0 < k)
    (masks : Masks F r) (hf : F.Valid) (ω : I → Signal V W)
    (hp : 0 < discount r k (F.reweight r k w ω x u)) :
    0 < discount r k (w x u) ∧ (masks.draw hf).silent (F.linked x u) ω := by
  have ⟨ha,hb⟩ := Board.play_allowed hg hr hk hp
  exact ⟨ha,fun i hi => hb i (by simp) hi⟩

end Papers.Paper02
