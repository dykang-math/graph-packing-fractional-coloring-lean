module

public import Papers.Paper02.Masks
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

variable {r a c : ℝ} {k : ℕ}

theorem OnGrid.interior (hg : OnGrid r k a) (ha : 0 < a) (ht : a < topWeight r k) :
    ∃ l < k, a = (2*r)^l := by
  rcases hg with rfl|⟨l,h,e⟩
  · exact (lt_irrefl _ ha).elim
  exact ⟨l,lt_of_le_of_ne h (fun h' => ht.ne (by rw [e,h']; rfl)),e⟩

theorem OnGrid.promote (hg : OnGrid r k a) (ha : 0 < a) (ht : a < topWeight r k) :
    OnGrid r k (2*r*a) := by
  obtain ⟨l,hl,rfl⟩ := hg.interior ha ht
  exact .inr ⟨l+1,hl,(pow_succ' _ _).symm⟩

theorem OnGrid.open_discount (hg : OnGrid r k a) (ha : 0 < a) (ht : a < topWeight r k)
    (hr : 2 ≤ r) : 0 < discount r k a := by
  obtain ⟨l,hl,rfl⟩ := hg.interior ha ht
  rw [discount_pow hr]
  exact mul_pos ha (sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hl))).mpr
    (Nat.cast_lt.mpr hl)))

theorem OnGrid.promote_discount (hg : OnGrid r k a) (ha : 0 < a) (ht : a < topWeight r k)
    (hr : 2 ≤ r) : discount r k (2*r*a) = 2*r*(discount r k a-a/k) := by
  obtain ⟨l,hl,rfl⟩ := hg.interior ha ht
  rw [← pow_succ',discount_pow hr,discount_pow hr,Nat.cast_add,Nat.cast_one,pow_succ']
  ring

def Movable (r : ℝ) (k : ℕ) (a : ℝ) (hit : Prop) :=
  hit ∧ 0 < a ∧ a < topWeight r k

def shift (r : ℝ) (x : V) (u : W) (a : ℝ) : Signal V W → ℝ
  | none => a
  | some none => 0
  | some (some S) => if (x,u) ∈ S then 2*r*a else 0

def changeWeight (r : ℝ) (k : ℕ) (x : V) (u : W) (a : ℝ) (hit : Prop) (z : Signal V W) :=
  if Movable r k a hit then shift r x u a z else a

variable {hit : Prop}

theorem OnGrid.change (hg : OnGrid r k a) (x : V) (u : W) (hit : Prop) (z : Signal V W) :
    OnGrid r k (changeWeight r k x u a hit z) := by
  unfold changeWeight
  split
  next h =>
    rcases z with _|(_|S)
    · exact hg
    · exact .inl rfl
    rw [shift]
    split
    · exact hg.promote h.2.1 h.2.2
    exact .inl rfl
  exact hg

theorem OnGrid.allowed (hg : OnGrid r k a) (hr : 2 ≤ r) (hk : 0 < k)
    {z : Signal V W} (hp : 0 < discount r k (changeWeight r k x u a hit z)) :
    0 < discount r k a ∧ (hit → z ≠ some none) := by
  unfold changeWeight at hp
  split at hp
  next h =>
    refine ⟨hg.open_discount h.2.1 h.2.2 hr,fun _ e => ?_⟩
    simp [e,shift] at hp
  next h =>
    refine ⟨hp,fun hhit => (h ⟨hhit,hp.trans_le (hg.discounted hr).2,
      lt_of_le_of_ne (hg.bounds hr).2 ?_⟩).elim⟩
    intro e
    rw [e,discount_top hr hk] at hp
    exact lt_irrefl _ hp

variable [Fintype I] [Fintype V] [Fintype W] {F : Board V W I}
  (masks : Masks F r) (hf : F.Valid) (hr : 2 ≤ r)

include hf masks hr

theorem Masks.mean_shift (h : i ∈ F.linked x u) (a : ℝ) :
    ((masks.draw hf).law i).avg (shift r x u a) = a := by
  have he := masks.include_prob i x u (Board.mem_linked.mp h).1.2 (Board.mem_linked.mp h).2.2
  have hs (S : Finset (V × W)) :
      shift r x u a (some (some S)) = 2*r*a * flag ((x,u) ∈ S) := by
    by_cases h₀ : (x,u) ∈ S <;> simp [shift,flag,h₀]
  simp only [draw,signal_avg,hs,Law.avg_mul]
  unfold Law.prob at he
  rw [he]
  have h₀ : 0 < r := by linarith only [hr]
  simp only [shift]
  field_simp
  ring

theorem Masks.mean_change (x : V) (u : W) (i : I) (k : ℕ) (a : ℝ) :
    ((masks.draw hf).law i).avg (changeWeight r k x u a (i ∈ F.linked x u)) = a := by
  unfold changeWeight
  by_cases h : Movable r k a (i ∈ F.linked x u)
  · simpa only [ite_eq_left h] using masks.mean_shift hf hr h.1 a
  simp only [ite_eq_right h,Law.avg_const]

theorem Masks.discount_change (hg : OnGrid r k a) (x : V) (u : W) (i : I) :
    discount r k a - (2*theta F.M/k)*a*(if i ∈ F.linked x u then F.q i else 0) ≤
      ((masks.draw hf).law i).avg (fun z =>
        discount r k (changeWeight r k x u a (i ∈ F.linked x u) z)) := by
  by_cases h : Movable r k a (i ∈ F.linked x u)
  · have he := masks.include_prob i x u (Board.mem_linked.mp h.1).1.2 (Board.mem_linked.mp h.1).2.2
    have hs (S : Finset (V × W)) : discount r k (shift r x u a (some (some S))) =
        2*r*(discount r k a-a/k)*flag ((x,u) ∈ S) := by
      by_cases h₀ : (x,u) ∈ S <;>
        simp [shift,flag,h₀,hg.promote_discount h.2.1 h.2.2 hr]
    simp only [changeWeight,ite_eq_left h,ite_eq_left h.1,draw,signal_avg,hs,Law.avg_mul]
    unfold Law.prob at he
    rw [he]
    simp only [shift,discount_zero]
    have h₀ : 0 < r := by linarith only [hr]
    have h₁ : 0 < k := by
      obtain ⟨_,hl,_⟩ := hg.interior h.2.1 h.2.2
      exact Nat.zero_lt_of_lt hl
    apply le_of_eq
    field_simp
    ring
  simp only [changeWeight,ite_eq_right h,Law.avg_const]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (div_nonneg
    (mul_nonneg (by norm_num) hf.large.th.le) (by positivity)) (hg.bounds hr).1)
      (by split; exact hf.q0 i; exact le_rfl))

end Papers.Paper02
