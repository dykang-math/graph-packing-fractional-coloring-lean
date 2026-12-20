module

public import Papers.Shared.Probability.FiniteSimplex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {V W : Type*} {X R : Finset V} {U C : Finset W} {w Q : V → W → ℝ} {M m η : ℝ}

def rect (w : V → W → ℝ) (X : Finset V) (U : Finset W) := ∑ x ∈ X, ∑ u ∈ U, w x u

theorem rect_transpose (w : V → W → ℝ) (X : Finset V) (U : Finset W) :
    rect (flip w) U X = rect w X U := Finset.sum_comm

theorem rect_sdiff (w : V → W → ℝ) (X : Finset V) (hc : C ⊆ U) :
    rect w X (U \ C) + rect w X C = rect w X U := by
  unfold rect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_sdiff hc

theorem rect_const (a : ℝ) (X : Finset V) (U : Finset W) :
    rect (fun _ _ => a) X U = X.card * (U.card:ℝ) * a := by
  simp [rect,mul_assoc]

theorem rect_mono (h : ∀ x ∈ X, ∀ u ∈ U, w x u ≤ Q x u) :
    rect w X U ≤ rect Q X U :=
  Finset.sum_le_sum fun x hx => Finset.sum_le_sum (h x hx)

theorem rect_bound (h : ∀ x ∈ X, ∀ u ∈ U, w x u ≤ M) :
    rect w X U ≤ X.card * (U.card:ℝ) * M := (rect_mono h).trans_eq (rect_const M X U)

theorem rect_nonneg (h : ∀ x ∈ X, ∀ u ∈ U, 0 ≤ w x u) :
    0 ≤ rect w X U := Finset.sum_nonneg fun x hx => Finset.sum_nonneg (h x hx)

theorem rect_sub_one (w : V → W → ℝ) (X : Finset V) (U : Finset W) :
    rect (fun x u => w x u - 1) X U = rect w X U - X.card * (U.card:ℝ) := by
  simp [rect,Finset.sum_sub_distrib]

def Doubly (X : Finset V) (U : Finset W) (Q : V → W → ℝ) :=
  (∀ x ∈ X, ∀ u ∈ U, 0 ≤ Q x u) ∧
  (∀ x ∈ X, ∑ u ∈ U, Q x u = 1) ∧ (∀ u ∈ U, ∑ x ∈ X, Q x u = 1)

theorem Doubly.transpose (h : Doubly X U Q) : Doubly U X (flip Q) :=
  ⟨fun u hu x hx => h.1 x hx u hu,h.2.2,h.2.1⟩

namespace Capacity

def gap (U : Finset W) (Q : V → W → ℝ) (x : V) := 1 - ∑ u ∈ U, Q x u

def loss (X : Finset V) (U : Finset W) (Q : V → W → ℝ) :=
  ∑ x ∈ X, (gap U Q x)^2

def shift (Q : V → W → ℝ) (x : V) (u : W) (t : ℝ) (y : V) (v : W) :=
  Q y v + if x = y then (if u = v then t else 0) else 0

theorem shift_transpose (Q : V → W → ℝ) (x : V) (u : W) (t : ℝ) :
    flip (shift Q x u t) = shift (flip Q) u x t := by
  funext v y
  by_cases h : x = y <;> by_cases g : u = v <;> simp [flip,shift,h,g]

theorem shift_mem {x : V} {u : W} {t : ℝ} (hq : Q ∈ Set.Icc 0 w)
    (ht : Q x u + t ∈ Set.Icc 0 (w x u)) : shift Q x u t ∈ Set.Icc 0 w := by
  have h (y : V) (v : W) : shift Q x u t y v ∈ Set.Icc 0 (w y v) := by
    have h0 : Q y v ∈ Set.Icc 0 (w y v) := ⟨hq.1 y v,hq.2 y v⟩
    by_cases e : x = y
    · subst y
      by_cases f : u = v
      · subst v; simpa [shift] using ht
      simpa [shift,f] using h0
    simpa [shift,e] using h0
  exact ⟨fun y v => (h y v).1, fun y v => (h y v).2⟩

theorem loss_shift {x : V} {u : W} (hx : x ∈ X) (hu : u ∈ U) (Q : V → W → ℝ) (t : ℝ) :
    loss X U (shift Q x u t) = loss X U Q + (t^2 - 2*t*gap U Q x) := by
  have h (y : V) :
      gap U (shift Q x u t) y ^ 2 = gap U Q y ^ 2 +
        (if x = y then t^2 - 2*t*gap U Q x else 0) := by
    by_cases e : x = y
    · subst y; simp [gap,shift,Finset.sum_add_distrib,hu]; ring
    simp [gap,shift,e]
  simp only [loss,h,Finset.sum_add_distrib,Finset.sum_ite_eq,hx,ite_true]

theorem extreme {a b s : ℝ} (ha : a ∈ Set.Icc 0 b)
    (h : ∀ t, a+t ∈ Set.Icc 0 b → 0 ≤ t*(t-s)) :
    (0 < s → a = b) ∧ (s < 0 → a = 0) := by
  constructor
  · intro hs
    by_contra hh
    have hu := lt_of_le_of_ne ha.2 hh
    let t := min (b-a) (s/2)
    have hp : 0 < t := lt_min (sub_pos.mpr hu) (half_pos hs)
    have ht : a+t ∈ Set.Icc 0 b :=
      ⟨add_nonneg ha.1 hp.le,by linarith only [show t ≤ b-a from min_le_left _ _]⟩
    exact (mul_neg_of_pos_of_neg hp (sub_neg.mpr
      ((min_le_right _ _).trans_lt (half_lt_self hs)))).not_ge (h t ht)
  intro hs
  by_contra hh
  have hu := lt_of_le_of_ne ha.1 (Ne.symm hh)
  let t := max (-a) (s/2)
  have hp : t < 0 := max_lt (neg_neg_of_pos hu) (by linarith)
  have ht : a+t ∈ Set.Icc 0 b :=
    ⟨by linarith only [show -a ≤ t from le_max_left _ _],by linarith only [ha.2,hp]⟩
  exact (mul_neg_of_neg_of_pos hp (sub_pos.mpr
    ((show s < s/2 by linarith).trans_le (le_max_right _ _)))).not_ge (h t ht)

theorem optimal [Fintype V] [Fintype W] (X : Finset V) (U : Finset W) (hw : 0 ≤ w) :
    ∃ Q ∈ Set.Icc 0 w, ∀ x ∈ X, ∀ u ∈ U,
      (0 < gap U Q x + gap X (flip Q) u → Q x u = w x u) ∧
      (gap U Q x + gap X (flip Q) u < 0 → Q x u = 0) := by
  let f (Q : V → W → ℝ) := loss X U Q + loss U X (flip Q)
  have hc : Continuous f := by
    unfold f loss gap flip
    fun_prop
  obtain ⟨Q,hq,hmin⟩ := (isCompact_Icc (a := (0:V → W → ℝ)) (b := w)).exists_isMinOn
    ⟨0,le_refl _,hw⟩ hc.continuousOn
  refine ⟨Q,hq,fun x hx u hu => extreme ⟨hq.1 x u,hq.2 x u⟩ fun t ht => ?_⟩
  have hm : f Q ≤ f (shift Q x u t) := hmin (shift_mem hq ht)
  unfold f at hm
  rw [loss_shift hx hu,shift_transpose,loss_shift hu hx] at hm
  linarith only [hm]

end Capacity

end Papers.Paper02
