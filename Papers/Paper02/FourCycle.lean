module

public import Papers.Paper02.Walks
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

open Papers.Shared
variable {e z : V ≃ W} {B : Arena V W} {φ : V → W → ℝ}


namespace Rotation

variable {a : V → V → ℝ} {z t : V}

theorem opposite (h : Rich X a M m) (h' : Rich X (flip a) M m)
    (hc : (X.card:ℝ) = m) (hm : 2 ≤ M) (hp : 0 < m) (hd : 0 ≤ d)
    (hl : 32*M^2*(d+1) ≤ m) (hg : Deg H X d) (hx : x ∈ X) :
    ∃ z ∈ X, z ≠ x ∧ ¬ H.Adj x z ∧
      z ∈ reached a X (out a X x) d ∧ z ∈ reached (flip a) X (out (flip a) X x) d := by
  let Y := reached a X (out a X x) d
  let Z := reached (flip a) X (out (flip a) X x) d
  have hy : Y ⊆ X := Finset.filter_subset _ _
  have hz : Z ⊆ X := Finset.filter_subset _ _
  have hc₁ : ((Y ∪ Z).card:ℝ) + (Y ∩ Z).card = Y.card + (Z.card:ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter Y Z
  have hc₂ : ((Y ∪ Z).card:ℝ) ≤ m :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.union_subset hy hz))).trans_eq hc
  have ht : d+1 < m/3 := by
    have h2 := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hm 2
    linarith only [hd,hl,mul_le_mul_of_nonneg_right h2 (show 0 ≤ d+1 by positivity)]
  have hv : d+1 < ((Y ∩ Z).card:ℝ) := by
    have h₁ : 2*m/3 ≤ Y.card := h.many hc hm hp hd hl hx
    have h₂ : 2*m/3 ≤ Z.card := h'.many hc hm hp hd hl hx
    linarith only [hc₁,hc₂,ht,h₁,h₂]
  obtain ⟨z,hz,hn,ha⟩ := escape (Finset.inter_subset_left.trans hy) hg hx hv
  exact ⟨z,hy (Finset.mem_inter.mp hz).1,hn,ha,Finset.mem_inter.mp hz⟩

theorem middle (hg : Deg H X d) (hy : y ∈ X)
    (hz : z ∈ reached a X (out a X x) d) :
    ∃ t ∈ X, t ≠ y ∧ ¬H.Adj y t ∧ 0 < a x t ∧ 0 < a t z := by
  have hs : incoming a (out a X x) z ⊆ X :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  obtain ⟨t,ht,hn,ha⟩ := escape hs hg hy (Finset.mem_filter.mp hz).2
  obtain ⟨ho,hz⟩ := Finset.mem_filter.mp ht
  exact ⟨t,hs ht,hn,ha,(Finset.mem_filter.mp ho).2,hz⟩

def Arcs (H : SimpleGraph V) (X : Finset V) (a : V → V → ℝ) :=
  ∀ x ∈ X, ∀ y ∈ X, 0 < a x y → x ≠ y ∧ ¬ H.Adj x y

def cycle (x y z t : V) : Equiv.Perm V :=
  (Equiv.swap x y).trans ((Equiv.swap x z).trans (Equiv.swap x t))

structure Turn (H : SimpleGraph V) (X : Finset V) (a : V → V → ℝ) (R : Finset V)
    (π : Equiv.Perm V) : Prop where
  sub : R ⊆ X
  fix : ∀ i ∉ R, π i = i
  step : ∀ i ∈ R, 0 < a i (π i)
  indep : ∀ i ∈ R, ∀ j ∈ R, ¬ H.Adj i j

theorem four_cycle (hc : (X.card:ℝ) = m) (hm : 2 ≤ M) (hp : 0 < m) (hd : 0 ≤ d)
    (hl : 32*M^2*(d+1) ≤ m) (hg : Deg H X d) (hx : x ∈ X)
    (h : Rich X a M m) (h' : Rich X (flip a) M m) (ha : Arcs H X a) :
    ∃ R, x ∈ R ∧ ∃ π, Turn H X a R π := by
  obtain ⟨z,hz,hzx,hxz,h₁,h₂⟩ := opposite h h' hc hm hp hd hl hg hx
  obtain ⟨y,hy,_,_,hxy,hyz⟩ := middle hg hx h₁
  obtain ⟨t,ht,hty,hyt,htx,hzt⟩ := middle hg hy h₂
  obtain ⟨exy,nxy⟩ := ha x hx y hy hxy
  obtain ⟨eyz,nyz⟩ := ha y hy z hz hyz
  obtain ⟨ezt,nzt⟩ := ha z hz t ht hzt
  obtain ⟨etx,ntx⟩ := ha t ht x hx htx
  refine ⟨{x,y,z,t},by simp,cycle x y z t,?_,?_,?_,?_⟩
  · exact Finset.insert_subset hx (Finset.insert_subset hy
      (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr ht)))
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [cycle,Equiv.swap_apply_of_ne_of_ne,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]
  · have ax : cycle x y z t x = y := by
      simp [cycle,Equiv.swap_apply_def,exy.symm,eyz,hty.symm]
    have ay : cycle x y z t y = z := by
      simp [cycle,Equiv.swap_apply_def,hzx,ezt]
    have az : cycle x y z t z = t := by
      simp [cycle,Equiv.swap_apply_def,hzx,eyz.symm]
    have at' : cycle x y z t t = x := by
      simp [cycle,Equiv.swap_apply_def,etx,hty,ezt.symm]
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · rwa [ax]
    · rwa [ay]
    · rw [az]; exact hzt
    rw [at']; exact htx
  intro i hi j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    first | exact H.loopless.irrefl _ | assumption | exact fun h => (by first | exact nxy h.symm | exact nyz h.symm | exact nzt h.symm | exact ntx h.symm | exact hxz h.symm | exact hyt h.symm)

end Rotation

end Papers.Paper02
