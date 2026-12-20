module

public import Papers.Paper02.Applications.Copies
public import Papers.Paper02.LocalPacking
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}


/-- The exact integer in the coloring application of Theorem 1.3. -/
def localColors (c r : ℝ) (d : ℕ) := ⌈(d:ℝ)/(c*L r d)⌉₊

theorem LocalAt.colorable (pack : LocalAt c) (hc : 0 < c)
    [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hr : 2 ≤ r) (hl : LocallyFractional H r) (hd : 2 ≤ H.maxDegree) :
    H.Colorable (localColors c r H.maxDegree) := by
  let s := localColors c r H.maxDegree
  let m := Fintype.card V
  have hd' : 0 < H.maxDegree := by omega
  have hm : 0 < m := hd'.trans_le (max_card H)
  let _ : Nonempty V := Fintype.card_pos_iff.mp hm
  have hdm : H.maxDegree < m := H.maxDegree_lt_card_verts
  have hL : 0 < L r H.maxDegree := zero_lt_one.trans_le (one_le_L ..)
  have hs : 0 < s := Nat.ceil_pos.mpr (by positivity)
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  have hr' : 0 < r := by linarith only [hr]
  have he : Fintype.card (Fin s × V) = s*m := by rw [Fintype.card_prod,Fintype.card_fin]
  have hl' : LocallyFractional (copies (Fin s) H) r :=
    hl.pullback hr' Prod.snd (fun _ _ h => h.2)
  apply colorable_of_copies_pack hs
  refine pack (s*m) (Nat.mul_pos hs hm) r hr _ _ he he _ _ hl' ?_
  rw [copies_maxDegree,copies_maxDegree,SimpleGraph.maxDegree_top,
    min_eq_left (show H.maxDegree ≤ Fintype.card V - 1 by change H.maxDegree ≤ m-1; omega)]
  have h : (H.maxDegree:ℝ) ≤ s*(c*L r H.maxDegree) :=
    (div_le_iff₀ (mul_pos hc hL)).mp (Nat.le_ceil _)
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le m 1))
    (Nat.cast_nonneg H.maxDegree)).trans
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m)).trans
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

theorem localColors_le (hr : 2 ≤ r) (hd : 2 ≤ d) :
    (localColors packingConstant r d:ℝ) ≤ 100002*d*Real.log r / Real.log d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hld := Real.log_pos (show 1 < (d:ℝ) by linarith only [hd'])
  have hlr := log_two_lower.trans (Real.log_le_log (by norm_num) hr)
  have hpos : 0 < Real.log r := by linarith only [hlr]
  have hp : 0 < L r d := zero_lt_one.trans_le (one_le_L ..)
  have he : (d:ℝ)/(packingConstant*L r d) ≤
      100000*d*Real.log r / Real.log d := by
    apply (div_le_div_of_nonneg_left (Nat.cast_nonneg d)
      (mul_pos packingConstant_pos (div_pos hld hpos))
      (mul_le_mul_of_nonneg_left (le_max_right 1 _) packingConstant_pos.le)).trans
    unfold packingConstant
    exact le_of_eq (by field_simp)
  have hh : 0 ≤ (d:ℝ)/(packingConstant*L r d) :=
    div_nonneg (Nat.cast_nonneg d) (mul_pos packingConstant_pos hp).le
  apply (Nat.ceil_lt_add_one hh).le.trans
  apply (add_le_add_left he 1).trans
  field_simp
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < d by linarith only [hd'])
  linarith only [hlog,mul_le_mul_of_nonneg_left hlr (Nat.cast_nonneg (α := ℝ) d)]

/-- The local fractional hypothesis suffices for the ordinary chromatic bound. -/
theorem local_chromatic_bound [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hr : 2 ≤ r) (hl : LocallyFractional H r) (hd : 2 ≤ H.maxDegree) :
    H.chromaticNumber ≤ ↑(localColors packingConstant r H.maxDegree) ∧
    (localColors packingConstant r H.maxDegree:ℝ) ≤
      100002*H.maxDegree*Real.log r / Real.log H.maxDegree :=
  ⟨(local_at_constant.colorable packingConstant_pos H hr hl hd).chromaticNumber_le,
    localColors_le hr hd⟩

end Papers.Paper02
