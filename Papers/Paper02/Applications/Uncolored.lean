module

public import Papers.Paper02.Applications.Clique
public import Papers.Paper02.Applications.Threshold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}

/-- A labeling of bandwidth at most d. -/
def bandwidthFamily (d : ℕ) : Family := fun {V} _ H =>
  ∃ e : V ≃ Fin (Fintype.card V),
    ∀ x y, H.Adj x y → (e x).val ≤ (e y).val + d ∧ (e y).val ≤ (e x).val + d

def allGraphs : Family := fun _ => True

theorem blocks_bandwidth (n d : ℕ) : bandwidthFamily d (blocks n d) := by
  let e := finCongr (Fintype.card_fin n).symm
  refine ⟨e,?_⟩
  intro x y h
  have hx : (e x).val = x.val := rfl
  have hy : (e y).val = y.val := rfl
  rw [hx,hy]
  exact block_bandwidth h

theorem size_of_last_block (hd : 1 ≤ d) (hn : 2*d < n) :
    ∃ t : ℕ, t < n ∧ n ≤ t*(d+1) ∧ t*d ≤ 2*n := by
  let u := (n-1)/(d+1)
  have hu : u < n-1 := Nat.div_lt_self (by omega) (by omega)
  have hl : n-1 < (u+1)*(d+1) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have he : u*(d+1) ≤ n-1 := Nat.div_mul_le_self ..
  refine ⟨u+1,by omega,by omega,?_⟩
  rw [Nat.mul_succ] at he
  rw [Nat.succ_mul,two_mul]
  exact Nat.add_le_add ((Nat.le_add_right ..).trans (he.trans (Nat.sub_le ..))) (by omega)

/-- The lower bound holds without restrictions on the family. The upper bound
needs only the corresponding consecutive union of cliques. -/
theorem plain_gap {C : Family} (hd : 1 ≤ d) (hn : 2*d < n) (hC : C (blocks n d)) :
    (n:ℝ)/(4*d) ≤ gap n d C ∧ gap n d C ≤ 2*n/(d:ℝ) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdp := zero_lt_one.trans_le hd'
  have hp : 0 < n := by omega
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hp
  constructor
  · apply gap_lower hp (by positivity) (div_le_self hn'.le (by linarith only [hd']))
    intro V W _ _ hv hw H G _ _ hD _ hg
    apply sauer_spencer H G (hv.trans hw.symm)
    have hx := (le_div_iff₀ (by positivity)).mp hg
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (Nat.cast_nonneg (α := ℝ) G.maxDegree)
    rw [hv]
    exact_mod_cast (show (2:ℝ)*H.maxDegree*G.maxDegree < n by linarith only [hx,hh,hn'])
  obtain ⟨t,ht,hu,h⟩ := size_of_last_block hd hn
  have h₁ := gap_upper hp (Fintype.card_fin n) (Fintype.card_fin n) _ _
    (blocks_degree (show d < n by omega)).le hC (blocks_not_pack ht hu)
  rw [headClique_degree ht] at h₁
  exact h₁.trans ((le_div_iff₀ hdp).mpr (by exact_mod_cast h))

theorem unrestricted_threshold (hd : 1 ≤ d) (hn : 2*d < n) :
    IsLeast {k | UniversalAt n d allGraphs k} (threshold n d allGraphs) ∧
    (n:ℝ)/(4*d) ≤ gap n d allGraphs ∧ gap n d allGraphs ≤ 2*n/(d:ℝ) :=
  ⟨threshold_isLeast (by omega) d _,plain_gap hd hn trivial⟩

theorem bandwidth_threshold (hd : 1 ≤ d) (hn : 2*d < n) :
    IsLeast {k | UniversalAt n d (bandwidthFamily d) k} (threshold n d (bandwidthFamily d)) ∧
    (n:ℝ)/(4*d) ≤ gap n d (bandwidthFamily d) ∧ gap n d (bandwidthFamily d) ≤ 2*n/(d:ℝ) :=
  ⟨threshold_isLeast (by omega) d _,plain_gap hd hn (blocks_bandwidth n d)⟩

end Papers.Paper02
