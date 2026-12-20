module

public import Papers.Paper02.Stages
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
variable {B : Arena V W} {s s' : Stage V W} {Φ : ℝ → ℝ} {Q : V → W → ℝ} {e : V ≃ W}


variable {r a : ℝ} {k l : ℕ}

def level (r w : ℝ) := ⌊Real.log w / Real.log (2*r)⌋₊
def topWeight (r : ℝ) (k : ℕ) := (2*r)^k

def discount (r : ℝ) (k : ℕ) (w : ℝ) :=
  w*(1-(level r w:ℝ)/k)

def OnGrid (r : ℝ) (k : ℕ) (w : ℝ) :=
  w = 0 ∨ ∃ l ≤ k, w = (2*r)^l

theorem level_pow (hr : 2 ≤ r) (l : ℕ) : level r ((2*r)^l) = l := by
  have hp : 0 < Real.log (2*r) := Real.log_pos (by linarith)
  rw [level,Real.log_pow,mul_div_cancel_right₀ _ hp.ne',Nat.floor_natCast]

theorem level_limit (hr : 2 ≤ r) (hm : 1 ≤ M) : topWeight r (level r M) ≤ M := by
  have ha : 1 < 2*r := by linarith only [hr]
  have hp := Real.log_pos ha
  have hq : 0 < 2*r := by linarith only [ha]
  rw [topWeight,← Real.log_le_log_iff (by positivity) (by linarith only [hm]),Real.log_pow]
  exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hm) hp.le))

theorem discount_pow (hr : 2 ≤ r) (k l : ℕ) :
    discount r k ((2*r)^l) = (2*r)^l*(1-(l:ℝ)/k) := by rw [discount,level_pow hr]

@[simp] theorem discount_zero (r : ℝ) (k : ℕ) : discount r k 0 = 0 := by simp [discount]

@[simp] theorem discount_one (r : ℝ) (k : ℕ) : discount r k 1 = 1 := by simp [discount,level]

theorem discount_top (hr : 2 ≤ r) (hk : 0 < k) :
    discount r k (topWeight r k) = 0 := by
  rw [topWeight,discount_pow hr,div_self (Nat.cast_pos.mpr hk).ne',sub_self,mul_zero]

theorem OnGrid.bounds (h : OnGrid r k a) (hr : 2 ≤ r) :
    a ∈ Set.Icc 0 (topWeight r k) := by
  have hb : 1 ≤ 2*r := by linarith only [hr]
  have hp : 0 ≤ 2*r := by linarith only [hr]
  rcases h with rfl|⟨l,hle,rfl⟩
  · exact ⟨le_rfl,pow_nonneg hp _⟩
  exact ⟨pow_nonneg hp _,pow_le_pow_right₀ hb hle⟩

theorem OnGrid.discounted (h : OnGrid r k a) (hr : 2 ≤ r) :
    discount r k a ∈ Set.Icc 0 a := by
  have ha := (h.bounds hr).1
  rcases h with rfl|⟨l,hle,rfl⟩
  · simp
  rw [discount_pow hr]
  have hh : (l:ℝ)/k ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hle) (by positivity)
  exact ⟨mul_nonneg ha (sub_nonneg.mpr hh),
    mul_le_of_le_one_right ha (sub_le_self _ (by positivity))⟩

/-- The maximum includes zero, realizing the empty-neighborhood convention. -/
def worst (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V) (U : Finset W)
    (w : V → W → ℝ) (b n : ℝ) (x : V) :=
  (insert 0 ((nb H X x).image (edge G U w b n x))).max' (Finset.insert_nonempty ..)

variable {w : V → W → ℝ}

theorem worst_nonneg : 0 ≤ worst H G X U w b n x := Finset.le_max' _ _ (Finset.mem_insert_self ..)

theorem edge_le_worst (hy : y ∈ X) (ha : H.Adj x y) :
    edge G U w b n x y ≤ worst H G X U w b n x :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_nb.mpr ⟨hy,ha⟩)))

theorem worst_le (ha : 0 ≤ a)
    (he : ∀ y ∈ X, H.Adj x y → edge G U w b n x y ≤ a) :
    worst H G X U w b n x ≤ a := by
  apply Finset.max'_le
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
  exact he _ (mem_nb.mp hy).1 (mem_nb.mp hy).2

def Reserve (H : SimpleGraph V) (G : SimpleGraph W) (X : Finset V) (U : Finset W)
    (w : V → W → ℝ) (Φ : ℝ → ℝ) (b n M : ℝ) (j : ℕ) :=
  ∀ x ∈ X, 15*time M j/16-j*sigma M ≤ line U w Φ n x - worst H G X U w b n x/16

structure Good (B : Arena V W) (r : ℝ) (s : Stage V W) (j : ℕ) : Prop where
  core : Core B s j (discount r (level r B.M))
  grid : ∀ x ∈ s.X, ∀ u ∈ s.U, OnGrid r (level r B.M) (s.w x u)
  rows : Reserve B.H B.G s.X s.U s.w (discount r (level r B.M)) B.b B.n B.M j
  cols : Reserve B.G B.H s.U s.X (flip s.w) (discount r (level r B.M)) B.d B.n B.M j

end Papers.Paper02
