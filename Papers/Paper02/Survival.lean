module

public import Papers.Paper02.Transition
public import Papers.Paper02.SurvivalBounds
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


def Ample (X : Finset V) (U : Finset W) (w : V → W → ℝ) (M n : ℝ) (j : ℕ) :=
  ∀ x ∈ X, time M j-j*sigma M ≤ line U w id n x

structure Survival (B : Arena V W) (s : Stage V W) (j : ℕ) : Prop where
  core : Core B s j id
  budget : InBox s.X s.U s.w (1/guardWeight B.M j)
  rows : Ample s.X s.U s.w B.M B.n j
  cols : Ample s.U s.X (flip s.w) B.M B.n j

theorem Ample.heavy {w : V → W → ℝ}
    (h : Ample X U w M n j) (hw : Window M n m j) {η : ℝ}
    (he : 1/(8*M) ≤ η) : Heavy X U w m η := by
  intro x hx
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) hw.mp.le).trans
    (hw.heavy_guard.trans ((le_div_iff₀ hw.np).mp (h x hx)))

variable [Fintype V] [Fintype W]

theorem Survival.prepare (h : Survival B s j) (hb : B.Valid) (hj : j ≤ last B.M) :
    Prepared B s j id := by
  have hw := hb.window hj h.core.shape
  have he : 1/(8*B.M) ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hw.large.one])
  exact ⟨h.core,fun x hx u hu => ⟨(h.budget x hx u hu).1,
    (h.budget x hx u hu).2.trans (hw.large.budget _)⟩,
    fun x hx u hu => ⟨(h.budget x hx u hu).1,le_rfl⟩,h.rows.heavy hw he,h.cols.heavy hw he⟩

theorem survival_initial (hb : B.Valid) (e : V ≃ W) : Survival B (Stage.initial e) 0 := by
  have hn := hb.bounds.np.ne'
  refine ⟨core_initial hb _ _,?_,?_,?_⟩
  · intro x _ u _
    simp [Stage.initial,guardWeight,time]
  · intro x _
    simp [Stage.initial,line,time,hb.nw,div_self hn]
  intro u _
  simp [Stage.initial,line,flip,time,hb.nv,div_self hn]

omit [Fintype V] [Fintype W] in
/-- Uniform matrix cap and support transfer, also used with discounted weights. -/
theorem Prepared.support (h : Prepared B s j Φ) (hw : Window B.M B.n s.X.card j)
    {a : ℝ} (ha : 1/2 ≤ a)
    (hcap : ∀ x ∈ s.X, ∀ u ∈ s.U, Q x u ≤ s.weights Φ x u / (a*s.X.card)) :
    (∀ x ∈ s.X, ∀ u ∈ s.U, Q x u ≤ 2*B.M/s.X.card) ∧
    (∀ x ∈ s.X, ∀ u ∈ s.U, 0 < Q x u → 0 < s.weights Φ x u) := by
  have hm := hw.mp
  have hp : 0 < a := by linarith only [ha]
  constructor
  · intro x hx u hu
    apply (hcap x hx u hu).trans
    rw [div_le_div_iff₀ (by positivity) hm]
    apply (mul_le_mul_of_nonneg_right (h.weights x hx u hu).2 hm.le).trans
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hw.large.pos.le hm.le)]
  intro x hx u hu hq
  exact pos_of_mul_pos_left
    (show 0 < s.weights Φ x u * (a*s.X.card)⁻¹ by
      rw [← div_eq_mul_inv]; exact hq.trans_le (hcap x hx u hu)) (by positivity)

theorem Survival.matrix (h : Survival B s j) (hb : B.Valid) (hj : j ≤ last B.M) :
    ∃ Q, Doubly s.X s.U Q ∧ ∀ x ∈ s.X, ∀ u ∈ s.U,
      Q x u ≤ s.w x u / ((1-1/(2*B.M))*s.X.card) := by
  have hw := hb.window hj h.core.shape
  have he : 1/(8*B.M) < 1/4 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith only [hw.large.one])
  simpa only [show 4*(1/(8*B.M)) = 1/(2*B.M) by ring,Stage.weights,id] using
    (h.prepare hb hj).balance hb hj le_rfl he (h.rows.heavy hw le_rfl) (h.cols.heavy hw le_rfl)

theorem Large.fee (h : Large M) : 1/2 ≤ 1-1/(2*M) := by
  rw [show 1/(2*M) = (1/M)/2 by ring]
  linarith only [h.reciprocal]

theorem Survival.linked_mass (h : Survival B s j) (hb : B.Valid) (hj : j ≤ last B.M)
    (hf : (B.board s.X s.U Q).Valid)
    (hcap : ∀ x ∈ s.X, ∀ u ∈ s.U, Q x u ≤ s.w x u / ((1-1/(2*B.M))*s.X.card))
    (hρ : B.d*B.b ≤ (1-2/B.M)*B.n) (hx : x ∈ s.X) (hu : u ∈ s.U) :
    let F := B.board s.X s.U Q
    guardWeight B.M j*F.weight (F.linked x u) ≤ (1-1/B.M)*time B.M j := by
  let F := B.board s.X s.U Q
  have hw := hb.window hj h.core.shape
  have hc := mul_pos (show 0 < 1-1/(2*B.M) by linarith only [hw.large.fee]) hw.mp
  have hp := hw.large.guard_pos j
  have ha : ((F.linked x u).card:ℝ) ≤
      (time B.M j+j*sigma B.M)^2*(B.d*B.b) := by
    have he : ((F.linked x u).card:ℝ) ≤
        (nb B.H s.X x).card*((nb B.G s.U u).card:ℝ) := by
      exact_mod_cast hf.area_card (nb B.H s.X x) (nb B.G s.U u)
    let e₁ := h.core.shape.2.2.1 x hx
    let e₂ := h.core.shape.2.2.2 u hu
    exact he.trans ((mul_le_mul e₁ e₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans e₁)).trans_eq
      (by ring))
  apply le_of_mul_le_mul_right _ hc
  apply le_trans _ (ha.trans (hw.incompatible hρ))
  unfold Board.weight
  rw [Finset.mul_sum,Finset.sum_mul]
  apply le_trans (b := ∑ _i ∈ F.linked x u, (1:ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  have hi := (le_div_iff₀ hc).mp (hcap _ (entry_spec i).1.1 _ (entry_spec i).1.2)
  apply (mul_le_mul_of_nonneg_left hi hp.le).trans
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (h.budget _ (entry_spec i).1.1 _ (entry_spec i).1.2).2

end Papers.Paper02
