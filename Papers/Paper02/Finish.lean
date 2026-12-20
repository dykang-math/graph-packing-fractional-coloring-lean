module

public import Papers.Paper02.Discount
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


variable {r : ℝ} {w : V → W → ℝ}

theorem Reserve.heavy (hr : Reserve H G X U w Φ b n M j) (hw : Window M n m j) :
    Heavy X U (fun x u => Φ (w x u)) m (1/8) := by
  intro x hx
  have h : 15*time M j/16-j*sigma M ≤ line U w Φ n x :=
    (hr _ hx).trans (sub_le_self _ (div_nonneg worst_nonneg (by norm_num)))
  rw [show (1-1/8)*m = 7*m/8 by ring]
  exact hw.line.trans ((le_div_iff₀ hw.np).mp h)

variable [Fintype V] [Fintype W]

theorem Good.prepare (h : Good B r s j) (hb : B.Valid) (hr : 2 ≤ r) (hj : j ≤ last B.M) :
    Prepared B s j (discount r (level r B.M)) := by
  have hw := hb.window hj h.core.shape
  refine ⟨h.core,?_,fun x hx u hu => (h.grid x hx u hu).discounted hr,h.rows.heavy hw,h.cols.heavy hw⟩
  intro x hx u hu
  have e := (h.grid x hx u hu).bounds hr
  exact ⟨e.1,e.2.trans (level_limit hr hb.bounds.large.one)⟩

theorem Good.finish (h : Good B r s (last B.M)) (hb : B.Valid) (hr : 2 ≤ r) :
    ∃ z, Extends s.X s.e z ∧ IsPacking B.H B.G z :=
  (h.prepare hb hr le_rfl).finish hb

/-- The terminal implication is valid without the local fractional hypotheses. -/
def Lemma32 : Prop :=
  ∃ D : ℕ, 0 < D ∧
    ∀ {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
      [DecidableRel H.Adj] [DecidableRel G.Adj],
      Fintype.card V = Fintype.card W →
      D ≤ H.maxDegree → H.maxDegree ≤ G.maxDegree →
      (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree →
      (H.maxDegree:ℝ)*G.maxDegree ≤ Real.log H.maxDegree * Fintype.card V →
      let B := Arena.ofGraphs H G
      ∀ r : ℝ, 2 ≤ r → ∀ s, Good B r s (last B.M) →
        ∃ z, Extends s.X s.e z ∧ IsPacking H G z

theorem lemma32 : Lemma32 := by
  obtain ⟨D,hD,hM⟩ := scale_eventually (2^200)
  refine ⟨D,hD,?_⟩
  intro V W _ _ H G _ _ he hd ho hl hu B r hr s h
  exact h.finish (Arena.ofGraphs_valid H G he ho (hM _ hd) hl hu) hr

omit [Fintype V] [Fintype W] in
theorem initial_reserve (hn : (U.card:ℝ) = n) (hp : 0 < n)
    (hb : 0 < b) (hd : Deg G U b) (hΦ : Φ 1 = 1) :
    Reserve H G X U (fun _ _ => 1) Φ b n M 0 := by
  intro x _
  have he : worst H G X U (fun _ _ => 1) b n x ≤ 1 := by
    apply worst_le zero_le_one
    intro y _ _
    have h := pairs_card hd
    rw [hn,mul_comm] at h
    simpa only [edge,mul_one,Finset.sum_const,nsmul_eq_mul,div_le_one (mul_pos hb hp)]
      using (show ((pairs G U).card:ℝ) / (b*n) ≤ 1 from (div_le_one (by positivity)).mpr h)
  have hu : line U (fun _ _ => 1) Φ n x = 1 := by simp [line,hΦ,hn,div_self hp.ne']
  rw [hu,time,pow_zero,Nat.cast_zero]
  linarith only [he]

theorem good_initial (hb : B.Valid) (r : ℝ) (e : V ≃ W) : Good B r (Stage.initial e) 0 := by
  refine ⟨core_initial hb _ _,fun _ _ _ _ => .inr ⟨0,Nat.zero_le _,(pow_zero _).symm⟩,?_,?_⟩
  · exact initial_reserve (by simpa using hb.nw : ((Finset.univ : Finset W).card:ℝ) = B.n)
      hb.bounds.np hb.bounds.bp hb.dg (discount_one ..)
  exact initial_reserve (by simpa using hb.nv : ((Finset.univ : Finset V).card:ℝ) = B.n)
    hb.bounds.np hb.bounds.dp hb.dh (discount_one ..)

end Papers.Paper02
