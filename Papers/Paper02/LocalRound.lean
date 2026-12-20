module

public import Papers.Paper02.ReserveStep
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


variable [Fintype V] [Fintype W] {r : ℝ}

theorem Good.matrix (h : Good B r s j) (hb : B.Valid) (hj : j ≤ last B.M) (hr : 2 ≤ r) :
    ∃ Q, Doubly s.X s.U Q ∧ ∀ x ∈ s.X, ∀ u ∈ s.U,
      Q x u ≤ s.weights (discount r (level r B.M)) x u / ((1/2)*s.X.card) := by
  have he : 1/(8*B.M) ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hb.bounds.large.one])
  have hp := h.prepare hb hr hj
  simpa only [show (1:ℝ)-4*(1/8) = 1/2 by norm_num] using
    hp.balance hb hj he (by norm_num) hp.rows hp.cols

/-- The quantitative, two-sided version of the local-color round. -/
theorem Good.step (h : Good B r s j) (hb : B.Valid) (hj : j < last B.M) (hr : 2 ≤ r)
    (hc : LocallyFractional B.H r ∨ LocallyFractional B.G r)
    (hρ : 128*(B.d*B.b) ≤ (level r B.M:ℝ)*B.n) :
    ∃ t, Next s t ∧ Good B r t (j+1) := by
  let k := level r B.M
  have hd := hb.bounds.dp
  have hbg := hb.bounds.bp
  have hk : 0 < k := Nat.cast_pos.mp
    (pos_of_mul_pos_left ((show 0 < 128*(B.d*B.b) by positivity).trans_le hρ) hb.bounds.np.le)
  obtain ⟨Q,hq,hcap⟩ := h.matrix hb hj.le hr
  let F := B.board s.X s.U Q
  have hw := hb.window hj.le h.core.shape
  have hh := h.prepare hb hr hj.le
  have ⟨h₂,hp⟩ := hh.support hw le_rfl hcap
  have hf : F.Valid := hb.board hj.le h.core.shape hq h₂
  have ht : Thin F s.w := by
    intro i
    have a := hcap _ (entry_spec i).1.1 _ (entry_spec i).1.2
    have b := (hh.between _ (entry_spec i).1.1 _ (entry_spec i).1.2).2
    have hmp := hw.mp
    apply (a.trans (div_le_div_of_nonneg_right b (by positivity))).trans_eq
    change s.w i.val.1 i.val.2 / (1/2*s.X.card) = 2/(s.X.card:ℝ)*s.w i.val.1 i.val.2
    field_simp
  obtain ⟨masks⟩ := masks_exist (F := F) (by linarith only [hr] : 0 < r) hc
  have hu := masks.update hf hr (level_limit hr hw.large.one) h.grid
  have ha := masks.controlled hf hr h.grid
  obtain ⟨ω,ho⟩ := matrix_outcome hb hj h.core.shape hq h₂ (masks.trials hf) hu le_rfl
  obtain ⟨z,hn,hs⟩ := h.core.commit hf hp ho
    (fun x hx u hv => Board.reweight_allowed (h.grid x hx u hv) hr hk masks hf ω)
  have hρ' : 128*(F.rev.d*F.rev.b) ≤ (k:ℝ)*F.rev.n := by
    change 128*(B.b*B.d) ≤ _
    rw [mul_comm B.b B.d]
    exact hρ
  refine ⟨_,hn,hs,?_,ho.rows.reserve hf ha hh.range ht hk hρ h.rows,
    ho.cols.reserve hf.rev ha.rev hh.range.transpose ht.rev hk hρ' h.cols⟩
  intro x hx u hv
  exact F.play_grid x u (h.grid _ (mem_kept.mp hx).1 _ (mem_kept.mp hv).1) _ _

theorem local_process (hb : B.Valid) (hr : 2 ≤ r)
    (hc : LocallyFractional B.H r ∨ LocallyFractional B.G r)
    (hρ : 128*(B.d*B.b) ≤ (level r B.M:ℝ)*B.n) : Packs B.H B.G :=
  run_rounds hb (Good B r) (good_initial hb r)
    (fun _ hj _ h => h.step hb hj hr hc hρ) (fun _ h => h.finish hb hr)

end Papers.Paper02
