module

public import Papers.Paper02.Rotation
public import Papers.Paper02.ClosingBounds
public import Papers.Paper02.OutcomeLemma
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

structure Stage (V W : Type) where
  X : Finset V
  U : Finset W
  e : V ≃ W
  w : V → W → ℝ

open Papers.Shared
variable {B : Arena V W} {s s' : Stage V W} {Φ : ℝ → ℝ} {Q : V → W → ℝ} {e : V ≃ W}

def Stage.initial [Fintype V] [Fintype W] (e : V ≃ W) : Stage V W :=
  ⟨Finset.univ,Finset.univ,e,fun _ _ => 1⟩

def Stage.weights (s : Stage V W) (Φ : ℝ → ℝ) (x : V) (u : W) := Φ (s.w x u)

def Next (s s' : Stage V W) :=
  s'.X ⊆ s.X ∧ s'.U ⊆ s.U ∧ Extends s.X s.e s'.e

structure Core (B : Arena V W) (s : Stage V W) (j : ℕ) (Φ : ℝ → ℝ) : Prop where
  placed : Placed B.H B.G s.X s.U s.e
  shape : B.shape s.X s.U j
  ready : Ready B.H B.G s.X s.U s.e (s.weights Φ)
  bound : fourth s.w s.X s.U B.n ≤ j*gamma B.M

structure Prepared (B : Arena V W) (s : Stage V W) (j : ℕ) (Φ : ℝ → ℝ) : Prop where
  core : Core B s j Φ
  range : InBox s.X s.U s.w B.M
  between : ∀ x ∈ s.X, ∀ u ∈ s.U, s.weights Φ x u ∈ Set.Icc 0 (s.w x u)
  rows : Heavy s.X s.U (s.weights Φ) s.X.card (1/8)
  cols : Heavy s.U s.X (flip (s.weights Φ)) s.X.card (1/8)

variable [Fintype V] [Fintype W]

theorem Arena.Valid.cards (hb : B.Valid) : Fintype.card V = Fintype.card W :=
  Nat.cast_injective (R := ℝ) (hb.nv.trans hb.nw.symm)

theorem core_initial (hb : B.Valid) (e : V ≃ W) (Φ : ℝ → ℝ) :
    Core B (Stage.initial e) 0 Φ := by
  constructor
  · exact ⟨fun _ => by simp [Stage.initial],fun _ h => (h (Finset.mem_univ _)).elim⟩
  · have hn := hb.bounds.np.ne'
    refine ⟨by simpa [Stage.initial] using hb.cards,?_,?_,?_⟩
    · simp [Stage.initial,Sized,hb.nv,time,div_self hn]
    · simpa [Stage.initial,time] using hb.dh
    simpa [Stage.initial,time] using hb.dg
  · intro x _ u _ _ y hy
    exact (hy (Finset.mem_univ _)).elim
  simp [Stage.initial,fourth,center,raw4]

omit [Fintype V] [Fintype W] in
theorem Prepared.weights (h : Prepared B s j Φ) : InBox s.X s.U (s.weights Φ) B.M :=
  fun x hx u hu => ⟨(h.between x hx u hu).1,
    (h.between x hx u hu).2.trans (h.range x hx u hu).2⟩

theorem Prepared.spread (h : Prepared B s j Φ) (hb : B.Valid) (hj : j ≤ last B.M) :
    Spread s.X s.U (s.weights Φ) s.X.card B.M ∧
    Spread s.U s.X (flip (s.weights Φ)) s.X.card B.M :=
  spread_both (hb.window hj h.core.shape) rfl (congrArg Nat.cast h.core.shape.1.symm)
    h.core.bound (fun x hx u hu => (h.between x hx u hu).2)

theorem Prepared.balance (h : Prepared B s j Φ) (hb : B.Valid) (hj : j ≤ last B.M)
    {η : ℝ} (he : 1/(8*B.M) ≤ η) (he' : η < 1/4)
    (hr : Heavy s.X s.U (s.weights Φ) s.X.card η)
    (hc : Heavy s.U s.X (flip (s.weights Φ)) s.X.card η) :
    ∃ Q, Doubly s.X s.U Q ∧ ∀ x ∈ s.X, ∀ u ∈ s.U,
      Q x u ≤ s.weights Φ x u / ((1-4*η)*s.X.card) :=
  Papers.Paper02.balance rfl (congrArg Nat.cast h.core.shape.1.symm)
    (hb.bounds.m_one (hb.window hj h.core.shape)) hb.bounds.large.one he he' h.weights
    (h.spread hb hj).1 (h.spread hb hj).2 hr hc

/-- Common deterministic endgame for the discounted and survival processes. -/
theorem Prepared.finish (h : Prepared B s (last B.M) Φ) (hb : B.Valid) :
    ∃ z, Extends s.X s.e z ∧ IsPacking B.H B.G z := by
  have hw := hb.window le_rfl h.core.shape
  have hr := hb.bounds
  have hm := hr.large.pos
  have hm' := hw.mp
  have hn := hr.np
  have ha := hr.dp
  have hc := hr.bp
  have ⟨h₁,h₂⟩ := h.spread hb le_rfl
  exact finish_rotation h.core.placed h.core.ready h.weights h₁ h₂ h.rows h.cols
    (hb.dh.mono (Finset.subset_univ _) le_rfl)
    (h.core.shape.2.2.1.tight hw ha.le) (h.core.shape.2.2.2.tight hw hc.le)
    (by positivity) (by positivity) (by linarith only [hr.large.size]) hw.mp hr.dp.le rfl
    (hr.final_loss hw) (hr.many_rows hw)

theorem run_rounds (hb : B.Valid) (Inv : Stage V W → ℕ → Prop)
    (start : ∀ e : V ≃ W, Inv (Stage.initial e) 0)
    (step : ∀ j < last B.M, ∀ s, Inv s j → ∃ t, Next s t ∧ Inv t (j+1))
    (stop : ∀ s, Inv s (last B.M) → ∃ z, Extends s.X s.e z ∧ IsPacking B.H B.G z) :
    Packs B.H B.G := by
  have each (j : ℕ) (hj : j ≤ last B.M) : ∃ s, Inv s j := by
    induction j with
    | zero => exact ⟨_,start (Fintype.equivOfCardEq hb.cards)⟩
    | succ j ih =>
      obtain ⟨s,hs⟩ := ih (by omega)
      obtain ⟨t,_,ht⟩ := step j hj s hs
      exact ⟨t,ht⟩
  obtain ⟨s,hs⟩ := each _ le_rfl
  obtain ⟨z,_,hz⟩ := stop s hs
  exact ⟨z,hz⟩

end Papers.Paper02
