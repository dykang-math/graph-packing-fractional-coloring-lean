module

public import Papers.Paper02.Fractional
public import Papers.Paper02.Rescale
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

variable [Fintype V] [Fintype W] {r : ℝ} {F : Board V W I}

theorem LocallyFractional.neighborhood (h : LocallyFractional H r) (hr : 0 < r) (z : V) :
    ∃ p : Law (Finset V), IndependentLaw H p ∧
      ∀ x, H.Adj x z → marginal p x = 1/r := by
  obtain ⟨p,hi,he⟩ := (h z).exact hr
  refine ⟨p.push (fun S => S.image Subtype.val),?_,?_⟩
  · intro S hs
    obtain ⟨T,hT,rfl⟩ := Law.push_support hs
    intro x hx y hy hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact hi T hT ha hb (fun e => hn (congrArg Subtype.val e))
  intro x hx
  let a : H.neighborSet z := ⟨x,hx.symm⟩
  have key (S : Finset (H.neighborSet z)) : x ∈ S.image Subtype.val ↔ a ∈ S :=
    ⟨fun hx => by
      obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hx
      exact (Subtype.ext he : b = a) ▸ hb,fun ha => Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  simpa only [marginal,Law.push_prob,key] using he a

/-- A mask keeps rows or columns according to the colored side. -/
structure Masks (F : Board V W I) (r : ℝ) where
  law : I → Law (Finset (V × W))
  include_prob : ∀ i x u, F.H.Adj x (F.row i) → F.G.Adj u (F.col i) →
    (law i).prob (fun S => (x,u) ∈ S) = 1/r
  exclusive : ∀ i S, 0 < (law i).mass S → ∀ x y u v, F.H.Adj x y → F.G.Adj u v →
    (x,u) ∈ S → (y,v) ∉ S

theorem masks_exist (hr : 0 < r)
    (hc : LocallyFractional F.H r ∨ LocallyFractional F.G r) : Nonempty (Masks F r) := by
  rcases hc with hc|hc
  · choose p hi he using hc.neighborhood hr
    refine ⟨fun i => (p (F.row i)).push (fun S => S ×ˢ Finset.univ),?_,?_⟩
    · intro i x u hx _
      simpa [Law.push_prob,marginal] using he (F.row i) x hx
    intro i S hs x y u v hxy _ h₁ h₂
    obtain ⟨T,hT,rfl⟩ := Law.push_support hs
    exact hi _ _ hT (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 hxy.ne hxy
  choose p hi he using hc.neighborhood hr
  refine ⟨fun i => (p (F.col i)).push (fun S => Finset.univ ×ˢ S),?_,?_⟩
  · intro i x u _ hu
    simpa [Law.push_prob,marginal] using he (F.col i) u hu
  intro i S hs x y u v _ huv h₁ h₂
  obtain ⟨T,hT,rfl⟩ := Law.push_support hs
  exact hi _ _ hT (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2 huv.ne huv

/-- Inactive, proposal, or a sampled mask. -/
abbrev Signal (V W : Type) := Option (Option (Finset (V × W)))

def signalLaw (p : Law (Finset (V × W))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2)) :
    Law (Signal V W) :=
  (Law.point none).blend ((Law.point (some none)).blend
    (p.push (fun S => some (some S))) (show (1:ℝ)/2 ∈ Set.Icc 0 1 by norm_num))
    (show 2*a ∈ Set.Icc (0:ℝ) 1 from
      ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)

theorem signal_avg (p : Law (Finset (V × W))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (f : Signal V W → ℝ) :
    (signalLaw p ha).avg f =
      (1-2*a)*f none+a*f (some none)+a*p.avg (fun S => f (some (some S))) := by
  rw [signalLaw,Law.blend_avg,Law.blend_avg,Law.point_avg,Law.point_avg,Law.push_avg]
  ring

variable [Fintype I]

def Masks.draw (m : Masks F r) (hf : F.Valid) : Draw (fun _ : I => Signal V W) where
  law i := signalLaw (m.law i) (hf.amount i)
  off _ := none
  yes _ a := a = some none

theorem Masks.trials (m : Masks F r) (hf : F.Valid) : TrialsFor F (m.draw hf) := by
  refine ⟨fun _ => by simp [draw],fun i => ?_,fun i => ?_⟩
  · simp [draw,Law.prob,signal_avg,flag,Law.avg_const]
  simp [active,draw,Law.prob,signal_avg,flag,Law.avg_const,two_mul]

end Papers.Paper02
