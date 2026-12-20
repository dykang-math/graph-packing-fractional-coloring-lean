module

public import Papers.Paper02.Applications.FractionalNumber
public import Papers.Paper02.Results
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}


/-- Theorem 1.2 using actual numerical chromatic numbers rather than LP feasibility
and a natural color palette. Both constants are fixed before n and r. -/
theorem graph_packing_and_fractional_chromatic_number :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ r : ℝ, 2 ≤ r →
      (∀ (V W : Type) [Fintype V] [Fintype W],
        Fintype.card V = n → Fintype.card W = n →
        ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
        fractionalChromaticNumber H ≤ r →
        (H.maxDegree:ℝ)*G.maxDegree ≤ c*n*L r (min H.maxDegree G.maxDegree : ℕ) →
        ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬G.Adj (e x) (e y)) ∧
      (∀ d b : ℕ, 1 ≤ d → d < n → 1 ≤ b → b < n →
        C*n*L r (min d b : ℕ) ≤ (d:ℝ)*b →
        ∃ H G : SimpleGraph (Fin n), H.maxDegree = d ∧ G.maxDegree = b ∧
          (H.chromaticNumber.toNat:ℝ) ≤ r ∧ (G.chromaticNumber.toNat:ℝ) ≤ r ∧
          ¬ ∃ e : Fin n ≃ Fin n, ∀ x y, H.Adj x y → ¬G.Adj (e x) (e y)) := by
  obtain ⟨c,C,hc,hC,pack,obstruct⟩ := theorem12
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn r hr
  constructor
  · intro V W _ _ hV hW H G _ _ hh hb
    exact pack n hn r hr V W hV hW H G (fractionalChromaticNumber_le_iff.mp hh) hb
  intro d b hd hd' hb hb' hu
  obtain ⟨H,G,hH,hG,h₁,h₂,hp⟩ := obstruct n hn r hr d b hd hd' hb hb' hu
  have h : 0 ≤ r := by linarith only [hr]
  exact ⟨H,G,hH,hG,(colorable_floor_iff h).mp h₁,(colorable_floor_iff h).mp h₂,hp⟩

theorem local_fractional_packing [Fintype V] [Fintype W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (he : Fintype.card V = Fintype.card W) (hn : 0 < Fintype.card V) (hr : 2 ≤ r)
    (h : ∀ z, fractionalChromaticNumber (H.induce (H.neighborSet z)) ≤ r)
    (hp : (H.maxDegree:ℝ)*G.maxDegree ≤
      (1/100000)*Fintype.card V*L r (min H.maxDegree G.maxDegree : ℕ)) : Packs H G := by
  refine local_at_constant _ hn r hr V W rfl he.symm H G (fun z => ?_) hp
  convert fractionalChromaticNumber_le_iff.mp (h z) using 1

theorem sharp_colored_examples (hn : 0 < n) (hr : 2 ≤ r)
    (hd : 1 ≤ d) (hd' : d < n) (hb : 1 ≤ b) (hb' : b < n)
    (hp : 10^10*n*L r ((n:ℝ)/(max d b : ℕ)) ≤ (d:ℝ)*b) :
    ∃ H G : SimpleGraph (Fin n), H.maxDegree = d ∧ G.maxDegree = b ∧
      (H.chromaticNumber.toNat:ℝ) ≤ r ∧ (G.chromaticNumber.toNat:ℝ) ≤ r ∧ ¬Packs H G := by
  obtain ⟨H,G,hH,hG,h₁,h₂,h⟩ := Sharp.sharp_at_constant n hn r hr d b hd hd' hb hb' hp
  have h₀ : 0 ≤ r := by linarith only [hr]
  exact ⟨H,G,hH,hG,(colorable_floor_iff h₀).mp h₁,(colorable_floor_iff h₀).mp h₂,h⟩

end Papers.Paper02
