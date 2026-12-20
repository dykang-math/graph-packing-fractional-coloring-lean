module

public import Papers.Paper02.Sharp.RandomBins
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


/-- Quantitative constraints sufficient for the two colored graphs.
Here t is the palette size, q = t*s, h the capacity per cell, k the bin size. -/
structure Design (n d b : ℕ) (r : ℝ) (t s h N k ℓ : ℕ) (p : ℝ) : Prop where
  colors : 2 ≤ t
  palette : (t:ℝ) ≤ r
  cells : n ≤ (t*s)*(t*s)*h
  smallClass : t*s*(s*h) < n
  space : N*k ≤ n
  source : ℓ*(k-1) < d
  target : 2*(t*s*h) < b
  positive : 0 ≤ p
  step : (t:ℝ)*s*(t*s*h) ≤ root4 t * (p*((n:ℝ)-N*k))
  budget : ((t:ℝ)*s)^(2*n)*(2*(t:ℝ))^(2*(t*s)*N*ℓ)*p^(N*k*ℓ) < 1

theorem Design.realize {h : ℕ} {p : ℝ} (plan : Design n d b r t s h N k ℓ p)
    (hn : 0 < n) (hd : 2*d ≤ n) (hb : 2*b ≤ n) : Counterexample n d b r := by
  let _ : NeZero t := ⟨(show 0 < t from (by decide : 0 < 2).trans_le plan.colors).ne'⟩
  obtain ⟨f,hf⟩ := bounded_exists (V := Fin n) (h := h) (Cell t s)
    (by simpa [Cell,Axis] using plan.cells)
  let R := fun x => (f x).1
  let C := fun x => (f x).2
  have cp : Capacity R C h := hf
  obtain ⟨A,ha⟩ := bounded_exists (V := Fin n) (h := t*s*(s*h)) (Fin t)
    (by rw [Fintype.card_fin,Fintype.card_fin];exact plan.cells.trans_eq (by ring))
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α := Slots N k) (β := Fin n)
    (by simpa [Slots] using plan.space)
  obtain ⟨σ,hσ⟩ := reject_packing (ℓ := ℓ) cp plan.colors ha a plan.positive
    (by simpa only [Fintype.card_fin] using plan.step)
    (by simpa only [Fintype.card_fin] using plan.budget)
  exact raise_both (A := A) (D := fun x => tone (R x) (C x)) hn hd hb plan.palette
    (fun x => (bin_degree a A σ x).trans_lt plan.source)
    (fun x => (cp.degree x).trans_lt plan.target)
    (fun _ _ e => e.1) (fun _ _ e => e.2)
    (fun c => (ha c).trans_lt plan.smallClass)
    (fun c => (cp.tinted c).trans_lt plan.smallClass) hσ

end Papers.Paper02.Sharp
