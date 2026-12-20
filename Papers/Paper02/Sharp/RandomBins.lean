module

public import Papers.Paper02.Sharp.Charge
public import Papers.Paper02.Sharp.Bins
public import Papers.Paper02.Shared.WithoutReplacement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


open Papers.Shared.Draws Trials

variable {h : ℕ} [Fintype V] {a : Slots N k ↪ V} {A : V → Fin t} {p : ℝ}

def shuffles (V : Type) [Fintype V] (ℓ : ℕ) : Law (Orders V ℓ) :=
  joint (fun _ => equip (Equiv.Perm V))

def accepted (A : V → Fin t) (e : Certificate V t s ℓ N) (l : Fin ℓ) (j : Fin N) :=
  Finset.univ.filter fun x => eligible A (fun x => (e.1 x).1) (fun x => (e.1 x).2) (e.2 (l,j)) x

/-- Reinstate the cell capacities only for assignments that actually occur. -/
theorem certificate_probability (ht : 2 ≤ t) (ha : Bounded A (t*s*(s*h)))
    (a : Slots N k ↪ V) (hp : 0 ≤ p)
    (hb : (t:ℝ)*s*(t*s*h) ≤ root4 t * (p*((Fintype.card V:ℝ)-N*k)))
    (e : Certificate V t s ℓ N) :
    (shuffles V ℓ).prob (satisfies h a A e) ≤ p ^ (N*k*ℓ) := by
  by_cases hcap : Bounded e.1 h
  · have hc : Capacity (fun x => (e.1 x).1) (fun x => (e.1 x).2) h := hcap
    have ht₀ : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hr : 0 < root4 t := by unfold root4; positivity
    let E := fun l (π : Equiv.Perm V) => ∀ i : Slots N k, π (a i) ∈ accepted A e l i.1
    have he (l : Fin ℓ) : (equip (Equiv.Perm V)).prob (E l) ≤ p^(N*k) := by
      have hz (i : Slots N k) : ((accepted A e l i.1).card:ℝ) ≤
          p*((Fintype.card V:ℝ) - Fintype.card (Slots N k)) := by
        rw [show Fintype.card (Slots N k) = N*k by simp [Slots],Nat.cast_mul]
        apply le_of_mul_le_mul_left _ hr
        exact (eligible_bound ht hc ha (e.2 (l,i.1))
          (X := accepted A e l i.1) fun _ hx => (Finset.mem_filter.mp hx).2).trans hb
      simpa only [Slots,Fintype.card_prod,Fintype.card_fin] using
        permission_probability a (fun i => accepted A e l i.1) hp hz
    apply le_trans (b := (shuffles V ℓ).prob fun σ => ∀ l, E l (σ l))
    · apply Law.prob_mono
      intro σ _ hσ l i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hσ.2 l i⟩
    rw [shuffles,independent_all _ E,pow_mul]
    apply (Finset.prod_le_prod₀ (fun l _ => Law.prob_nonneg (equip _) (E l)) (fun l _ => he l)).trans_eq
    simp
  rw [Law.prob_of_none _ (fun _ _ hh => hcap hh.1)]
  exact pow_nonneg hp _

theorem reject_packing [NeZero t] {R C : V → Axis t s} (cp : Capacity R C h)
    (ht : 2 ≤ t) (ha : Bounded A (t*s*(s*h))) (a : Slots N k ↪ V) (hp : 0 ≤ p)
    (hb : (t:ℝ)*s*(t*s*h) ≤ root4 t * (p*((Fintype.card V:ℝ)-N*k)))
    (hu : ((t:ℝ)*s)^(2*Fintype.card V)*(2*(t:ℝ))^(2*(t*s)*N*ℓ)*p^(N*k*ℓ) < 1) :
    ∃ σ : Orders V ℓ, ¬Packs (bins a A σ) (rook R C) := by
  have hs : (Fintype.card (Certificate V t s ℓ N):ℝ)*p^(N*k*ℓ) < 1 := by
    rw [certificate_size]
    push_cast
    exact hu
  obtain ⟨σ,hσ⟩ := avoid_cover (shuffles V ℓ) (satisfies h a A)
    (certificate_probability ht ha a hp hb) hs
  refine ⟨σ,fun h => ?_⟩
  obtain ⟨e,he⟩ := packing_certificate cp h
  exact hσ e he

end Papers.Paper02.Sharp
