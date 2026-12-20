module

public import Papers.Shared.Probability.LawCharge

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}
  {m : ℕ} {d : Ω → Fin m → V} {S Z : Finset V} {P : ℝ}

/-- Equality of the choices strictly before position i. -/
def Earlier (i : Fin m) (x y : Fin m → V) := ∀ j : Fin m, j < i → x j = y j

def remain (i : Fin m) : ℕ := m-i.val

theorem remain_pos (i : Fin m) : 0 < remain i := Nat.sub_pos_of_lt i.isLt

/-- The step bound is required only at positive-probability histories. -/
def StepBound (p : Law Ω) (d : Ω → Fin m → V) (b : ℕ → ℝ) :=
  ∀ (i : Fin m), 3 ≤ remain i → ∀ (y : Fin m → V),
    0 < p.prob (fun ω => Earlier i (d ω) y) →
    ∀ x, p.cond (fun ω => d ω i = x) (fun ω => Earlier i (d ω) y) ≤ b (remain i)

theorem step_iff {b : ℕ → ℝ} :
    StepBound p d b ↔ ∀ i : Fin m, 3 ≤ remain i → ∀ (y : Fin m → V) x,
      p.prob (fun ω => d ω i = x ∧ Earlier i (d ω) y) ≤
        b (remain i) * p.prob (fun ω => Earlier i (d ω) y) := by
  simp only [Law.joint_iff,StepBound]
  exact ⟨fun h i hi y x hy => h i hi y hy x,fun h i hi y hy x => h i hi y x hy⟩

def observed (i : Fin m) (y : Fin m → V) (j : Fin m) : Option V :=
  if j < i then some (y j) else none

theorem observed_eq {x y : Fin m → V} {i : Fin m} :
    observed i x = observed i y ↔ Earlier i x y := by
  constructor
  · intro h j hj
    simpa [observed,hj] using congrFun h j
  intro h
  funext j
  by_cases hj : j < i
  · simp [observed,hj,h j hj]
  simp [observed,hj]

theorem earlier_charge [Fintype V] {b : ℝ} {i : Fin m}
    (hf : ∀ ω, 0 ≤ f ω) (hc : ∀ ω ω', Earlier i (d ω) (d ω') → f ω = f ω')
    (he : ∀ y, p.prob (fun ω => E ω ∧ Earlier i (d ω) y) ≤
      b * p.prob (fun ω => Earlier i (d ω) y)) :
    p.avg (fun ω => f ω * flag (E ω)) ≤ b*p.avg f := by
  apply p.charge (fun ω => observed i (d ω)) hf (fun ω τ eq => hc ω τ (observed_eq.mp eq))
  intro a
  by_cases hh : ∃ y : Fin m → V, observed i y = a
  · obtain ⟨y,rfl⟩ := hh
    simpa only [observed_eq] using he y
  push Not at hh
  simp [Law.prob,Law.avg,hh,flag]

/-- Number of hits in Z among the first n choices. -/
def hits (Z : Finset V) (n : ℕ) (y : Fin m → V) :=
  ((Finset.univ.filter (fun i : Fin m => i.val < n)).filter (fun i => y i ∈ Z)).card

theorem hits_zero (Z : Finset V) (y : Fin m → V) : hits Z 0 y = 0 := by simp [hits]

theorem hits_earlier (Z : Finset V) {x y : Fin m → V} {i : Fin m} (h : Earlier i x y) :
    hits Z i.val x = hits Z i.val y := by
  unfold hits
  congr 1
  apply Finset.filter_congr
  exact fun j hj => by rw [h j (Finset.mem_filter.mp hj).2]

theorem hits_next (Z : Finset V) (y : Fin m → V) (i : Fin m) :
    hits Z (i.val+1) y = hits Z i.val y + if y i ∈ Z then 1 else 0 := by
  have he : (Finset.univ.filter (fun j : Fin m => j.val < i.val+1)) =
      insert i (Finset.univ.filter (fun j : Fin m => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [hits,hits,he,Finset.filter_insert]
  by_cases h : y i ∈ Z <;> simp [h]

theorem hit_card (Z : Finset V) (y : Fin m → V) :
    (Finset.univ.image y ∩ Z).card ≤ hits Z m y := by
  have he : Finset.univ.image y ∩ Z ⊆ (Finset.univ.filter (fun i => y i ∈ Z)).image y := by
    intro x hx
    obtain ⟨hy,hz⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hz⟩,rfl⟩
  rw [hits,show Finset.univ.filter (fun j : Fin m => j.val < m) = Finset.univ from
    Finset.filter_true_of_mem (fun i _ => i.isLt)]
  exact (Finset.card_le_card he).trans Finset.card_image_le

end Papers.Shared.Draws
