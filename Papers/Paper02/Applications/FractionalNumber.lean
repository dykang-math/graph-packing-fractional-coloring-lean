module

public import Papers.Paper02.Applications.Copies

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}


open Papers.Shared.Draws Papers.Shared.PermutationStats

variable [Fintype V] {H : SimpleGraph V}

/-- The value of the independent-set covering linear program. -/
def fractionalChromaticNumber (H : SimpleGraph V) : ℝ := sInf {z | FractionalLE H z}

/-- Compactness gives attainment at the real optimum, including an empty vertex set. -/
theorem fractionalChromaticNumber_least (H : SimpleGraph V) :
    IsLeast {z | FractionalLE H z} (fractionalChromaticNumber H) := by
  let a : Finset V → ℝ := fun S => if H.IsIndepSet (S : Set V) then 1 else 0
  let B := ∑ S, a S
  let u : Finset V → ℝ := fun S => if H.IsIndepSet (S : Set V) then B else 0
  let f := fun w : Finset V → ℝ => ∑ S, w S
  let g := fun (x : V) (w : Finset V → ℝ) => ∑ S, flag (x ∈ S)*w S
  let T : Set (Finset V → ℝ) :=
    {w | ∀ S, w S ∈ Set.Icc 0 (u S)} ∩ ⋂ x, {w | 1 ≤ g x w}
  have ht : IsCompact T := by
    refine (isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right
      (isClosed_iInter fun x => isClosed_le continuous_const ?_)
    exact continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_apply S)
  have ha (S) : 0 ≤ a S := by unfold a; split <;> norm_num
  have h₀ : a ∈ T := by
    refine ⟨fun S => ⟨ha S,?_⟩, Set.mem_iInter.mpr fun x => ?_⟩
    · by_cases hi : H.IsIndepSet (S : Set V)
      · rw [show u S = B by simp [u,hi]]
        exact Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ _)
      simp [a,u,hi]
    change 1 ≤ ∑ S, flag (x ∈ S)*a S
    apply le_trans _ (Finset.single_le_sum (f := fun S => flag (x ∈ S)*a S)
      (fun i _ => mul_nonneg (flag_nonneg _) (ha i)) (Finset.mem_univ {x}))
    simp [flag,a]
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => continuous_apply i)
  obtain ⟨w,hw,hmin⟩ := ht.exists_isMinOn ⟨a,h₀⟩ hf.continuousOn
  have hbest : IsLeast {z | FractionalLE H z} (f w) := by
    constructor
    · refine ⟨w,fun S => (hw.1 S).1,?_,le_rfl,fun x => Set.mem_iInter.mp hw.2 x⟩
      intro S hS
      by_contra hi
      exact (hS.trans_le (hw.1 S).2).ne (by simp [u,hi])
    rintro z ⟨v,hv,hs,hb,hg⟩
    rcases le_total B z with hz|hz
    · exact (hmin h₀).trans hz
    apply le_trans _ hb
    apply hmin
    refine ⟨fun S => ⟨hv S,?_⟩,Set.mem_iInter.mpr hg⟩
    by_cases hi : H.IsIndepSet (S : Set V)
    · rw [show u S = B by simp [u,hi]]
      exact (Finset.single_le_sum (fun i _ => hv i) (Finset.mem_univ S)).trans (hb.trans hz)
    exact (le_of_not_gt (mt (hs S) hi)).trans_eq (by simp [u,hi])
  rw [fractionalChromaticNumber,hbest.csInf_eq]
  exact hbest

theorem fractionalChromaticNumber_le_iff :
    fractionalChromaticNumber H ≤ r ↔ FractionalLE H r := by
  have h := fractionalChromaticNumber_least H
  refine ⟨fun hu => ?_,fun hu => h.2 hu⟩
  obtain ⟨w,hw,hi,ht,hx⟩ := h.1
  exact ⟨w,hw,hi,ht.trans hu,hx⟩

theorem fractionalChromaticNumber_nonneg (H : SimpleGraph V) :
    0 ≤ fractionalChromaticNumber H := by
  obtain ⟨_,hw,_,ht,_⟩ := (fractionalChromaticNumber_least H).1
  exact (Finset.sum_nonneg fun S _ => hw S).trans ht

theorem fractionalChromaticNumber_empty [IsEmpty V] (H : SimpleGraph V) :
    fractionalChromaticNumber H = 0 := by
  refine le_antisymm (fractionalChromaticNumber_le_iff.mpr ?_)
    (fractionalChromaticNumber_nonneg H)
  exact ⟨fun _ => 0,fun _ => le_rfl,by simp,by simp,fun x => isEmptyElim x⟩

theorem fractionalChromaticNumber_iff_exact (hr : 0 < r) :
    fractionalChromaticNumber H ≤ r ↔
      ∃ p, IndependentLaw H p ∧ ∀ x, marginal p x = 1/r := by
  rw [fractionalChromaticNumber_le_iff]
  refine ⟨fun h => h.exact hr,?_⟩
  rintro ⟨p,hp,h⟩
  exact (fractional_iff_law hr).mpr ⟨p,hp,fun x => (h x).ge⟩

theorem FractionalLE.independence_bound (h : FractionalLE H r) (hr : 0 < r) :
    (Fintype.card V:ℝ) ≤ H.indepNum * r := by
  obtain ⟨p,hp,hx⟩ := h.exact hr
  have ht : p.avg (fun S => ∑ x : V, flag (x ∈ S)) ≤ H.indepNum := by
    apply le_trans _ (p.avg_const (H.indepNum:ℝ)).le
    apply p.avg_mono
    intro S hS
    rw [← Finset.sum_subset (f := fun x => flag (x ∈ S)) (Finset.subset_univ S)
      (fun _ _ hx => by simp [flag,hx])]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun x hx => by simp [flag,hx])]
    simpa using (hp _ hS).card_le_indepNum
  rw [Law.avg_sum p Finset.univ (fun x S => flag (x ∈ S))] at ht
  change (∑ x : V, marginal p x) ≤ _ at ht
  simp only [hx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one] at ht
  exact (div_le_iff₀ hr).mp ht

/-- Every subgraph, also a non-induced one, obeys the Hall ratio bound. -/
theorem hall_ratio_bound [Fintype W] (G : SimpleGraph W) (f : W → V)
    (hf : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) :
    (Fintype.card W:ℝ) ≤ G.indepNum * fractionalChromaticNumber H := by
  rcases isEmpty_or_nonempty W with h|h
  · rw [Fintype.card_eq_zero,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (fractionalChromaticNumber_nonneg H)
  obtain ⟨v⟩ := h
  have h₀ := (fractionalChromaticNumber_least H).1
  have hp : 0 < fractionalChromaticNumber H := by
    obtain ⟨w,hw,_,ht,hx⟩ := h₀
    refine zero_lt_one.trans_le ((hx (f v)).trans ((Finset.sum_le_sum ?_).trans ht))
    intro S _
    apply mul_le_of_le_one_left (hw S)
    unfold flag
    split <;> norm_num
  exact (FractionalLE.pullback h₀ hp f hf).independence_bound hp

theorem fractional_le_chromatic (H : SimpleGraph V) :
    fractionalChromaticNumber H ≤ (H.chromaticNumber.toNat:ℝ) := by
  have hc := SimpleGraph.colorable_chromaticNumber
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp H.chromaticNumber_le_card)
  rcases Nat.eq_zero_or_pos H.chromaticNumber.toNat with hz|hz
  · rw [hz] at hc ⊢
    let _ := SimpleGraph.colorable_zero_iff.mp hc
    rw [fractionalChromaticNumber_empty,Nat.cast_zero]
  exact fractionalChromaticNumber_le_iff.mpr (fractional_of_colorable hc hz le_rfl)

/-- The floor in the construction is exactly the ordinary chromatic restriction. -/
theorem colorable_floor_iff (hr : 0 ≤ r) :
    H.Colorable ⌊r⌋₊ ↔ (H.chromaticNumber.toNat:ℝ) ≤ r := by
  have hc := H.chromaticNumber_le_card.trans_lt (WithTop.coe_lt_top _)
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, ← Nat.le_floor_iff hr]
  conv_lhs => rw [← ENat.natCast_toNat hc.ne]
  exact Nat.cast_le

end Papers.Paper02
