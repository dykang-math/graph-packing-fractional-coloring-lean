module

public import Papers.Shared.Probability.LopsidedApplications

@[expose] public section

noncomputable section

namespace Papers.Shared.Hits

open scoped Classical

open MeasureTheory ProbabilityTheory

variable {Ω I B : Type*} {m : I → MeasurableSpace Ω} {R : B → Finset I} {E : B → Set Ω}

/-- The event is measurable with respect to only the indicated variables. -/
def On (m : I → MeasurableSpace Ω) (S : Finset I) (U : Set Ω) : Prop :=
  MeasurableSet[⨆ i ∈ (S : Set I), m i] U

theorem On.mono {S T : Finset I} {U : Set Ω} (h : On m S U) (hs : S ⊆ T) : On m T U := by
  have le : (⨆ i ∈ (S : Set I), m i) ≤ ⨆ i ∈ (T : Set I), m i :=
    iSup₂_le fun i hi => le_iSup₂ (f := fun j (_ : j ∈ (T : Set I)) => m j) i (hs hi)
  exact le U h

theorem On.avoid (h : ∀ b, On m (R b) (E b)) (S : Finset B) :
    On m (S.biUnion R) (avoidEvents E S) := by
  have he : avoidEvents E S = ⋂ b ∈ S, (E b)ᶜ := by
    ext ω
    simp [avoidEvents]
  rw [he]
  apply Finset.measurableSet_biInter
  intro b hb
  apply MeasurableSet.compl
  exact (h b).mono (fun i hi => Finset.mem_biUnion.mpr ⟨b,hb,hi⟩)

theorem On.all {U : I → Set Ω} (hu : ∀ i, MeasurableSet[m i] (U i)) (T : Finset I) :
    On m T (⋂ i ∈ T, U i) := by
  apply Finset.measurableSet_biInter
  intro i hi
  have le : m i ≤ ⨆ j ∈ (T : Set I), m j := le_iSup₂ (f := fun j (_ : j ∈ (T : Set I)) => m j) i hi
  exact le _ (hu i)

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem On.measurable (hm : ∀ i, m i ≤ mΩ) {S : Finset I} {U : Set Ω} (h : On m S U) :
    MeasurableSet U := by
  have le : (⨆ i ∈ (S : Set I), m i) ≤ mΩ := iSup₂_le fun i _ => hm i
  exact le U h

omit [IsProbabilityMeasure μ] in
/-- Non-neighbors may overlap arbitrarily with each other. Only the union
of their supports needs to be disjoint from the distinguished support. -/
theorem indep_avoid (hm : ∀ i, m i ≤ mΩ) (hi : iIndep m μ)
    (h : ∀ b, On m (R b) (E b)) (b : B) (S : Finset B)
    (hb : b ∉ S) (hn : ∀ c ∈ S, ¬ (resourceGraph R).Adj b c) :
    IndepSet (E b) (avoidEvents E S) μ := by
  have hd : Disjoint (R b : Set I) (S.biUnion R : Set I) := by
    apply Set.disjoint_left.mpr
    intro i hib his
    obtain ⟨c,hc,hic⟩ := Finset.mem_biUnion.mp his
    exact hn c hc ((resourceGraph_adj R b c).mpr
      ⟨fun he => hb (he.symm ▸ hc), i, hib,hic⟩)
  exact (indep_iSup_of_disjoint hm hi hd).indepSet_of_measurableSet (h b) (On.avoid h S)

/-- Local lemma in an arbitrary product of independent sigma algebras. -/
theorem avoid_on_resources [Fintype B] (hm : ∀ i, m i ≤ mΩ) (hi : iIndep m μ)
    (h : ∀ b, On m (R b) (E b)) {r : ℕ} {η : ℝ}
    (hne : ∀ b, (R b).Nonempty) (hr : ∀ b, (R b).card ≤ r)
    (hη : 0 ≤ η) (hu : η ≤ 1 / 4) (hs : (r : ℝ) * η ≤ 1 / 4)
    (hw : ∀ a, resourceWeight R (fun b => μ.real (E b)) a ≤ η) :
    0 < μ.real (avoidEvents E Finset.univ) := by
  have he := fun b => (h b).measurable hm
  exact resourceGraph_local_lemma he
    (lopsidedCondition_of_indepSet he (indep_avoid hm hi h)) hne hη hu hs hr hw

end Papers.Shared.Hits
