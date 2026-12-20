module

public import Papers.Paper02.Shared.Experiment
public import Papers.Paper02.Shared.LocalChange

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open MeasureTheory ProbabilityTheory Papers.Shared Papers.Shared.Draws Papers.Shared.PermutationStats

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
  (p : ∀ i, Law (A i)) {S T : Finset I} {f : (∀ i, A i) → ℝ}
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [DecidableEq I] in
theorem Reads.measurableOnCoordinates {B : Type*} [MeasurableSpace B]
    {g : (∀ i, A i) → B} (hg : Reads S g) :
    Measurable[⨆ i ∈ (S : Set I), coordinate A i] g := by
  intro U _
  exact on_fixed (fun x y he hx => show g y ∈ U from hg x y he ▸ (show g x ∈ U from hx))

omit [DecidableEq I] in
theorem indepFun_of_reads {B C : Type*} [MeasurableSpace B] [MeasurableSpace C]
    {g : (∀ i, A i) → B} {h : (∀ i, A i) → C}
    (hg : Reads S g) (hh : Reads T h) (hd : Disjoint S T) :
    IndepFun g h (experiment p) :=
  indep_of_indep_of_le (indep_iSup_of_disjoint (coord_le (V := A))
    (independent_trials p).iIndep (Finset.disjoint_coe.mpr hd))
      hg.measurableOnCoordinates.comap_le hh.measurableOnCoordinates.comap_le

theorem conditional_probability (E F : (∀ i, A i) → Prop) :
    (cond (experiment p) {x | F x}).real {x | E x} = (joint p).cond E F := by
  rw [cond_real_eq_ratio (Set.toFinite _).measurableSet]
  change (experiment p).real {x | E x ∧ F x} / _ = _
  rw [experiment_probability_eq,experiment_probability_eq]
  rfl

variable {J : Type*} {R : J → Finset I} {E : J → (∀ i, A i) → Prop} {μ : J → ℝ}
  [Fintype J] [DecidableEq J]

/-- All bad events whose supports miss the observed coordinates are avoided. -/
def remoteAvoidance (R : J → Finset I) (E : J → (∀ i, A i) → Prop) (S : Finset I) :=
  avoid E (Finset.univ \ near R S)

/-- Signed statistics, with the failure probability conditioned on remote avoidance.
No lower bound on the probability of total avoidance is needed as an input. -/
theorem measured_change (hr : ∀ j, Reads (R j) (E j))
    (hc : Criterion (joint p) E (adjacent R) μ)
    (hf : Reads S f) {B : ℝ} (hb : ∀ w, |f w| ≤ B) :
    let G := {w | avoid E Finset.univ w}
    let G₀ := {w | remoteAvoidance R E S w}
    let P := experiment p
    0 < P.real G ∧ 0 < P.real G₀ ∧
    IndepFun f (fun w => flag (w ∈ G₀)) P ∧
    (cond P G₀).real Gᶜ ≤ loadAt R μ S ∧
    |(∫ w, f w ∂(cond P G)) - ∫ w, f w ∂P| ≤ 2*B*(cond P G₀).real Gᶜ := by
  let U := Finset.univ \ near R S
  have hU (j) (hj : j ∈ U) : Disjoint S (R j) :=
    Classical.byContradiction fun h => (Finset.mem_sdiff.mp hj).2 (mem_near.mpr h)
  have hd : Disjoint S (U.biUnion R) := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (hU j hj) hi hij
  have hq : (cond (experiment p) {w | avoid E U w}).real {w | avoid E Finset.univ w}ᶜ =
      (joint p).prob (fun w => avoid E U w ∧ ¬avoid E Finset.univ w) /
        (joint p).prob (avoid E U) := by
    change (cond (experiment p) {w | avoid E U w}).real {w | ¬avoid E Finset.univ w} = _
    rw [conditional_probability p (fun w => ¬avoid E Finset.univ w) (avoid E U),Law.cond]
    simp only [and_comm]
  dsimp only [remoteAvoidance]
  refine ⟨?_,?_,indepFun_of_reads p hf (reads_avoid hr U).flag hd,?_,?_⟩
  · rw [experiment_probability_eq]
    exact hc.pos _
  · rw [experiment_probability_eq]
    exact hc.pos U
  · rw [hq,div_le_iff₀ (hc.pos U)]
    have he : Finset.univ \ U = near R S := by ext; simp [U]
    have hh := hc.local_failure Finset.univ U
    rw [he] at hh
    exact hh
  have hmean : ((joint p).after (avoid E U) (hc.pos U)).avg f = (joint p).avg f := by
    rw [after_avg,avoid_mean p hr hU hf,mul_comm,mul_div_cancel_right₀ _ (hc.pos U).ne']
  rw [hq,← conditional_integral p _ (hc.pos Finset.univ),← experiment_integral,
    ← mul_div_assoc]
  have h := conditional_change (joint p) (fun _ a j _ => a j (Finset.mem_univ _))
    (hc.pos Finset.univ) (hc.pos U) hb
  rw [hmean] at h
  exact h

end Papers.Paper02.Trials
