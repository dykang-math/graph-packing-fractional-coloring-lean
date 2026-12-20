module

public import Papers.Paper02.Shared.ObservedTrials
public import Papers.Paper02.MeasuredDeviation
public import Papers.Paper02.OutcomeLemma
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Trials MeasureTheory ProbabilityTheory Papers.Shared.Draws

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  {V W : Type} [Fintype V] [Fintype W] {F : Board V W I}

/-- The original two probability conditions alone imply that the distinguished
inactive value cannot be a proposal. No disjointness hypothesis is needed. -/
theorem trialsFor_iff_rates (hf : F.Valid) (P : Draw A) :
    TrialsFor F P ↔ (∀ i, (P.law i).prob (P.yes i) = theta F.M * F.q i) ∧
      (∀ i, 1 - 2*(theta F.M * F.q i) ≤ (P.law i).prob (· = P.off i)) := by
  have complement (i : I) : active P.law P.off i =
      1 - (P.law i).prob (· = P.off i) := prob_not _ _
  constructor
  · intro h
    exact ⟨h.proposal,fun i => by linarith only [h.rate i, complement i]⟩
  rintro ⟨hp,ha⟩
  refine ⟨?_,hp,fun i => by linarith only [ha i, complement i]⟩
  intro i hy
  have h₁ : (P.law i).prob (· = P.off i) ≤ (P.law i).prob (P.yes i) :=
    (P.law i).prob_mono fun _ _ he => he.symm ▸ hy
  have h₂ : theta F.M * F.q i ≤ 1/4 :=
    (mul_le_of_le_one_right hf.large.th.le (hf.one i)).trans
      (one_div_le_one_div_of_le (by norm_num)
        ((show 4 ≤ F.M by linarith only [hf.large.size]).trans (hf.large.pow (by decide))))
  linarith only [ha i,hp i,h₁,h₂]

variable [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  {Z : ∀ i, Ω → A i} {off : ∀ i, A i} {yes : ∀ i, A i → Prop}

/-- The conditional tail on the original sample space, with no assumptions
on the number of ambient outcomes or on the rest of its sigma-algebra. -/
theorem observed_deviation_after [DecidableEq I] {M b : ℝ} {Q : I → ℝ}
    {S : Finset I} {f : (∀ i, A i) → ℝ}
    (hz : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (hm : 16 ≤ M) (hb : 0 < b) (hroom : 1 ≤ b*gamma M)
    (T : Finset I) (x : ∀ i, A i)
    (hx : 0 < μ.real {ω | ∀ i ∈ T, Z i ω = x i})
    (ha : ∀ i ∈ S \ T, μ.real {ω | Z i ω ≠ off i} ≤ 2*(theta M*Q i))
    (hq : ∑ i ∈ S \ T, Q i ≤ 2*b)
    (hr : Reads S f) (hd : Sensitive off S f (sensitivity M b)) :
    let m := cond μ {ω | ∀ i ∈ T, Z i ω = x i}
    m.real {ω | sigma M/M < |f (fun i => Z i ω) - ∫ a, f (fun i => Z i a) ∂m|} ≤
      Real.exp (-2*b*gamma M) := by
  let Y := fun ω i => Z i ω
  have hy : Measurable Y := Measurable.of_eval hz
  let E := {z | Fixed T x z}
  change 0 < μ.real (Y ⁻¹' E) at hx
  rw [observation_real hy,observed_joint hz hi] at hx
  have ha' (i) (h : i ∈ S \ T) :
      active (marginalLaw μ Z) off i ≤ 2*(theta M*Q i) := by
    rw [active,marginalLaw_prob hz]
    exact ha i h
  let m := cond μ (Y ⁻¹' E)
  change m.real (Y ⁻¹' {z | sigma M / M < |f z - ∫ a, f (Y a) ∂m|}) ≤ _
  rw [observation_real hy,observation_integral hy]
  have hmap : m.map Y = cond (experiment (marginalLaw μ Z)) E :=
    (observation_cond hy E).trans (by rw [observed_joint hz hi])
  rw [hmap]
  exact measured_deviation_after hm hb hroom T x hx ha' hq hr hd

/-- A good outcome is attained with positive probability in every realization
of the independent trials. The expected entries are integrals on that space. -/
theorem observed_round {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ}
    {Φ : ℝ → ℝ} {j : ℕ}
    (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (hs : Shape F.H F.G F.X F.U F.M F.d F.b F.n j)
    (hz : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (hp : ∀ i, μ.real {ω | yes i (Z i ω)} = theta F.M*F.q i)
    (ha : ∀ i, 1 - 2*(theta F.M*F.q i) ≤ μ.real {ω | Z i ω = off i})
    (hw : InBox F.X F.U w F.M)
    (hw' : ∀ z, InBox F.X F.U (hat z) F.M)
    (hm : ∀ x ∈ F.X, ∀ u ∈ F.U, (∫ ω, hat (fun i => Z i ω) x u ∂μ) = w x u)
    (hl : ∀ x ∈ F.X, ∀ u ∈ F.U, Reads (F.linked x u) (fun z => hat z x u))
    (hΦ : ∀ x ∈ F.X, ∀ u ∈ F.U, Φ (w x u) ∈ Set.Icc 0 F.M)
    (hΦ' : ∀ z, ∀ x ∈ F.X, ∀ u ∈ F.U, Φ (hat z x u) ∈ Set.Icc 0 F.M) :
    let P : Draw A := ⟨marginalLaw μ Z,off,yes⟩
    0 < μ.real {ω | Outcome F P w hat Φ j (fun i => Z i ω) (tolerance F.M)} := by
  let P : Draw A := ⟨marginalLaw μ Z,off,yes⟩
  have ht : TrialsFor F P := by
    apply (trialsFor_iff_rates hf P).mpr
    exact ⟨fun i => (marginalLaw_prob hz i _).trans (hp i),
      fun i => (ha i).trans_eq (marginalLaw_prob (μ := μ) hz i (· = off i)).symm⟩
  have hu : Update F P w hat Φ :=
    ⟨hw,hw',fun x hx u hu => (observed_mean hz hi (fun z => hat z x u)).trans (hm x hx u hu),
      hl,hΦ,hΦ'⟩
  obtain ⟨z,h⟩ := round_outcome hf hr hs ht hu le_rfl
  have hpos := h.positive
  change 0 < (joint (marginalLaw μ Z)).mass z at hpos
  rw [observed_mass hz hi] at hpos
  refine hpos.trans_le (measureReal_mono ?_ (measure_ne_top μ _))
  intro ω he
  change Outcome F P w hat Φ j (fun i => Z i ω) (tolerance F.M)
  rw [show (fun i => Z i ω) = z from he]
  exact h

end Papers.Paper02
