module

public import Papers.Paper02.ObservedRound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats Trials
variable {M n d b a t : ℝ}

/-- A rate for the exponent of the local lemma, uniform in the event scale t.
The unnormalized sum itself need not be small. -/
theorem event_budget_rate (h : Large M) (ht : 1 ≤ t) (ha : a ≤ 2*t) :
    budget M a t ≤ 148 * (t*gamma M) / M^8 := by
  have hm := h.pos
  have hp : 0 < t := by linarith
  apply (add_le_add_left (charge_mono M ha) _).trans
  unfold charge theta smallCost gamma
  field_simp
  linarith only [h.size,h.pow (k := 22) (by decide)]

/-- Total weight of the events involving any of the four observed factors. -/
theorem cell_budget_rate (h : Large M) (ha : a ≤ 16*M^2) :
    budget M a 1 ≤ 484/M^76 := by
  have hm := h.pos
  apply (add_le_add_left (charge_mono M ha) _).trans
  unfold charge theta smallCost
  field_simp
  linarith only [h.size,h.pow (k := 24) (by decide)]

/-- The factor 80 pays for freezing the shared trials on both sides of the comparison. -/
theorem overlap_rate (hr : Regime M d b n) :
    20*M^4*theta M * (4*n^2*d*b^2) ≤ (80*gamma M/M^63)*n^4 := by
  have hm := hr.large.pos
  have hn := hr.np
  have hd := hr.dp
  have h₁ := pow_le_pow_left₀ (mul_nonneg hd.le hr.bp.le) hr.product 2
  unfold gamma theta
  field_simp
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ M^97 by positivity),
    mul_le_mul_of_nonneg_right hr.low (sq_nonneg n)]

namespace Tests

variable {V W I : Type} [Fintype I] [Fintype V] [Fintype W] {F : Board V W I}
  {x y : V} {u v : W} {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {Φ : ℝ → ℝ}

theorem adjacent_weight_rate (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ)
    (S : Finset I) (ht : 1 ≤ t) (hc : Cheap F S t) (hs : F.weight S ≤ 2*t) :
    dues (ledger F P hat Φ) S ≤ 148 * (t*gamma F.M) / F.M^8 :=
  (ledger_tariff hf hr P hat Φ S t ht hc).trans (event_budget_rate hf.large ht hs)

theorem neighboring_events_rate (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ) :
    let a := ledger F P hat Φ
    ∀ i, ∃ t : ℝ, 1 ≤ t ∧ P.dist.prob (a i).bad ≤ (a i).fee * price F.M t ∧
      (∑ k ∈ adjacent (fun j => (a j).scope) i, (a k).fee) ≤ 148 * (t*gamma F.M) / F.M^8 := by
  intro a i
  have ha := ledger_ok hf ht hw
  obtain ⟨t,h₁,hc,hs,hp⟩ := (ha i).cost
  refine ⟨t,h₁,hp,?_⟩
  have h := adjacent_weight_rate hf hr P hat Φ _ h₁ hc hs
  rw [dues_load] at h
  apply le_trans _ h
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hk => mem_near.mpr (mem_adjacent.mp hk).2)
    (fun k _ _ => (ha k).limit.1)

theorem conditioning_rate (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ)
    (hx : x ∈ F.X) (hy : y ∈ F.X) (hu : u ∈ F.U) (hv : v ∈ F.U)
    (hp : 0 < P.dist.prob (successful F P hat Φ)) :
    |(P.dist.after _ hp).avg (cell hat x y u v) - P.dist.avg (cell hat x y u v)| ≤
      968*gamma F.M/F.M^2 := by
  let _ : ∀ i, MeasurableSpace (A i) := fun _ => ⊤
  let _ : ∀ i, MeasurableSingletonClass (A i) := fun _ => ⟨fun _ => trivial⟩
  obtain ⟨_,_,_,hpr,hl,_⟩ := measured_cell hf hr ht hw hx hy hu hv
  rw [← conditional_integral P.law (successful F P hat Φ) hp,← experiment_integral] at hl
  have hs : FewRows F (F.meets x y u v) :=
    ⟨_,F.vicinity_sub x y,hf.vicinity_card hx hy,F.meets_strip x y u v⟩
  have hh := (hpr.trans (ledger_tariff hf hr P hat Φ _ 1 le_rfl (.inl hs))).trans
    (cell_budget_rate hf.large (hf.meets_le hx hy hu hv))
  apply hl.trans
  apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*F.M^4 by positivity)).trans
  have hm := hf.large.pos
  unfold gamma
  field_simp
  norm_num

end Tests

/-- A comparison of averages lifts through the signed expansion, including
all row and column coincidences, before the common normalization. -/
theorem fourth_comparison {V W Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (X : Finset V) (U : Finset W) (p : Law Ω) (q : Law Δ)
    (f : Ω → V → W → ℝ) (g : Δ → V → W → ℝ)
    (hn : 0 < n) (D : V → V → W → W → ℝ) {c : ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ u ∈ U, ∀ v ∈ U,
      |p.avg (fun z => cell4 (center (f z)) x y u v) -
       q.avg (fun z => cell4 (center (g z)) x y u v)| ≤ D x y u v)
    (hd : (∑ x ∈ X, ∑ y ∈ X, ∑ u ∈ U, ∑ v ∈ U, D x y u v) ≤ c*n^4) :
    |p.avg (fun z => fourth (f z) X U n) - q.avg (fun z => fourth (g z) X U n)| ≤ c := by
  simp only [fourth,div_eq_mul_inv]
  rw [mul_right,mul_right,← sub_mul,← div_eq_mul_inv,abs_div,abs_of_pos (by positivity : 0 < n^4),
    div_le_iff₀ (by positivity)]
  apply le_trans _ hd
  simp only [raw4_expansion,Law.avg_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x hx
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y hy
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro u hu
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (h x hx y hy u hu))

namespace Tests

variable {V W I : Type} [Fintype I] [Fintype V] [Fintype W] {F : Board V W I}
  {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {Φ : ℝ → ℝ}

/-- The unconditional error from shared coordinates, before avoidance. -/
theorem unconditioned_fourth_rate (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ) :
    |P.dist.avg (fun z => fourth (hat z) F.X F.U F.n) - fourth w F.X F.U F.n| ≤
      80*gamma F.M/F.M^63 := by
  let c := 20*F.M^4*theta F.M
  have hc : 0 ≤ c := by have := hf.large.th; unfold c; positivity
  rw [← P.dist.avg_const (fourth w F.X F.U F.n)]
  apply fourth_comparison F.X F.U P.dist P.dist hat (fun _ => w) hf.np
    (fun x y u v => c * F.weight (F.overlap x y u v))
  · intro x hx y hy u hu v hv
    rw [Law.avg_const]
    exact cell_bias hf ht hw hx hy hu hv
  simp only [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (overlap_total hf hr) hc).trans (overlap_rate hr)

/-- The signed change under avoidance has a uniform rate even when the
avoidance event is extremely unlikely. -/
theorem fourth_conditioning_rate (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ)
    (hp : 0 < P.dist.prob (successful F P hat Φ)) :
    |(P.dist.after _ hp).avg (fun z => fourth (hat z) F.X F.U F.n) -
      P.dist.avg (fun z => fourth (hat z) F.X F.U F.n)| ≤ 968*gamma F.M/F.M^2 := by
  let c := 968*gamma F.M/F.M^2
  have hc : 0 ≤ c := by have := hf.large.gam; unfold c; positivity
  refine fourth_comparison F.X F.U (P.dist.after _ hp) P.dist hat hat hf.np
    (fun _ _ _ _ => c) (fun _ hx _ hy _ hu _ hv => conditioning_rate hf hr ht hw hx hy hu hv hp) ?_
  simp only [Finset.sum_const,nsmul_eq_mul,hf.xm,hf.um]
  exact le_trans (by ring_nf; exact le_rfl : _ ≤ c * F.m^4)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.mp.le hf.mn 4) hc)

/-- A single coefficient valid for every permissible input to Lemma 4.1. -/
theorem conditional_fourth_rate (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ)
    (hp : 0 < P.dist.prob (successful F P hat Φ)) :
    |(P.dist.after _ hp).avg (fun ω => fourth (hat ω) F.X F.U F.n) -
      fourth w F.X F.U F.n| ≤ 1048*gamma F.M/F.M^2 := by
  have h₁ := unconditioned_fourth_rate hf hr ht hw
  have h₂ := fourth_conditioning_rate hf hr ht hw hp
  have hm := hf.large.pos
  have hg := hf.large.gam
  have h₃ := div_le_div_of_nonneg_left (show 0 ≤ 80*gamma F.M by positivity)
    (show 0 < F.M^2 by positivity)
    (pow_le_pow_right₀ hf.large.one (show 2 ≤ 63 by decide))
  apply (abs_sub_le _ (P.dist.avg (fun z => fourth (hat z) F.X F.U F.n)) _).trans
  apply (add_le_add h₂ (h₁.trans h₃)).trans
  rw [← add_div]
  exact le_of_eq (by ring)

end Tests

/-- All three relative errors can be made small with a *common* threshold.
No upper bound on the event parameter t is used. -/
theorem uniform_rates (hm : Large M) {ε : ℝ} (he : 0 < ε) (hs : 1048/ε ≤ M) :
    tolerance M ≤ ε*sigma M ∧
    1048*gamma M/M^2 ≤ ε*gamma M ∧
    ∀ t : ℝ, 1 ≤ t → 148*(t*gamma M)/M^8 ≤ ε*(t*gamma M) := by
  have hp := hm.pos
  have hg := hm.gam
  have e := (div_le_iff₀ he).mp hs
  refine ⟨tolerance_uniform he ((div_le_div_of_nonneg_right (by norm_num) he.le).trans hs),?_,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_right_comm ε]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [e,mul_le_mul_of_nonneg_left (hm.pow (k := 2) (by decide)) he.le]) hg.le
  intro t ht
  rw [div_le_iff₀ (by positivity),mul_right_comm ε]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [e,mul_le_mul_of_nonneg_left (hm.pow (k := 8) (by decide)) he.le])
    (mul_nonneg (zero_le_one.trans ht) hg.le)

/-- A strengthened Lemma 4.1. Only the literal proposal and inactivity
probabilities are specified. The very same outcome achieves the smaller
fourth-order error and all the size, degree, line and edge guarantees. -/
theorem lemma41_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧
      ∀ {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
        [DecidableRel H.Adj] [DecidableRel G.Adj],
        Fintype.card V = Fintype.card W →
        D ≤ H.maxDegree → H.maxDegree ≤ G.maxDegree →
        (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree →
        (H.maxDegree:ℝ)*G.maxDegree ≤ Real.log H.maxDegree * Fintype.card V →
        let B := Arena.ofGraphs H G
        ∀ j < last B.M, ∀ (X : Finset V) (U : Finset W), B.shape X U j →
          ∀ Q : V → W → ℝ, Doubly X U Q →
          (∀ x ∈ X, ∀ u ∈ U, Q x u ≤ 2*B.M/X.card) →
          let F := B.board X U Q
          ∀ (A : Entry X U Q → Type) [∀ i, Fintype (A i)] (P : Draw A),
          (∀ i, (P.law i).prob (P.yes i) = theta B.M*Q i.val.1 i.val.2) →
          (∀ i, 1 - 2*(theta B.M*Q i.val.1 i.val.2) ≤ (P.law i).prob (· = P.off i)) →
          ∀ (w : V → W → ℝ) (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ),
          Update F P w hat Φ →
          ∃ ω, Outcome F P w hat Φ j ω (ε*sigma B.M) ∧
            fourth (hat ω) (kept F.row X (P.chosen ω)) (kept F.col U (P.chosen ω)) B.n ≤
                fourth w X U B.n + ε*gamma B.M := by
  obtain ⟨D,hD,hM⟩ := scale_eventually (max (2^200) (1048/ε))
  refine ⟨D,hD,?_⟩
  intro V W _ _ H G _ _ heq hd ho hl hu B j hj X U hs Q hq hc F A _ P hp ha w hat Φ hw
  have ⟨hm,he'⟩ := max_le_iff.mp (hM _ hd)
  have hb : B.Valid := Arena.ofGraphs_valid H G heq ho hm hl hu
  have hf : F.Valid := hb.board hj.le hs hq hc
  have ht : TrialsFor F P := (trialsFor_iff_rates hf P).mpr ⟨hp,ha⟩
  -- Use the equality procedure that defines the product sample space in Draw.dist.
  let _ : DecidableEq (Entry X U Q) := fun _ _ => Classical.propDecidable _
  have hpos : 0 < P.dist.prob (Tests.successful F P hat Φ) :=
    Tests.good_prob hf hb.bounds ht hw
  obtain ⟨ω,hω,h⟩ := exists_le_avg (P.dist.after _ hpos) (fun z => fourth (hat z) X U B.n)
  obtain ⟨hg,h₀⟩ := after_support _ hω
  have h₁ := (abs_le.mp (Tests.conditional_fourth_rate hf hb.bounds ht hw hpos)).2
  have hr : fourth (hat ω) X U B.n ≤ fourth w X U B.n + 1048*gamma B.M/B.M^2 :=
    h.trans (sub_le_iff_le_add'.mp h₁)
  have ⟨hσ,hγ,_⟩ := uniform_rates hb.bounds.large he he'
  have hγ' := (uniform_rates hb.bounds.large zero_lt_one
    (by rw [div_one]; linarith only [hb.bounds.large.size])).2.1
  rw [one_mul] at hγ'
  exact ⟨ω,outcome_of_selection hf hs ht hw hσ h₀ hg
    (hr.trans (add_le_add_right hγ' _)),
    (fourth_delete (hat ω) (kept_sub ..) (kept_sub ..) B.n).trans
      (hr.trans (add_le_add_right hγ _))⟩

end Papers.Paper02
