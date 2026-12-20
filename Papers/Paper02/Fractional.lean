module

public import Papers.Shared.Probability.FiniteSimplex
public import Papers.Shared.Probability.UniformCoordinates
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {r : ℝ}

/-- Feasibility of the independent-set covering LP, including the empty graph. -/
def FractionalLE (H : SimpleGraph V) (r : ℝ) : Prop :=
  ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∀ S, 0 < w S → H.IsIndepSet (S : Set V)) ∧
    (∑ S, w S) ≤ r ∧ ∀ x, 1 ≤ ∑ S, flag (x ∈ S) * w S

def IndependentLaw (H : SimpleGraph V) (p : Law (Finset V)) : Prop :=
  ∀ S, 0 < p.mass S → H.IsIndepSet (S : Set V)

def marginal (p : Law (Finset V)) (x : V) := p.prob fun S => x ∈ S

theorem fractional_iff_law (hr : 0 < r) :
    FractionalLE H r ↔ ∃ p, IndependentLaw H p ∧ ∀ x, 1/r ≤ marginal p x := by
  constructor
  · rintro ⟨w,hw,hi,ht,hx⟩
    let u := fun S : Finset V => w S + if S = ∅ then r - ∑ T, w T else 0
    have hu (S) : 0 ≤ u S := add_nonneg (hw S) (by split; exact sub_nonneg.mpr ht; exact le_rfl)
    let p : Law (Finset V) :=
      ⟨fun S => u S / r,fun S => div_nonneg (hu S) hr.le,by
        simp only [div_eq_mul_inv,← Finset.sum_mul]
        rw [← div_eq_mul_inv,div_eq_iff hr.ne']
        simp [u,Finset.sum_add_distrib]⟩
    refine ⟨p,fun S hS => ?_,fun x => ?_⟩
    · by_cases he : S = ∅
      · simp [he]
      have hpos : 0 < u S := (div_pos_iff_of_pos_right hr).mp hS
      exact hi S (by simpa [u,he] using hpos)
    rw [marginal, Law.prob, Law.avg]
    simp only [p,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ((hx x).trans (Finset.sum_le_sum ?_)) (by positivity)
    intro S _
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by
      split; exact sub_nonneg.mpr ht; exact le_rfl)) (flag_nonneg _)
  · rintro ⟨p,hi,hx⟩
    refine ⟨fun S => p.mass S * r,fun S => mul_nonneg (p.nonneg S) hr.le,
      fun S hp => hi S (pos_of_mul_pos_left hp hr.le),by rw [← Finset.sum_mul,p.total,one_mul],
      fun x => ?_⟩
    have h := (div_le_iff₀ hr).mp (hx x)
    simpa only [marginal,Law.prob,Law.avg,Finset.sum_mul,mul_assoc] using h

/-- Thin one coordinate by mixing the original set with its deletion. -/
theorem IndependentLaw.thin {p : Law (Finset V)} (hp : IndependentLaw H p)
    (x : V) {a : ℝ} (ha : 0 < a) (hx : a ≤ marginal p x) :
    ∃ q, IndependentLaw H q ∧ marginal q x = a ∧
      ∀ y, y ≠ x → marginal q y = marginal p y := by
  have hpos := ha.trans_le hx
  have h : a / marginal p x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha.le hpos.le,(div_le_one hpos).mpr hx⟩
  let q := p.push (fun S => S.erase x)
  have hq : IndependentLaw H q := by
    intro S hS
    obtain ⟨T,ht,rfl⟩ := Law.push_support hS
    exact fun _ hu _ hv => hp T ht (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv)
  refine ⟨q.blend p h,?_,?_,?_⟩
  · intro S hS
    rcases (p.nonneg S).eq_or_lt with he|he
    · apply hq S
      by_contra! hn
      have hz := le_antisymm hn (q.nonneg S)
      simp [Law.blend,← he,hz] at hS
    exact hp S he
  · have he : marginal q x = 0 := by
      rw [marginal,show q = _ from rfl,Law.push_prob]
      exact p.prob_of_none (by simp)
    unfold marginal Law.prob at *
    rw [Law.blend_avg,he,mul_zero,zero_add,div_mul_cancel₀ _ hpos.ne']
  · intro y hy
    have he : marginal q y = marginal p y := by
      simp only [marginal,q,Law.push_prob,Finset.mem_erase,hy,ne_eq,not_false_eq_true,true_and]
    unfold marginal Law.prob at *
    rw [Law.blend_avg,he]
    ring

theorem FractionalLE.exact (h : FractionalLE H r) (hr : 0 < r) :
    ∃ p, IndependentLaw H p ∧ ∀ x, marginal p x = 1/r := by
  have haux (T : Finset V) : ∃ p, IndependentLaw H p ∧
      (∀ x, 1/r ≤ marginal p x) ∧ ∀ x ∈ T, marginal p x = 1/r := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨p,hp,hx⟩ := (fractional_iff_law hr).mp h
      exact ⟨p,hp,hx,by simp⟩
    | @insert x T hx ih =>
      obtain ⟨p,hp,hle,he⟩ := ih
      obtain ⟨q,hq,hy,hz⟩ := hp.thin x (by positivity) (hle x)
      refine ⟨q,hq,fun y => ?_,fun y hyt => ?_⟩
      · by_cases hxy : y = x
        · exact hxy.symm ▸ hy.ge
        exact (hle y).trans_eq (hz y hxy).symm
      rcases Finset.mem_insert.mp hyt with rfl|hyt
      · exact hy
      exact (hz y (fun h' => hx (h' ▸ hyt))).trans (he y hyt)
  obtain ⟨p,hp,_,he⟩ := haux Finset.univ
  exact ⟨p,hp,fun x => he x (Finset.mem_univ _)⟩

theorem FractionalLE.induce (h : FractionalLE H r) (hr : 0 < r)
    (U : Set V) [Fintype U] : FractionalLE (H.induce U) r := by
  obtain ⟨p,hp,hx⟩ := (fractional_iff_law hr).mp h
  let restrict := fun S : Finset V => Finset.univ.filter (fun x : U => x.val ∈ S)
  refine (fractional_iff_law hr).mpr ⟨p.push restrict,?_,?_⟩
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := Law.push_support hS
    intro x hu y hv hxy
    exact hp T hT (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      (Subtype.val_injective.ne hxy)
  · intro x
    simpa [marginal,Law.push_prob,restrict] using hx x.val

/-- Each neighborhood may use a different distribution. -/
def LocallyFractional (H : SimpleGraph V) (r : ℝ) :=
  ∀ v, FractionalLE (H.induce (H.neighborSet v)) r

theorem FractionalLE.local (h : FractionalLE H r) (hr : 0 < r) :
    LocallyFractional H r := fun v => h.induce hr (H.neighborSet v)

theorem local_of_triangleFree (h : H.CliqueFree 3) (hr : 1 ≤ r) :
    LocallyFractional H r := by
  intro v
  have hr' : 0 < r := zero_lt_one.trans_le hr
  refine (fractional_iff_law hr').mpr ⟨Law.point Finset.univ,?_,?_⟩
  · intro _ _ x _ y _ hne
    exact H.isIndepSet_neighborSet_of_triangleFree h v x.property y.property
      (Subtype.val_injective.ne hne)
  intro x
  rw [marginal,Law.prob,Law.point_avg]
  simpa [flag] using (div_le_one hr').mpr hr

theorem fractional_of_colorable {b : ℕ} (hc : H.Colorable b) (hb : 0 < b)
    (hbr : (b:ℝ) ≤ r) : FractionalLE H r := by
  obtain ⟨c⟩ := hc
  let _ : NeZero b := ⟨hb.ne'⟩
  let C := fun i => Finset.univ.filter (fun x => c x = i)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  refine (fractional_iff_law (hb'.trans_le hbr)).mpr ⟨(equip (Fin b)).push C,?_,?_⟩
  · intro S hS
    obtain ⟨i,_,rfl⟩ := Law.push_support hS
    intro x hx y hy _ hadj
    exact c.valid hadj (((Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hy).2.symm)
  · intro x
    rw [marginal,Law.push_prob,Law.prob,equip_avg]
    simpa [C,flag] using one_div_le_one_div_of_le hb' hbr

end Papers.Paper02
