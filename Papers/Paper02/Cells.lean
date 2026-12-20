module

public import Papers.Paper02.Tariff
public import Papers.Paper02.Shared.MeasuredChange
public import Papers.Paper02.Overlaps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open MeasureTheory ProbabilityTheory Papers.Shared
open Papers.Shared.Draws Papers.Shared.PermutationStats Trials
variable {V W I : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {X Y : Finset V} {U : Finset W} {x y : V} {u v : W} {i k : I}
  {M n m d b : ℝ} {j : ℕ}

variable [Fintype I] [Fintype V] [Fintype W] {F : Board V W I} {S T : Finset I}

variable {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {Φ : ℝ → ℝ}


def piece (hat : (∀ i, A i) → V → W → ℝ) (x y : V) (u v : W) (k : Bool × Bool) (ω) :=
  center (hat ω) (if k.1 then x else y) (if k.2 then u else v)

def cell (hat : (∀ i, A i) → V → W → ℝ) (x y : V) (u v : W) (ω) :=
  cell4 (center (hat ω)) x y u v

omit [Fintype V] [Fintype W] [Fintype I] [∀ i, Fintype (A i)] in
theorem cell_product (hat : (∀ i, A i) → V → W → ℝ) (x y : V) (u v : W) :
    cell hat x y u v = fun ω => ∏ k, piece hat x y u v k ω := by
  funext ω
  simp [piece,cell,cell4,Fintype.prod_prod_type,mul_assoc]

omit [Fintype V] [Fintype W] in
theorem piece_reads (hw : Update F P w hat Φ) (hx : x ∈ F.X) (hy : y ∈ F.X)
    (hu : u ∈ F.U) (hv : v ∈ F.U) (k : Bool × Bool) :
    Reads (F.sources x y u v k) (piece hat x y u v k) := by
  have hh := hw.localize _ (show (if k.1 then x else y) ∈ F.X by split <;> assumption)
    _ (show (if k.2 then u else v) ∈ F.U by split <;> assumption)
  exact fun ω τ h => congrArg (· - 1) (hh ω τ h)

theorem piece_bound (hf : F.Valid) (hw : Update F P w hat Φ)
    (hx : x ∈ F.X) (hy : y ∈ F.X) (hu : u ∈ F.U) (hv : v ∈ F.U)
    (k : Bool × Bool) (ω) : |piece hat x y u v k ω| ≤ F.M := by
  have hh := hw.range ω _ (show (if k.1 then x else y) ∈ F.X by split <;> assumption)
    _ (show (if k.2 then u else v) ∈ F.U by split <;> assumption)
  unfold piece center
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,hf.large.one]

omit [Fintype V] [Fintype W] in
theorem cell_of_means (hw : Update F P w hat Φ)
    (hx : x ∈ F.X) (hy : y ∈ F.X) (hu : u ∈ F.U) (hv : v ∈ F.U) :
    ∏ k, P.dist.avg (piece hat x y u v k) = cell4 (center w) x y u v := by
  have e (k : Bool × Bool) : P.dist.avg (piece hat x y u v k) =
      center w (if k.1 then x else y) (if k.2 then u else v) := by
    have hh := hw.mean _ (show (if k.1 then x else y) ∈ F.X by split <;> assumption)
      _ (show (if k.2 then u else v) ∈ F.U by split <;> assumption)
    unfold piece center
    rw [Law.avg_sub _ _ (fun _ => 1),Law.avg_const,hh]
  simp [e,Fintype.prod_prod_type,cell4,mul_assoc]

theorem cell_bias (hf : F.Valid) (ht : TrialsFor F P) (hw : Update F P w hat Φ)
    (hx : x ∈ F.X) (hy : y ∈ F.X) (hu : u ∈ F.U) (hv : v ∈ F.U) :
    |P.dist.avg (cell hat x y u v) - cell4 (center w) x y u v| ≤
      20*F.M^4*theta F.M * F.weight (F.overlap x y u v) := by
  have h := shared_freeze P.law P.off (D := Finset.univ) (S := F.overlap x y u v)
    (R := F.sources x y u v) (F := piece hat x y u v)
    (fun k _ => piece_reads hw hx hy hu hv k)
    (fun a _ b _ => F.distinct_sources x y u v a b) hf.large.pos.le
    (fun k _ => piece_bound hf hw hx hy hu hv k)
  change |P.dist.avg _ - ∏ k, P.dist.avg (piece hat x y u v k)| ≤ _ at h
  rw [← cell_product,cell_of_means hw hx hy hu hv] at h
  norm_num only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Nat.cast_ofNat,Nat.reduceMul] at h
  have hc := Finset.sum_le_sum (s := F.overlap x y u v) (fun i _ => ht.rate i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at hc
  apply h.trans
  unfold Board.weight
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ F.M^4 by positivity)]

namespace Tests

def successful (F : Board V W I) (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ) :=
  avoid (fun j => (ledger F P hat Φ j).bad) Finset.univ


section Measured

variable [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- The actual dependency graph of §5.2. Both orientations of a shared
coordinate are present, and the simultaneous remote events may overlap. -/
theorem ledger_measure (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ) :
    let a := ledger F P hat Φ
    let R := fun j => (a j).scope
    let E := fun j => {ω | (a j).bad ω}
    let m := experiment P.law
    iIndepFun (fun i (ω : ∀ j, A j) => ω i) m ∧
    (∀ j, Hits.On (coordinate A) (R j) (E j)) ∧
    (∀ j T, j ∉ T → (∀ k ∈ T, ¬ (resourceGraph R).Adj j k) →
      IndepSet (E j) (avoidEvents E T) m) ∧
    (∀ j, m.real (E j) ≤ (a j).fee * ∏ k ∈ adjacent R j, (1-(a k).fee)) ∧
    (∀ j T, j ∉ T → (cond m (avoidEvents E T)).real (E j) ≤ (a j).fee) ∧
    0 < m.real (avoidEvents E Finset.univ) := by
  have ha := ledger_ok hf ht hw
  have hc := hf.criterion ha (ledger_tariff hf hr P hat Φ)
  have im := independent_trials P.law
  have meas := fun j => (ha j).reads.measurable
  refine ⟨im,meas,Hits.indep_avoid coord_le im.iIndep meas,?_,?_,?_⟩
  · intro j
    rw [experiment_probability_eq]
    exact hc.bound j
  · intro j T hj
    exact (conditional_probability P.law (ledger F P hat Φ j).bad
      (avoid (fun k => (ledger F P hat Φ k).bad) T)).trans_le (hc.cond T j hj)
  exact (experiment_probability_eq P.law (successful F P hat Φ)).symm ▸
    good_prob hf hr ht hw

/-- The four signed factors are viewed on the same product space as the tests. -/
theorem measured_cell (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ)
    (hx : x ∈ F.X) (hy : y ∈ F.X) (hu : u ∈ F.U) (hv : v ∈ F.U) :
    let a := ledger F P hat Φ
    let G := {ω | successful F P hat Φ ω}
    let G₀ := {ω | remoteAvoidance (fun j => (a j).scope) (fun j => (a j).bad)
      (F.meets x y u v) ω}
    let m := experiment P.law
    let f := cell hat x y u v
    0 < m.real G ∧ 0 < m.real G₀ ∧
    IndepFun f (fun ω => flag (ω ∈ G₀)) m ∧
    (cond m G₀).real Gᶜ ≤ dues a (F.meets x y u v) ∧
    |(∫ ω, f ω ∂(cond m G)) - ∫ ω, f ω ∂m| ≤ 2*F.M^4*(cond m G₀).real Gᶜ ∧
    2*F.M^4*(cond m G₀).real Gᶜ ≤ gamma F.M/2 := by
  have h₁ : Reads (F.meets x y u v) (cell hat x y u v) := by
    rw [cell_product]
    intro ω τ he
    exact Finset.prod_congr rfl fun k _ =>
      piece_reads hw hx hy hu hv k ω τ (fun i hi => he i (F.source_sub _ _ _ _ k hi))
  have h₂ : ∀ ω, |cell hat x y u v ω| ≤ F.M^4 := by
    intro ω
    rw [cell_product]
    simpa using product_abs (D := Finset.univ) (u := fun k => piece hat x y u v k ω)
      (fun k _ => piece_bound hf hw hx hy hu hv k ω)
  have ha := ledger_ok hf ht hw
  have hc := ledger_tariff hf hr P hat Φ
  obtain ⟨gp,rp,ind,prob,loss⟩ := measured_change P.law (fun j => (ha j).reads)
    (hf.criterion ha hc) h₁ h₂
  rw [← dues_load] at prob
  refine ⟨gp,rp,ind,prob,loss,?_⟩
  have hs : FewRows F (F.meets x y u v) :=
    ⟨_,F.vicinity_sub x y,hf.vicinity_card hx hy,F.meets_strip x y u v⟩
  exact (mul_le_mul_of_nonneg_left (prob.trans (hc _ 1 le_rfl (.inl hs))) (by positivity)).trans
    (cell_budget hf.large (hf.meets_le hx hy hu hv))

end Measured

theorem conditional_cell (hf : F.Valid) (hr : Regime F.M F.d F.b F.n)
    (ht : TrialsFor F P) (hw : Update F P w hat Φ)
    (hx : x ∈ F.X) (hy : y ∈ F.X) (hu : u ∈ F.U) (hv : v ∈ F.U)
    (hp : 0 < P.dist.prob (successful F P hat Φ)) :
    |(P.dist.after _ hp).avg (cell hat x y u v) - P.dist.avg (cell hat x y u v)| ≤ gamma F.M/2 := by
  let _ : ∀ i, MeasurableSpace (A i) := fun _ => ⊤
  let _ : ∀ i, MeasurableSingletonClass (A i) := fun _ => ⟨fun _ => trivial⟩
  obtain ⟨_,_,_,_,hl,he⟩ := measured_cell hf hr ht hw hx hy hu hv
  rw [← conditional_integral P.law (successful F P hat Φ) hp,← experiment_integral] at hl
  exact hl.trans he

end Tests

end Papers.Paper02
