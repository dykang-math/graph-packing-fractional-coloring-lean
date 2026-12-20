module

public import Papers.Paper02.LineLocal
public import Papers.Paper02.LocalBudget
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats Trials
variable {V W I : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {X Y : Finset V} {U : Finset W} {x y : V} {u v : W} {i k : I}
  {M n m d b : ℝ} {j : ℕ}

variable [Fintype I] [Fintype V] [Fintype W] {F : Board V W I} {S T : Finset I}

variable {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {Φ : ℝ → ℝ}


structure Notice {I : Type} (A : I → Type) where
  scope : Finset I
  bad : (∀ i, A i) → Prop
  fee : ℝ

def Notice.cost (S : Finset I) (e : Notice A) := flag (¬ Disjoint S e.scope) * e.fee

def dues {J : Type} [Fintype J] (a : J → Notice A) (S : Finset I) := ∑ j, (a j).cost S

def FewRows (F : Board V W I) (S : Finset I) :=
  ∃ R ⊆ F.X, (R.card:ℝ) ≤ 2*F.d ∧ S ⊆ tracks F.row R

def Cheap (F : Board V W I) (S : Finset I) (t : ℝ) :=
  FewRows F S ∨ F.b ≤ t

/-- The exponent scale t is 1 for a conflict and a degree or the order for a deviation. -/
structure Admissible (F : Board V W I) (P : Draw A) (e : Notice A) : Prop where
  reads : Reads e.scope e.bad
  limit : e.fee ∈ Set.Icc (0:ℝ) (1/2)
  cost : ∃ t : ℝ, 1 ≤ t ∧ Cheap F e.scope t ∧ F.weight e.scope ≤ 2*t ∧
    P.dist.prob e.bad ≤ e.fee * price F.M t

def Tariff (F : Board V W I) {J : Type} [Fintype J] (a : J → Notice A) :=
  ∀ S t, 1 ≤ t → Cheap F S t → dues a S ≤ budget F.M (F.weight S) t

def quiet (A : I → Type) : Notice A := ⟨∅,fun _ => False,0⟩

variable {J L : Type} [Fintype J] [Fintype L] {a : J → Notice A}

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem dues_join (a : J → Notice A) (b : L → Notice A) (S : Finset I) :
    dues (Sum.elim a b) S = dues a S + dues b S := by rw [dues,Fintype.sum_sum_type]; rfl

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem dues_load (a : J → Notice A) (S : Finset I) :
    dues a S = loadAt (fun j => (a j).scope) (fun j => (a j).fee) S :=
  (loadAt_sum _ _ _).symm

omit [Fintype I] [∀ i, Fintype (A i)] in
@[simp] theorem quiet_cost (S : Finset I) : (quiet A).cost S = 0 := by simp [Notice.cost,quiet]

theorem quiet_ok {F : Board V W I} (hf : F.Valid) (P : Draw A) : Admissible F P (quiet A) := by
  refine ⟨fun _ _ _ => rfl,⟨le_rfl,by norm_num [quiet]⟩,1,le_rfl,.inl
    ⟨∅,Finset.empty_subset _,?_,Finset.empty_subset _⟩,?_,?_⟩
  · simp only [Finset.card_empty,Nat.cast_zero]; linarith only [hf.dp]
  · norm_num [quiet,Board.weight]
  simp [quiet,Law.prob,flag,Law.avg_const]

omit [Fintype V] [Fintype W] in
theorem deviation_ok {t : ℝ} (ht : 1 ≤ t) (hg : 1 ≤ t*gamma F.M)
    (hc : Cheap F S t) (hw : F.weight S ≤ 2*t)
    {E : (∀ i, A i) → Prop} (hr : Reads S E)
    (he : P.dist.prob E ≤ Real.exp (-2*t*gamma F.M)) :
    Admissible F P ⟨S,E,price F.M t⟩ := by
  refine ⟨hr,⟨(price_pos ..).le,price_le hg⟩,t,ht,hc,hw,he.trans_eq ?_⟩
  change _ = price _ _ * _
  unfold price
  rw [← Real.exp_add]
  congr 1
  ring

theorem Board.Valid.criterion (hf : F.Valid) (ha : ∀ j, Admissible F P (a j))
    (ht : Tariff F a) : Criterion P.dist (fun j => (a j).bad)
      (adjacent (fun j => (a j).scope)) (fun j => (a j).fee) := by
  refine criterion_of_load P.law (fun j => (ha j).reads) (fun j => (ha j).limit) ?_
  intro j
  obtain ⟨t,hh,hc,hw,he⟩ := (ha j).cost
  rw [← dues_load]
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (ha j).limit.1
  apply Real.exp_le_exp.mpr
  linarith only [ht _ t hh hc,event_budget hf.large hh hw]

theorem FewRows.strip (hf : F.Valid) (hx : x ∈ F.X) (hy : y ∈ F.X) :
    FewRows F (F.strip x y) :=
  ⟨F.vicinity x y,F.vicinity_sub x y,hf.vicinity_card hx hy,Finset.Subset.refl _⟩

end Papers.Paper02
