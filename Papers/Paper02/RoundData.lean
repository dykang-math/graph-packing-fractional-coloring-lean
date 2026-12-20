module

public import Papers.Paper02.TrialMass
public import Papers.Paper02.Shared.Decoupling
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


structure Draw {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  law : ∀ i, Law (A i)
  off : ∀ i, A i
  yes : ∀ i, A i → Prop

variable {A : I → Type} [∀ i, Fintype (A i)] {P : Draw A}
  {w : V → W → ℝ} {hat : (∀ i, A i) → V → W → ℝ} {Φ : ℝ → ℝ}

namespace Draw

def proposes (P : Draw A) (i : I) (ω : ∀ i, A i) := P.yes i (ω i)
def chosen (P : Draw A) (ω : ∀ i, A i) := Finset.univ.filter fun i => P.proposes i ω
def dist (P : Draw A) := joint P.law
def silent (P : Draw A) (S : Finset I) (ω : ∀ i, A i) := ∀ i ∈ S, ¬P.proposes i ω
def count (P : Draw A) (S : Finset I) (ω : ∀ i, A i) := ∑ i ∈ S, flag (P.proposes i ω)

@[simp] theorem mem_chosen {ω : ∀ i, A i} : i ∈ P.chosen ω ↔ P.proposes i ω := by
  simp [chosen]

omit [Fintype I] in
theorem reads_silent (P : Draw A) (S : Finset I) : Reads S (P.silent S) := by
  intro x y e
  unfold silent proposes
  exact propext (forall_congr' fun i => forall_congr' fun hi => by rw [e i hi])

omit [Fintype I] in
theorem reads_count (P : Draw A) (S : Finset I) : Reads S (P.count S) := by
  intro x y e
  exact Finset.sum_congr rfl fun i hi => by rw [proposes,proposes,e i hi]

omit [Fintype I] in
theorem count_lipschitz (P : Draw A) (S : Finset I) : Sensitive P.off S (P.count S) 1 := by
  intro i hi ω
  rw [count,count,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i hi]
  · unfold flag
    split_ifs <;> norm_num
  intro k _ h
  simp [proposes,Function.update_of_ne h]

theorem count_card (P : Draw A) (S : Finset I) (ω : ∀ i, A i) :
    P.count S ω = ((P.chosen ω ∩ S).card:ℝ) := by
  have he : P.chosen ω ∩ S = S.filter (fun i => P.proposes i ω) := by
    ext i
    simp [and_comm]
  rw [he,← Finset.sum_boole]
  rfl

end Draw

/-- All coordinates are independent by construction of the joint law. -/
structure TrialsFor (F : Board V W I) (P : Draw A) : Prop where
  inactive : ∀ i, ¬ P.yes i (P.off i)
  proposal : ∀ i, (P.law i).prob (P.yes i) = theta F.M * F.q i
  rate : ∀ i, active P.law P.off i ≤ 2*(theta F.M*F.q i)

/-- Only the values of the discount on the relevant weights are needed. -/
structure Update (F : Board V W I) (P : Draw A) (w : V → W → ℝ)
    (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ) : Prop where
  initial : InBox F.X F.U w F.M
  range : ∀ ω, InBox F.X F.U (hat ω) F.M
  mean : ∀ x ∈ F.X, ∀ u ∈ F.U, P.dist.avg (fun ω => hat ω x u) = w x u
  localize : ∀ x ∈ F.X, ∀ u ∈ F.U, Reads (F.linked x u) (fun ω => hat ω x u)
  discount : ∀ x ∈ F.X, ∀ u ∈ F.U, Φ (w x u) ∈ Set.Icc 0 F.M
  discounted : ∀ ω, ∀ x ∈ F.X, ∀ u ∈ F.U, Φ (hat ω x u) ∈ Set.Icc 0 F.M

omit [Fintype V] [Fintype W] [Fintype I] in
theorem TrialsFor.rev (h : TrialsFor F P) : TrialsFor F.rev P :=
  ⟨h.inactive,h.proposal,h.rate⟩

omit [Fintype V] [Fintype W] in
theorem Update.rev (h : Update F P w hat Φ) :
    Update F.rev P (flip w) (fun ω => flip (hat ω)) Φ := by
  refine ⟨h.initial.transpose,fun ω => (h.range ω).transpose,
    fun u hu x hx => h.mean x hx u hu,?_,fun u hu x hx => h.discount x hx u hu,
    fun ω u hu x hx => h.discounted ω x hx u hu⟩
  intro u hu x hx
  rw [Board.linked_rev]
  exact h.localize x hx u hu

omit [Fintype V] [Fintype W] in
theorem TrialsFor.mean_count (h : TrialsFor F P) (S : Finset I) :
    P.dist.avg (P.count S) = theta F.M * F.weight S := by
  unfold Draw.count Draw.dist
  rw [Law.avg_sum _ _ (fun i ω => flag (P.proposes i ω)),Board.weight,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (coordinate_prob P.law i (P.yes i)).trans (h.proposal i)

omit [Fintype V] [Fintype W] in
theorem TrialsFor.prob_pair (h : TrialsFor F P) (hi : i ≠ k) :
    P.dist.prob (fun ω => P.proposes i ω ∧ P.proposes k ω) =
      (theta F.M*F.q i)*(theta F.M*F.q k) := by
  have hr (i : I) : Reads {i} (P.proposes i) := fun x y e =>
    congrArg (P.yes i) (e i (Finset.mem_singleton_self _))
  have hf (ω) : flag (P.proposes i ω ∧ P.proposes k ω) =
      flag (P.proposes i ω) * flag (P.proposes k ω) := by
    by_cases a : P.proposes i ω <;> by_cases b : P.proposes k ω <;> simp [flag,a,b]
  simp only [Law.prob,Draw.dist,hf]
  rw [Reads.independent P.law (hr i).flag (hr k).flag (by simpa using hi)]
  exact congrArg₂ (·*·) ((coordinate_prob P.law i (P.yes i)).trans (h.proposal i))
    ((coordinate_prob P.law k (P.yes k)).trans (h.proposal k))

def kept (r : I → V) (X : Finset V) (S : Finset I) :=
  X.filter fun x => ∀ i ∈ S, r i ≠ x

omit [Fintype V] in
@[simp] theorem mem_kept {r : I → V} : x ∈ kept r X S ↔ x ∈ X ∧ ∀ i ∈ S, r i ≠ x :=
  Finset.mem_filter

omit [Fintype V] in
theorem kept_sub (r : I → V) (X : Finset V) (S : Finset I) : kept r X S ⊆ X :=
  Finset.filter_subset _ _

omit [Fintype V] in
theorem nb_kept (H : SimpleGraph V) (r : I → V) (X : Finset V) (S : Finset I) (x : V) :
    nb H (kept r X S) x = kept r (nb H X x) S := by
  ext; simp [and_right_comm]

omit [Fintype V] in
theorem kept_size {r : I → V} (hin : Set.InjOn r ↑S) (X : Finset V) :
    (kept r X S).card + (S ∩ tracks r X).card = X.card := by
  have h : X \ kept r X S = (S ∩ tracks r X).image r := by
    ext x
    simp only [Finset.mem_sdiff,mem_kept,Finset.mem_image,Finset.mem_inter,mem_tracks]
    constructor
    · rintro ⟨hx,h⟩
      have hn : ¬ ∀ i ∈ S, r i ≠ x := fun t => h ⟨hx,t⟩
      push Not at hn
      obtain ⟨i,hi,he⟩ := hn
      exact ⟨i,⟨hi,he.symm ▸ hx⟩,he⟩
    rintro ⟨i,⟨hi,hx⟩,rfl⟩
    exact ⟨hx,fun t => t.2 i hi rfl⟩
  have h' := Finset.card_sdiff_add_card_eq_card (kept_sub r X S)
  rw [h,Finset.card_image_of_injOn (hin.mono (show (↑(S ∩ tracks r X) : Set I) ⊆ S from
    fun _ hi => (Finset.mem_inter.mp hi).1)),add_comm] at h'
  exact h'

omit [Fintype V] [Fintype W] [Fintype I] in
theorem Board.NoClash.inj (h : F.NoClash S) : Set.InjOn F.row ↑S :=
  fun i hi k hk he => h i hi k hk (.inl he)

end Papers.Paper02
