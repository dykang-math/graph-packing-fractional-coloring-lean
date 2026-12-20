module

public import Papers.Paper02.Shared.LocalChange
public import Papers.Paper02.Shared.Deviation
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Papers.Paper02.Trials

open scoped Classical
open Papers.Shared.Draws Papers.Shared.PermutationStats

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
  (p : ∀ i, Law (A i)) {S T : Finset I} {i : I}
  {f g : (∀ i, A i) → ℝ}

variable {K : Type*} {B δ : ℝ} {D : Finset K}

theorem product_abs {u : K → ℝ} (h : ∀ k ∈ D, |u k| ≤ B) :
    |∏ k ∈ D, u k| ≤ B^D.card := by
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) h).trans_eq (Finset.prod_const B)

theorem product_diff {u v : K → ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hu : ∀ k ∈ D, |u k| ≤ B) (hv : ∀ k ∈ D, |v k| ≤ B)
    (hd : ∀ k ∈ D, |u k-v k| ≤ 2*B*δ) :
    |(∏ k ∈ D, u k) - ∏ k ∈ D, v k| ≤ D.card*2*B^D.card*δ := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert k D hk ih =>
    have hi : D ⊆ insert k D := Finset.subset_insert _ _
    have hu' := fun i h => hu i (hi h)
    have hv' := fun i h => hv i (hi h)
    have hh := ih hu' hv' (fun i h => hd i (hi h))
    have ha := product_abs hu'
    have h₁ := mul_le_mul (hd k (Finset.mem_insert_self _ _)) ha (abs_nonneg _)
      (by positivity)
    have h₂ := mul_le_mul (hv k (Finset.mem_insert_self _ _)) hh (abs_nonneg _) hB
    rw [Finset.prod_insert hk,Finset.prod_insert hk,Finset.card_insert_of_notMem hk,
      Nat.cast_add,Nat.cast_one,pow_succ]
    set a := ∏ i ∈ D, u i
    set b := ∏ i ∈ D, v i
    rw [show u k*a-v k*b = (u k-v k)*a + v k*(a-b) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add h₁ h₂).trans_eq (by ring)

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem reads_prod {R : K → Finset I} {F : K → (∀ i, A i) → ℝ}
    (hr : ∀ k ∈ D, Reads (R k) (F k)) :
    Reads (D.biUnion R) (fun x => ∏ k ∈ D, F k x) := by
  intro x y h
  exact Finset.prod_congr rfl fun k hk => hr k hk _ _ fun i hi =>
    h i (Finset.mem_biUnion.mpr ⟨k,hk,hi⟩)

theorem independent_prod {R : K → Finset I} {F : K → (∀ i, A i) → ℝ}
    (hr : ∀ k ∈ D, Reads (R k) (F k))
    (hs : ∀ k ∈ D, ∀ l ∈ D, k ≠ l → Disjoint (R k) (R l)) :
    (joint p).avg (fun x => ∏ k ∈ D, F k x) = ∏ k ∈ D, (joint p).avg (F k) := by
  induction D using Finset.induction_on with
  | empty => simp [Law.avg_const]
  | @insert k D hk ih =>
    have hi : D ⊆ insert k D := Finset.subset_insert _ _
    have hr' := fun j hj => hr j (hi hj)
    have hd : Disjoint (R k) (D.biUnion R) := by
      apply Finset.disjoint_left.mpr
      intro i hik hh
      obtain ⟨l,hl,hil⟩ := Finset.mem_biUnion.mp hh
      exact Finset.disjoint_left.mp
        (hs k (Finset.mem_insert_self _ _) l (hi hl) (fun he => hk (he.symm ▸ hl))) hik hil
    simp only [Finset.prod_insert hk]
    rw [Reads.independent p (hr k (Finset.mem_insert_self _ _)) (reads_prod hr') hd,
      ih hr' (fun a ha b hb => hs a (hi ha) b (hi hb))]

theorem freeze_cost (off : ∀ i, A i) (S : Finset I) (hB : 0 ≤ B)
    (hf : ∀ w, |f w| ≤ B) :
    |(joint p).avg f - (joint p).avg (fun w => f (fill S off w))| ≤
      2*B*∑ i ∈ S, active p off i := by
  let act := fun i (w : ∀ j, A j) => w i ≠ off i
  let fail := fun w => ∃ i ∈ S, act i w
  have h : (joint p).prob fail ≤ ∑ i ∈ S, active p off i :=
    ((joint p).prob_exists S act).trans_eq (Finset.sum_congr rfl fun i _ =>
      coordinate_prob p i (· ≠ off i))
  apply (abs_diff _ _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*B))
  rw [Law.prob,← Law.avg_mul]
  apply Law.avg_mono
  intro w _
  by_cases hw : fail w
  · rw [flag,ite_eq_left hw,mul_one,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf w) (hf _))
  have he : fill S off w = w := by
    funext i
    by_cases hi : i ∈ S
    · rw [fill,ite_eq_left hi]
      exact Eq.symm (Classical.byContradiction fun hn => hw ⟨i,hi,hn⟩)
    simp [fill,hi]
  simp [he,flag,hw]

/-- Freeze the trials shared by distinct factor indices. Factor values may coincide. -/
theorem shared_freeze (off : ∀ i, A i) {R : K → Finset I} {F : K → (∀ i, A i) → ℝ}
    (hr : ∀ k ∈ D, Reads (R k) (F k))
    (hs : ∀ k ∈ D, ∀ l ∈ D, k ≠ l → Disjoint (R k \ S) (R l \ S))
    (hB : 0 ≤ B) (hb : ∀ k ∈ D, ∀ w, |F k w| ≤ B) :
    |(joint p).avg (fun w => ∏ k ∈ D, F k w) - ∏ k ∈ D, (joint p).avg (F k)| ≤
      (2+2*(D.card:ℝ))*B^D.card*(∑ i ∈ S, active p off i) := by
  let V := fun k w => F k (fill S off w)
  have hv (k) (hk : k ∈ D) : Reads (R k \ S) (V k) := (hr k hk).freeze _ _
  have he := independent_prod p (R := fun k => R k \ S) hv hs
  have hδ : 0 ≤ ∑ i ∈ S, active p off i :=
    Finset.sum_nonneg fun j _ => (p j).prob_nonneg _
  have hu := freeze_cost p off S (f := fun w => ∏ k ∈ D, F k w) (pow_nonneg hB D.card)
    (fun w => product_abs (fun k hk => hb k hk w))
  have hz := product_diff (D := D) (u := fun k => (joint p).avg (F k))
    (v := fun k => (joint p).avg (V k)) hB hδ
    (fun k hk => avg_abs_le _ fun w _ => hb k hk w)
    (fun k hk => avg_abs_le _ fun _ _ => hb k hk _)
    (fun k hk => freeze_cost p off S hB (hb k hk))
  apply (abs_sub_le _ ((joint p).avg (fun w => ∏ k ∈ D, V k w)) _).trans
  rw [← he,abs_sub_comm] at hz
  exact (add_le_add hu hz).trans_eq (by ring)

end Papers.Paper02.Trials
