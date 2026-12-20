module

public import Papers.Shared.Probability.UniformBijections

@[expose] public section

noncomputable section

namespace Papers.Shared

open scoped Classical

open MeasureTheory

variable {α β : Type*} {S : Finset α} {p q : α → Prop} {x y : ℝ}

/-- Real count of realizations. Predicates need not have a chosen decision procedure. -/
def selections (S : Finset α) (p : α → Prop) := S.filter p

def tally (S : Finset α) (p : α → Prop) : ℝ := (selections S p).card

def freq (S : Finset α) (p : α → Prop) := tally S p / S.card

theorem mem_selections {a : α} : a ∈ selections S p ↔ a ∈ S ∧ p a :=
  Finset.mem_filter

theorem freq_eq_law (S : Finset α) (p : α → Prop) :
    freq S p = (Listed.law ↥S).real {i | p i.val} := by
  have he : Fintype.card {i : ↥S // p i.val} = (S.filter p).card := by
    let e : {i : ↥S // p i.val} ≃ ↥(S.filter p) :=
      ⟨fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨i.val.property,i.property⟩⟩,
       fun i => ⟨⟨i.val,(Finset.mem_filter.mp i.property).1⟩,
          (Finset.mem_filter.mp i.property).2⟩,
       fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)
  rw [Listed.law_real,Fintype.card_coe]
  exact congrArg (fun n : ℕ => (n:ℝ) / S.card) he.symm

theorem tally_mono (h : ∀ a ∈ S, p a → q a) : tally S p ≤ tally S q :=
  Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right S h))

theorem tally_subset {T : Finset α} (h : S ⊆ T) (p : α → Prop) : tally S p ≤ tally T p :=
  Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter p h))

theorem tally_or (hp : tally S p ≤ x) (hq : tally S q ≤ y) :
    tally S (fun a => p a ∨ q a) ≤ x + y := by
  apply le_trans _ (add_le_add hp hq)
  unfold tally
  have he : selections S (fun a => p a ∨ q a) = selections S p ∪ selections S q := by
    ext a
    simp only [selections,Finset.mem_filter,Finset.mem_union,and_or_left]
  rw [he, ← Nat.cast_add]
  exact Nat.cast_le.mpr (Finset.card_union_le _ _)

theorem tally_exists (U : Finset β) (f : β → α → Prop) :
    tally S (fun a => ∃ b ∈ U, f b a) ≤ ∑ b ∈ U, tally S (f b) := by
  have hh : (selections S fun a => ∃ b ∈ U, f b a) ⊆ U.biUnion (fun b => selections S (f b)) := by
    intro a ha
    obtain ⟨ha,b,hb,h⟩ := mem_selections.mp ha
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨ha,h⟩⟩
  unfold tally
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.card_le_card hh).trans Finset.card_biUnion_le)

theorem tally_fibers (U : Finset β) (g : α → β) (hg : ∀ a ∈ S, p a → g a ∈ U)
    (h : ∀ b ∈ U, tally S (fun a => p a ∧ g a = b) ≤ x) :
    tally S p ≤ U.card * x := by
  have he := tally_exists (S := S) U (fun b a => p a ∧ g a = b)
  apply (tally_mono (p := p) (q := fun a => ∃ b ∈ U, p a ∧ g a = b)
    (fun a ha hp => ⟨g a,hg a ha hp,hp,rfl⟩)).trans
  apply he.trans
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := U) (g := fun _ => x) h

theorem tally_injection (U : Finset β) (g : α → β)
    (hg : ∀ a ∈ S, p a → g a ∈ U)
    (hi : ∀ a ∈ S, p a → ∀ b ∈ S, p b → g a = g b → a = b) :
    tally S p ≤ (U.card : ℝ) := by
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · exact fun a ha => hg a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  · intro a ha b hb
    exact hi a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2

theorem freq_mono (h : ∀ a ∈ S, p a → q a) : freq S p ≤ freq S q :=
  div_le_div_of_nonneg_right (tally_mono h) (Nat.cast_nonneg _)

theorem freq_or (hp : freq S p ≤ x) (hq : freq S q ≤ y) :
    freq S (fun a => p a ∨ q a) ≤ x + y := by
  apply le_trans _ (add_le_add hp hq)
  unfold freq
  rw [← add_div]
  exact div_le_div_of_nonneg_right (tally_or le_rfl le_rfl) (Nat.cast_nonneg _)

theorem freq_exists (U : Finset β) (f : β → α → Prop) :
    freq S (fun a => ∃ b ∈ U, f b a) ≤ ∑ b ∈ U, freq S (f b) := by
  unfold freq
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (tally_exists _ _) (Nat.cast_nonneg _)

theorem freq_nonneg (S : Finset α) (p : α → Prop) : 0 ≤ freq S p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem freq_mem_le [DecidableEq β] (S : Finset α) (g : α → β) (U W : Finset β)
    (hg : ∀ a ∈ S, g a ∈ W) (h : ∀ y, freq S (fun a => g a = y) ≤ x) :
    freq S (fun a => g a ∈ U) ≤ ((U ∩ W).card : ℝ) * x := by
  apply le_trans _ ((freq_exists (S := S) (U ∩ W) (fun b a => g a = b)).trans
    (Finset.sum_le_sum (g := fun _ => x) (fun b _ => h b)) |>.trans_eq ?_)
  · exact freq_mono (fun a ha hU => ⟨g a,Finset.mem_inter.mpr ⟨hU,hg a ha⟩,rfl⟩)
  rw [Finset.sum_const,nsmul_eq_mul]

theorem sum_freq_exists {ι : Type*} [Fintype ι] (S : ι → Finset α)
    (U : Finset β) (f : β → ι → α → Prop)
    (h : ∀ b ∈ U, ∑ i, freq (S i) (f b i) ≤ x) :
    (∑ i, freq (S i) (fun a => ∃ b ∈ U, f b i a)) ≤ U.card * x := by
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => freq_exists (S := S i) U (fun b => f b i))).trans
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

end Papers.Shared
