module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def restricted (l : X → Finset Y) : Finset X :=
  Finset.univ.filter fun x => l x ≠ Finset.univ

abbrev Allowed (l : X → Finset Y) := {e : X ≃ Y // ∀ x, e x ∈ l x}

theorem mem_restricted {l : X → Finset Y} (x : X) :
    x ∈ restricted l ↔ l x ≠ Finset.univ := by
  simp [restricted]

theorem hall_lists (l : X → Finset Y) (hc : Fintype.card X = Fintype.card Y)
    (hr : ∀ x, (restricted l).card < (l x).card) (s : Finset X) :
    s.card ≤ (s.biUnion l).card := by
  by_cases hs : s ⊆ restricted l
  · rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    exact (Finset.card_le_card hs).trans ((hr x).le.trans
      (Finset.card_le_card (Finset.subset_biUnion_of_mem l hx)))
  obtain ⟨x, hx, hxr⟩ := Finset.not_subset.mp hs
  have h := Finset.subset_biUnion_of_mem l hx
  rw [not_iff_not.mpr (mem_restricted x), not_not] at hxr
  rw [hxr] at h
  exact (Finset.card_le_univ s).trans (by rw [hc, ← Finset.card_univ]; exact Finset.card_le_card h)

theorem allowed_nonempty (l : X → Finset Y) (hc : Fintype.card X = Fintype.card Y)
    (hr : ∀ x, (restricted l).card < (l x).card) : Nonempty (Allowed l) := by
  obtain ⟨f, hf, hl⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' l).mp
    (hall_lists l hc hr)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hc⟩), hl⟩

theorem restricted_full (X Y : Type*) [Fintype X] [Fintype Y] :
    restricted (fun _ : X => (Finset.univ : Finset Y)) = ∅ := by
  simp [restricted]

end

variable {J : Type*} {P V : J → Type*}

/-- Independent components may have different position and value types. -/
abbrev Sample (L : ∀ a, P a → Finset (V a)) := ∀ a, Allowed (L a)

variable [∀ a, Fintype (P a)] [∀ a, Fintype (V a)]

theorem sample_nonempty (L : ∀ a, P a → Finset (V a))
    (hc : ∀ a, Fintype.card (P a) = Fintype.card (V a))
    (hr : ∀ a x, (restricted (L a)).card < (L a x).card) : Nonempty (Sample L) :=
  ⟨fun a => Classical.choice (allowed_nonempty (L a) (hc a) (hr a))⟩

end Papers.Shared.Listed
