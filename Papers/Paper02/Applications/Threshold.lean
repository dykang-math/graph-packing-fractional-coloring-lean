module

public import Papers.Paper02.Statements
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}


/-- Spanning subgraph containment, invariant under relabeling. -/
def ContainsCopy (F : SimpleGraph W) (H : SimpleGraph V) :=
  ∃ e : V ≃ W, ∀ x y, H.Adj x y → F.Adj (e x) (e y)

theorem containsCopy_iff (F : SimpleGraph W) (H : SimpleGraph V) :
    ContainsCopy F H ↔ Packs H Fᶜ := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e,fun x y h h' => ((F.compl_adj ..).mp h').2 (he x y h)⟩
  rintro ⟨e,he⟩
  refine ⟨e,fun x y h => ?_⟩
  by_contra hf
  exact he _ _ h ((F.compl_adj ..).mpr ⟨e.injective.ne h.ne,hf⟩)

theorem minimum_complement [Fintype V] [Nonempty V] (F : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel Fᶜ.Adj] :
    F.minDegree + Fᶜ.maxDegree + 1 = Fintype.card V := by
  obtain ⟨x,hx⟩ := F.exists_minimal_degree_vertex
  obtain ⟨y,hy⟩ := Fᶜ.exists_maximal_degree_vertex
  have ha := Fᶜ.degree_le_maxDegree x
  have hb := F.minDegree_le_degree y
  have hc := F.degree_lt_card_verts x
  rw [F.degree_compl] at ha hy
  omega

abbrev Family := ∀ {V : Type} [Fintype V], SimpleGraph V → Prop

/-- All n-vertex graphs of minimum degree at least k contain every
member of the family with maximum degree at most d. -/
def UniversalAt (n d : ℕ) (C : Family) (k : ℕ) :=
  ∀ (V W : Type) [Fintype V] [Fintype W], Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      H.maxDegree ≤ d → C H → k ≤ F.minDegree → ContainsCopy F H

def threshold (n d : ℕ) (C : Family) := sInf {k | UniversalAt n d C k}

def gap (n d : ℕ) (C : Family) : ℝ := (n:ℝ) - threshold n d C

variable {C : Family} {R : ℝ}

theorem threshold_isLeast (hn : 0 < n) (d : ℕ) (C : Family) :
    IsLeast {k | UniversalAt n d C k} (threshold n d C) := by
  have hex : UniversalAt n d C n := by
    intro V W _ _ hv hw H F _ _ hd hc h
    let _ : Nonempty W := Fintype.card_pos_iff.mp (hw.symm ▸ hn)
    exact False.elim ((F.minDegree_le_maxDegree.trans_lt
      (F.maxDegree_lt_card_verts.trans_eq hw)).not_ge h)
  exact ⟨Nat.sInf_mem ⟨n,hex⟩,fun _ h => Nat.sInf_le h⟩

/-- Round a sufficient real upper bound on the complement degree down. -/
theorem gap_lower (hn : 0 < n) (hR : 0 ≤ R) (hRn : R ≤ n)
    (hpack : ∀ (V W : Type) [Fintype V] [Fintype W],
      Fintype.card V = n → Fintype.card W = n →
      ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
        H.maxDegree ≤ d → C H → (G.maxDegree:ℝ) ≤ R → Packs H G) :
    R ≤ gap n d C := by
  let k := n - 1 - ⌊R⌋₊
  have hk : UniversalAt n d C k := by
    intro V W _ _ hv hw H F _ _ hd hc h
    let _ : Nonempty W := Fintype.card_pos_iff.mp (hw.symm ▸ hn)
    have hcom := minimum_complement F
    have hu : Fᶜ.maxDegree ≤ ⌊R⌋₊ := by unfold k at h; omega
    exact (containsCopy_iff F H).mpr (hpack V W hv hw H Fᶜ hd hc
      ((Nat.cast_le.mpr hu).trans (Nat.floor_le hR)))
  have ht : threshold n d C ≤ k := (threshold_isLeast hn d C).2 hk
  unfold gap
  by_cases h : ⌊R⌋₊ < n
  · have hu : (threshold n d C:ℝ) + ⌊R⌋₊ + 1 ≤ n := by
      exact_mod_cast (show threshold n d C + ⌊R⌋₊ + 1 ≤ n by unfold k at ht; omega)
    linarith only [hu,Nat.lt_floor_add_one R]
  have hz : threshold n d C = 0 := by unfold k at ht; omega
  simpa [hz] using hRn

/-- A single obstruction forces the gap down to its complement degree. -/
theorem gap_upper (hn : 0 < n) [Fintype V] [Fintype W]
    (hv : Fintype.card V = n) (hw : Fintype.card W = n)
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hd : H.maxDegree ≤ d) (hc : C H) (h : ¬Packs H G) : gap n d C ≤ G.maxDegree := by
  let _ : Nonempty W := Fintype.card_pos_iff.mp (hw.symm ▸ hn)
  have he : Gᶜ.minDegree + G.maxDegree + 1 = n := by
    simpa [hw] using minimum_complement Gᶜ
  have hu : UniversalAt n d C (threshold n d C) := (threshold_isLeast hn d C).1
  have hl : Gᶜ.minDegree < threshold n d C := by
    by_contra! hk
    apply h
    simpa using (containsCopy_iff Gᶜ H).mp (hu V W hv hw H Gᶜ hd hc hk)
  rw [gap,sub_le_iff_le_add]
  exact_mod_cast (show n ≤ G.maxDegree + threshold n d C by omega)

end Papers.Paper02
