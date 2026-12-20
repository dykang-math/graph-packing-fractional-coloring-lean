module

public import Papers.Paper02.Statements
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


variable {G H : SimpleGraph V} {C : V → Fin t}

def nbr [Fintype V] (G : SimpleGraph V) (x : V) := Finset.univ.filter (G.Adj x)

@[simp] theorem mem_nbr [Fintype V] {x y : V} : y ∈ nbr G x ↔ G.Adj x y := by
  simp [nbr]

theorem max_exact [Fintype V] (G : SimpleGraph V) (h : ∀ x, (nbr G x).card ≤ d)
    {x : V} (e : (nbr G x).card = d) : G.maxDegree = d := by
  have eq (y : V) : (nbr G y).card = G.degree y := by
    rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
    rfl
  exact (G.maxDegree_le_of_forall_degree_le _ (fun y => (eq y).symm.le.trans (h y))).antisymm
    (e.symm.le.trans ((eq x).le.trans (G.degree_le_maxDegree x)))

def starPlus (G : SimpleGraph V) (x : V) (T : Finset V) (hx : x ∉ T) : SimpleGraph V where
  Adj y z := G.Adj y z ∨ y = x ∧ z ∈ T ∨ z = x ∧ y ∈ T
  symm := ⟨fun y z h => by
    rcases h with h|h|h
    · exact .inl h.symm
    · exact .inr (.inr h)
    · exact .inr (.inl h)⟩
  loopless := ⟨fun y h => by
    rcases h with h|⟨rfl,h⟩|⟨rfl,h⟩
    · exact h.ne rfl
    · exact hx h
    · exact hx h⟩

def classOf [Fintype V] {T : Type} (A : V → T) (c : T) := Finset.univ.filter (fun x => A x = c)

@[simp] theorem mem_classOf [Fintype V] {T : Type} {A : V → T} {c : T} {x : V} :
    x ∈ classOf A c ↔ A x = c := by simp [classOf]

theorem small_class [Fintype V] [Nonempty V] {T : Type} {A : V → T}
    (hn : ∀ c, (classOf A c).card < Fintype.card V) :
    ∃ x, 2 * (classOf A (A x)).card ≤ Fintype.card V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y,hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (classOf A (A x)).card < Finset.univ.card by simpa using hn (A x))
  have hd : Disjoint (classOf A (A x)) (classOf A (A y)) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    exact hy.2 (mem_classOf.mpr ((mem_classOf.mp ht).symm.trans (mem_classOf.mp hz)))
  have hs := Finset.card_le_univ (classOf A (A x) ∪ classOf A (A y))
  rw [Finset.card_union_of_disjoint hd] at hs
  by_cases h : 2*(classOf A (A x)).card ≤ Fintype.card V
  · exact ⟨x,h⟩
  exact ⟨y,by omega⟩

/-- Saturate one color class representative without losing the old edges. -/
theorem saturate [Fintype V] [Nonempty V] (G : SimpleGraph V) (C : V → Fin t)
    (hd : 2*d ≤ Fintype.card V) (hg : ∀ x, (nbr G x).card < d)
    (hc : ∀ x y, G.Adj x y → C x ≠ C y)
    (hn : ∀ c, (classOf C c).card < Fintype.card V) :
    ∃ J : SimpleGraph V, G ≤ J ∧ J.maxDegree = d ∧ J.Colorable t := by
  obtain ⟨x,hx⟩ := small_class hn
  let L := Finset.univ \ classOf C (C x)
  have hl : d ≤ L.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (classOf C (C x)))
    rw [Finset.card_univ] at h
    unfold L
    omega
  have sub : nbr G x ⊆ L := by
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
      hc x y (mem_nbr.mp hy) (mem_classOf.mp h).symm⟩
  obtain ⟨T,hT,hL,hsize⟩ := Finset.exists_subsuperset_card_eq sub (hg x).le hl
  have diff (y) (hy : y ∈ T) : C y ≠ C x :=
    fun e => (Finset.mem_sdiff.mp (hL hy)).2 (mem_classOf.mpr e)
  have h0 : x ∉ T := fun h => diff _ h rfl
  let J := starPlus G x T h0
  have e : nbr J x = T := by
    ext y
    rw [mem_nbr]
    change G.Adj x y ∨ x = x ∧ y ∈ T ∨ y = x ∧ x ∈ T ↔ y ∈ T
    exact ⟨fun h => h.elim (fun a => hT (mem_nbr.mpr a))
      (fun h => h.elim And.right (fun a => (h0 a.2).elim)),fun h => .inr (.inl ⟨rfl,h⟩)⟩
  refine ⟨J,fun _ _ h => .inl h,max_exact J ?_ (e ▸ hsize),⟨SimpleGraph.Coloring.mk C ?_⟩⟩
  · intro y
    by_cases a : y = x
    · simpa [a,e] using hsize.le
    have hs : nbr J y ⊆ insert x (nbr G y) := by
      intro z hz
      rw [mem_nbr] at hz
      rcases hz with hz|hz|hz
      · exact Finset.mem_insert_of_mem (mem_nbr.mpr hz)
      · exact (a hz.1).elim
      · exact Finset.mem_insert.mpr (.inl hz.1)
    exact (Finset.card_le_card hs).trans
      ((Finset.card_insert_le ..).trans (hg y))
  intro y z h
  rcases h with h|⟨rfl,h⟩|⟨rfl,h⟩
  · exact hc _ _ h
  · exact (diff _ h).symm
  · exact diff _ h

theorem raise_both {A D : Fin n → Fin t} {H G : SimpleGraph (Fin n)} (hn : 0 < n)
    (hd : 2*d ≤ n) (hb : 2*b ≤ n) (hr : (t:ℝ) ≤ r)
    (hh : ∀ x, (nbr H x).card < d) (hg : ∀ x, (nbr G x).card < b)
    (ha : ∀ x y, H.Adj x y → A x ≠ A y) (hc : ∀ x y, G.Adj x y → D x ≠ D y)
    (hs : ∀ c, (classOf A c).card < n) (ht : ∀ c, (classOf D c).card < n)
    (hp : ¬Packs H G) : Counterexample n d b r := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨H',hle,he,hcol⟩ := saturate H A (by simpa) hh ha (by simpa)
  obtain ⟨G',gle,ge,gcol⟩ := saturate G D (by simpa) hg hc (by simpa)
  have hf := Nat.le_floor hr
  refine ⟨H',G',he,ge,hcol.mono hf,gcol.mono hf,?_⟩
  rintro ⟨e,h⟩
  exact hp ⟨e,fun x y a c => h x y (hle a) (gle c)⟩

theorem reverse (h : Counterexample n d b r) : Counterexample n b d r := by
  obtain ⟨H,G,hh,hg,ha,hc,hp⟩ := h
  exact ⟨G,H,hg,hh,hc,ha,fun h => hp h.symm⟩

end Papers.Paper02.Sharp
