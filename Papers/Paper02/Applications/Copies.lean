module

public import Papers.Paper02.Fractional
public import Papers.Shared.GraphTheory.Packing

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}


open Papers.Shared.Draws

/-- Pull back a distribution along an adjacency-preserving map.
The map may identify vertices as long as they are nonadjacent. -/
theorem FractionalLE.pullback [Fintype V] [Fintype W] {H : SimpleGraph V} {G : SimpleGraph W}
    (h : FractionalLE G r) (hr : 0 < r) (f : V → W)
    (hf : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) : FractionalLE H r := by
  obtain ⟨p,hp,hx⟩ := (fractional_iff_law hr).mp h
  let pre := fun S : Finset W => Finset.univ.filter (fun x => f x ∈ S)
  refine (fractional_iff_law hr).mpr ⟨p.push pre,?_,?_⟩
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := Law.push_support hS
    intro x hu y hv _ ha
    have he := hf x y ha
    exact hp T hT (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 he.ne he
  intro x
  simpa [marginal,Law.push_prob,pre] using hx (f x)

theorem LocallyFractional.pullback [Fintype V] [Fintype W]
    {H : SimpleGraph V} {G : SimpleGraph W} (h : LocallyFractional G r)
    (hr : 0 < r) (f : V → W) (hf : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) :
    LocallyFractional H r := by
  intro x
  let g : H.neighborSet x → G.neighborSet (f x) := fun y => ⟨f y.val,hf _ _ y.property⟩
  exact (h (f x)).pullback hr g (fun y z => hf y.val z.val)

/-- One disjoint copy of H for each index. -/
def copies (J : Type) (H : SimpleGraph V) : SimpleGraph (J × V) where
  Adj x y := x.1 = y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

variable {J : Type} {H : SimpleGraph V}

theorem copies_degree [Fintype J] [Fintype V] [DecidableRel H.Adj]
    (x : J × V) : (copies J H).degree x = H.degree x.2 := by
  have he : (copies J H).neighborFinset x =
      (H.neighborFinset x.2).image (Prod.mk x.1) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_image]
    constructor
    · intro h
      exact ⟨y.2,(H.mem_neighborFinset ..).mpr h.2,Prod.ext h.1 rfl⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨rfl,(H.mem_neighborFinset ..).mp hv⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    SimpleGraph.card_neighborFinset_eq_degree]

theorem copies_maxDegree (J : Type) [Nonempty J] [Fintype J] [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : (copies J H).maxDegree = H.maxDegree := by
  refine le_antisymm ((copies J H).maxDegree_le_of_forall_degree_le _
    (fun x => (copies_degree x).le.trans (H.degree_le_maxDegree _))) ?_
  obtain ⟨j⟩ := ‹Nonempty J›
  exact H.maxDegree_le_of_forall_degree_le _ fun v =>
    (copies_degree (H := H) (j,v)).symm.le.trans ((copies J H).degree_le_maxDegree _)

theorem colorable_of_copies_pack (hs : 0 < s)
    (h : Packs (copies (Fin s) H) (copies (Fin s) (⊤ : SimpleGraph V))) :
    H.Colorable s := by
  obtain ⟨e,hp⟩ := h
  let i := (⟨0,hs⟩ : Fin s)
  refine ⟨SimpleGraph.Coloring.mk (fun v => (e (i,v)).1) ?_⟩
  intro x y ha he
  have hne : e (i,x) ≠ e (i,y) := e.injective.ne (fun h => ha.ne (congrArg Prod.snd h))
  exact hp (i,x) (i,y) ⟨rfl,ha⟩ ⟨he,fun h => hne (Prod.ext he h)⟩

end Papers.Paper02
