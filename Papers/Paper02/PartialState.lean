module

public import Papers.Paper02.LocalPacking

@[expose] public section

noncomputable section
namespace Papers.Paper02

open Papers.Shared
open scoped Classical

variable {V W : Type} {B : Arena V W} {X : Finset V} {U : Finset W}
  {r : ℝ} {w : V → W → ℝ} {j : ℕ}

/-- The five good-state conditions on a partial injection. Nothing is chosen
for a still unassigned vertex, and the available columns are the unused values. -/
structure PartialGood (B : Arena V W) (r : ℝ) (X : Finset V) (U : Finset W)
    (f : {x // x ∉ X} ↪ W) (w : V → W → ℝ) (j : ℕ) : Prop where
  packing : IsPartialPacking B.H B.G {x | x ∉ X} f
  available : ∀ u, u ∈ U ↔ ∀ y, f y ≠ u
  grid : ∀ x ∈ X, ∀ u ∈ U, OnGrid r (level r B.M) (w x u)
  compatible : ∀ x ∈ X, ∀ u ∈ U, 0 < discount r (level r B.M) (w x u) →
    ∀ y : {y // y ∉ X}, B.H.Adj x y.val → ¬ B.G.Adj u (f y)
  shape : B.shape X U j
  rows : Reserve B.H B.G X U w (discount r (level r B.M)) B.b B.n B.M j
  cols : Reserve B.G B.H U X (flip w) (discount r (level r B.M)) B.d B.n B.M j
  bound : fourth w X U B.n ≤ j*gamma B.M

/-- Forgetting the uncommitted part of a total equivalence is lossless. -/
theorem Good.toPartial {e : V ≃ W} {f : {x // x ∉ X} ↪ W}
    (h : Good B r ⟨X,U,e,w⟩ j) (he : ∀ x : {x // x ∉ X}, e x.val = f x) :
    PartialGood B r X U f w j := by
  have hp : Placed B.H B.G X U e := h.core.placed
  refine ⟨?_,?_,h.grid,?_,h.core.shape,h.rows,h.cols,h.core.bound⟩
  · intro x y a
    rw [← he x,← he y]
    exact hp.safe _ x.property _ y.property a
  · intro u
    constructor
    · intro hu y hy
      exact y.property ((hp.maps _).mpr ((he y).trans hy ▸ hu))
    intro hu
    by_contra hn
    let y : {x // x ∉ X} := ⟨e.symm u,mt (hp.maps_inv u).mp hn⟩
    exact hu y ((he y).symm.trans (e.apply_symm_apply u))
  intro x hx u hu a y hy
  rw [← he y]
  exact h.core.ready _ hx _ hu a _ y.property hy

variable [Fintype V] [Fintype W]

theorem partialGood_iff {f : {x // x ∉ X} ↪ W} (hc : Fintype.card V = Fintype.card W) :
    PartialGood B r X U f w j ↔
      ∃ e : V ≃ W, (∀ x : {x // x ∉ X}, e x.val = f x) ∧ Good B r ⟨X,U,e,w⟩ j := by
  refine ⟨fun h => ?_,fun ⟨_,he,h⟩ => h.toPartial he⟩
  obtain ⟨e,T,hp,he⟩ := placed_of_partial (H := B.H) (G := B.G) hc f h.packing
  have hU : ∀ x, x ∈ X ↔ e x ∈ U := by
    intro x
    rw [h.available]
    constructor
    · intro hx y hy
      exact y.property (e.injective ((he y).trans hy) ▸ hx)
    intro hh
    by_contra hn
    exact hh ⟨x,hn⟩ (he ⟨x,hn⟩).symm
  refine ⟨e,he,⟨⟨hU,hp.safe⟩,h.shape,?_,h.bound⟩,h.grid,h.rows,h.cols⟩
  intro x hx u hu a y hy hyx
  change ¬ B.G.Adj u (e y)
  rw [show e y = f ⟨y,hy⟩ from he ⟨y,hy⟩]
  exact h.compatible x hx u hu a ⟨y,hy⟩ hyx

/-- Lemma 3.1 with an actual partial map on both sides. -/
theorem partial_step {c : ℝ} (hc : 0 < c) (hc' : c ≤ packingConstant) (hr : 2 ≤ r)
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (he : Fintype.card V = Fintype.card W) (hn : 0 < Fintype.card V)
    (ho : H.maxDegree ≤ G.maxDegree) (hl : LocallyFractional H r ∨ LocallyFractional G r)
    (ha : (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree)
    (hh : (H.maxDegree:ℝ)*G.maxDegree ≤ c*Fintype.card V*L r H.maxDegree)
    (hj : j < last (scale H.maxDegree)) {f : {x // x ∉ X} ↪ W}
    (h : PartialGood (Arena.ofGraphs H G) r X U f w j) :
    ∃ Y ⊆ X, ∃ T ⊆ U, ∃ (g : {x // x ∉ Y} ↪ W) (w' : V → W → ℝ),
      (∀ x (hx : x ∉ X) (hy : x ∉ Y), g ⟨x,hy⟩ = f ⟨x,hx⟩) ∧
      PartialGood (Arena.ofGraphs H G) r Y T g w' (j+1) := by
  obtain ⟨e,hef,hs⟩ := (partialGood_iff he).mp h
  obtain ⟨t,ht,ht'⟩ := lemma31 c hc hc' r hr H G he hn ho hl ha hh j hj _ hs
  let g := (Function.Embedding.subtype (fun x => x ∉ t.X)).trans t.e.toEmbedding
  exact ⟨t.X,ht.1,t.U,ht.2.1,g,t.w,fun x hx _ => (ht.2.2 x hx).trans (hef ⟨x,hx⟩),
    ht'.toPartial (fun _ => rfl)⟩

/-- Lemma 3.2 with no completion supplied as input. -/
theorem partial_finish :
    ∃ D : ℕ, 0 < D ∧
      ∀ {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
        [DecidableRel H.Adj] [DecidableRel G.Adj],
        Fintype.card V = Fintype.card W →
        D ≤ H.maxDegree → H.maxDegree ≤ G.maxDegree →
        (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree →
        (H.maxDegree:ℝ)*G.maxDegree ≤ Real.log H.maxDegree * Fintype.card V →
        ∀ r : ℝ, 2 ≤ r → ∀ (X : Finset V) (U : Finset W)
          (f : {x // x ∉ X} ↪ W) (w : V → W → ℝ),
          PartialGood (Arena.ofGraphs H G) r X U f w (last (scale H.maxDegree)) →
          ∃ z : V ≃ W, (∀ x : {x // x ∉ X}, z x.val = f x) ∧ IsPacking H G z := by
  obtain ⟨D,hD,finish⟩ := lemma32
  refine ⟨D,hD,?_⟩
  intro V W _ _ H G _ _ he hd ho hl hu r hr X U f w h
  obtain ⟨e,hef,hs⟩ := (partialGood_iff he).mp h
  obtain ⟨z,hz,hp⟩ := finish H G he hd ho hl hu r hr _ hs
  exact ⟨z,fun x => (hz x.val x.property).trans (hef x),hp⟩

end Papers.Paper02
