module

public import Papers.Paper02.ScoreTransfer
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


/-- Both orientations of every edge, with no diagonal. -/
def pairs (G : SimpleGraph W) (U : Finset W) :=
  (U ×ˢ U).filter (fun e => G.Adj e.1 e.2)

omit [Fintype W] in
@[simp] theorem mem_pairs {e : W × W} :
    e ∈ pairs G U ↔ (e.1 ∈ U ∧ e.2 ∈ U) ∧ G.Adj e.1 e.2 := by simp [pairs]

omit [Fintype W] in
theorem pairs_card (hd : Deg G U b) : ((pairs G U).card:ℝ) ≤ U.card*b := by
  have he : pairs G U ⊆ U.biUnion (fun u => {u} ×ˢ nb G U u) := by
    intro e he
    obtain ⟨⟨hu,hv⟩,ha⟩ := mem_pairs.mp he
    exact Finset.mem_biUnion.mpr ⟨e.1,hu,Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _,mem_nb.mpr ⟨hv,ha⟩⟩⟩
  apply (Nat.cast_le.mpr ((Finset.card_le_card he).trans Finset.card_biUnion_le)).trans
  simp only [Finset.card_product,Finset.card_singleton,one_mul,Nat.cast_sum]
  simpa using Finset.sum_le_sum hd

omit [Fintype W] in
theorem pairs_at (hd : Deg G U b) (hu : u ∈ U) :
    (((pairs G U).filter fun e => u ∈ ({e.1,e.2} : Finset W)).card:ℝ) ≤ 2*b := by
  have he : (pairs G U).filter (fun e => u ∈ ({e.1,e.2} : Finset W)) ⊆
      ({u} ×ˢ nb G U u) ∪ (nb G U u ×ˢ {u}) := by
    intro e hh
    obtain ⟨he,hs⟩ := Finset.mem_filter.mp hh
    obtain ⟨⟨ha,hb⟩,hc⟩ := mem_pairs.mp he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _,mem_nb.mpr ⟨hb,hc⟩⟩)
    exact Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨mem_nb.mpr ⟨ha,hc.symm⟩,Finset.mem_singleton_self _⟩)
  apply (Nat.cast_le.mpr ((Finset.card_le_card he).trans (Finset.card_union_le _ _))).trans
  simp only [Finset.card_product,Finset.card_singleton,one_mul,mul_one,Nat.cast_add,two_mul]
  exact add_le_add (hd _ hu) (hd _ hu)

def line (U : Finset W) (w : V → W → ℝ) (Φ : ℝ → ℝ) (n : ℝ) (x : V) :=
  (∑ u ∈ U, Φ (w x u))/n

def edge (G : SimpleGraph W) (U : Finset W) (w : V → W → ℝ) (b n : ℝ) (x y : V) :=
  (∑ e ∈ pairs G U, w x e.1 * w y e.2)/(b*n)

variable {Ω : Type}

def scanLine (U : Finset W) (hat : Ω → V → W → ℝ) (Φ : ℝ → ℝ)
    (M n : ℝ) (x : V) : Score W Ω W where
  keys := U
  arity := 1
  slots u := {u}
  term u ω := Φ (hat ω x u)/n
  cap := M/n

def scanEdge (G : SimpleGraph W) (U : Finset W) (hat : Ω → V → W → ℝ)
    (M b n : ℝ) (x y : V) : Score W Ω (W × W) where
  keys := pairs G U
  arity := 2
  slots e := {e.1,e.2}
  term e ω := hat ω x e.1 * hat ω y e.2 / (b*n)
  cap := M^2/(b*n)

omit [Fintype V] [Fintype W] in
theorem scanLine_total {hat : Ω → V → W → ℝ} (ω : Ω) :
    (scanLine U hat Φ M n x).total ω = line U (hat ω) Φ n x := by
  simp only [Score.total,scanLine,line,div_eq_mul_inv,Finset.sum_mul]

omit [Fintype V] [Fintype W] in
theorem scanEdge_total {hat : Ω → V → W → ℝ} (ω : Ω) :
    (scanEdge G U hat M b n x y).total ω = edge G U (hat ω) b n x y := by
  simp only [Score.total,scanEdge,edge,div_eq_mul_inv,Finset.sum_mul]

omit [Fintype W] in
theorem slot_kept (P : Draw A) (r : I → W) (ω) :
    P.silent (tracks r U) ω ↔ ∀ z ∈ U, ∀ i ∈ P.chosen ω, r i ≠ z := by
  constructor
  · rintro h _ hz i hi rfl
    exact h i (mem_tracks.mpr hz) (Draw.mem_chosen.mp hi)
  intro h i hi t
  exact h _ (mem_tracks.mp hi) i (Draw.mem_chosen.mpr t) rfl

omit [Fintype V] [Fintype W] in
theorem scanLine_post (P : Draw A) (r : I → W) (ω) :
    (scanLine U hat Φ M n x).post P r ∅ ω = line (kept r U (P.chosen ω)) (hat ω) Φ n x := by
  simp only [Score.post,Score.masked,scanLine,line,kept,Finset.sdiff_empty,slot_kept,
    Finset.mem_singleton,forall_eq,Finset.sum_filter,flag,div_eq_mul_inv,Finset.sum_mul,ite_mul,
    mul_ite,mul_one,mul_zero,zero_mul]

omit [Fintype V] [Fintype W] in
theorem scanEdge_post (P : Draw A) (r : I → W) (ω) :
    (scanEdge G U hat M b n x y).post P r ∅ ω =
      edge G (kept r U (P.chosen ω)) (hat ω) b n x y := by
  have e : pairs G (kept r U (P.chosen ω)) =
      (pairs G U).filter (fun e => P.silent (tracks r ({e.1,e.2} : Finset W)) ω) := by
    ext z
    simp only [Finset.mem_filter,mem_pairs,mem_kept,slot_kept,Finset.forall_mem_insert,
      Finset.mem_singleton,forall_eq]
    tauto
  simp only [Score.post,Score.masked,scanEdge,edge,e,Finset.sum_filter,Finset.sdiff_empty,
    flag,div_eq_mul_inv,Finset.sum_mul,ite_mul,mul_ite,mul_one,mul_zero,zero_mul]

end Papers.Paper02
