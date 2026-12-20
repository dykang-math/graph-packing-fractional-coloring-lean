module

public import Papers.Paper02.Sharp.Completion

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t s : ℕ} {r c : ℝ}


open Sharp

/-- Any t-clique cover on one side obstructs a clique of size t+1 on the other. -/
theorem clique_obstruction {H : SimpleGraph V} {G : SimpleGraph W}
    (group : V → Fin t) (p : Fin (t+1) → W)
    (hc : ∀ x y, x ≠ y → group x = group y → H.Adj x y)
    (hp : ∀ i j, i ≠ j → G.Adj (p i) (p j)) : ¬Packs H G := by
  intro h
  obtain ⟨e,he⟩ := h.symm
  have hinj : Function.Injective (fun i => group (e (p i))) := by
    intro i j hs
    by_contra hn
    have ha := hp i j hn
    exact he _ _ ha (hc _ _ (e.injective.ne ha.ne) hs)
  have := Fintype.card_le_of_injective _ hinj
  simp at this

/-- The first t+1 vertices form a clique, and all other vertices are isolated. -/
def headClique (n t : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x.val ≤ t ∧ y.val ≤ t
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem headClique_degree (ht : t < n) : (headClique n t).maxDegree = t := by
  let a := (⟨t,ht⟩ : Fin n)
  have hs (x : Fin n) (hx : x.val ≤ t) : (nbr (headClique n t) x).card = t := by
    have hm : x ∈ Finset.Iic a := Finset.mem_Iic.mpr hx
    have he : nbr (headClique n t) x = (Finset.Iic a).erase x := by
      ext y
      rw [mem_nbr,Finset.mem_erase,Finset.mem_Iic]
      exact ⟨fun h => ⟨Ne.symm h.1,h.2.2⟩,fun h => ⟨Ne.symm h.1,hx,h.2⟩⟩
    rw [he,Finset.card_erase_of_mem hm,Fin.card_Iic,Nat.add_sub_cancel]
  refine max_exact _ ?_ (hs a le_rfl)
  intro x
  by_cases h : x.val ≤ t
  · exact (hs x h).le
  have hz : nbr (headClique n t) x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun y hy => h (mem_nbr.mp hy).2.1
  simp [hz]

/-- Consecutive cliques of order d+1, with the final group possibly smaller. -/
def blocks (n d : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x.val/(d+1) = y.val/(d+1)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def withinBlock (d : ℕ) (x : Fin n) : Fin (d+1) :=
  ⟨x.val%(d+1), Nat.mod_lt _ (by omega)⟩

theorem block_key {x y : Fin n} (hg : x.val/(d+1) = y.val/(d+1))
    (hm : withinBlock d x = withinBlock d y) : x = y := by
  have hh := Nat.div_add_mod x.val (d+1)
  rw [hg,show x.val%(d+1) = y.val%(d+1) from congrArg Fin.val hm] at hh
  exact Fin.ext (hh.symm.trans (Nat.div_add_mod _ _))

theorem block_bandwidth {x y : Fin n} (h : (blocks n d).Adj x y) :
    x.val ≤ y.val+d ∧ y.val ≤ x.val+d := by
  have hx := Nat.div_add_mod x.val (d+1)
  rw [h.2] at hx
  have hy := Nat.div_add_mod y.val (d+1)
  have hx' := Nat.mod_lt x.val (by omega : 0 < d+1)
  have hy' := Nat.mod_lt y.val (by omega : 0 < d+1)
  omega

theorem blocks_degree (hd : d < n) : (blocks n d).maxDegree = d := by
  let a := (⟨d,hd⟩ : Fin n)
  have he : nbr (blocks n d) a = Finset.Iio a := by
    ext y
    rw [mem_nbr,Finset.mem_Iio]
    change (a ≠ y ∧ d/(d+1) = y.val/(d+1)) ↔ y.val < d
    rw [Nat.div_eq_of_lt (Nat.lt_succ_self d)]
    constructor
    · rintro ⟨hne,hy⟩
      have hu := (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mp
        (show y.val/(d+1) < 1 by omega)
      have hx : d ≠ y.val := fun e => hne (Fin.ext e)
      omega
    intro h
    exact ⟨fun e => (ne_of_gt h) (congrArg Fin.val e),
      (Nat.div_eq_of_lt (by omega : y.val < d+1)).symm⟩
  refine max_exact _ ?_ (x := a) (by rw [he,Fin.card_Iio])
  intro x
  let S := Finset.univ.filter fun y : Fin n => x.val/(d+1) = y.val/(d+1)
  have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hz : nbr (blocks n d) x = S.erase x := by
    ext y
    rw [mem_nbr,Finset.mem_erase]
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => ⟨Ne.symm h.1,h.2⟩,fun h => ⟨Ne.symm h.1,h.2⟩⟩
  have hi : Set.InjOn (withinBlock d) (S : Set (Fin n)) :=
    fun _ ha _ hb e => block_key
      ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2) e
  have h := Finset.card_le_univ (S.image (withinBlock d))
  rw [Finset.card_image_of_injOn hi,Fintype.card_fin] at h
  rw [hz,Finset.card_erase_of_mem hx]
  omega

theorem blocks_chromatic (hd : d < n) :
    (blocks n d).chromaticNumber = (d:ℕ∞)+1 := by
  apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
  refine ⟨⟨SimpleGraph.Coloring.mk (withinBlock d)
    (fun {_ _} h hm => h.1 (block_key h.2 hm))⟩,?_⟩
  rintro ⟨χ⟩
  let f : Fin (d+1) → Fin n := fun i => ⟨i.val,by omega⟩
  have hi : Function.Injective (fun i => χ (f i)) := by
    intro i j hij
    by_contra h
    exact χ.valid (v := f i) (w := f j)
      ⟨fun e => h (Fin.ext (congrArg (@Fin.val n) e)),
        (Nat.div_eq_of_lt i.isLt).trans (Nat.div_eq_of_lt j.isLt).symm⟩ hij
  have := Fintype.card_le_of_injective _ hi
  simp at this

theorem blocks_not_pack (ht : t < n) (hn : n ≤ t*(d+1)) :
    ¬Packs (blocks n d) (headClique n t) := by
  let group : Fin n → Fin t := fun x =>
    ⟨x.val/(d+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr (x.isLt.trans_le hn)⟩
  let f : Fin (t+1) → Fin n := fun i => ⟨i.val,by omega⟩
  exact clique_obstruction group f (fun _ _ h he => ⟨h,congrArg Fin.val he⟩)
    (fun i j h => ⟨fun e => h (Fin.ext (congrArg (@Fin.val n) e)),
      Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ j.isLt⟩)

/-- The example with identically sized cliques in the source. -/
theorem equal_blocks_example (hd : 1 ≤ d) (ht : 0 < t) (hn : n = t*(d+1)) :
    let H := blocks n d
    let G := headClique n t
    H.maxDegree = d ∧ G.maxDegree = t ∧ H.maxDegree * G.maxDegree < n ∧ ¬Packs H G := by
  have h₁ := Nat.le_mul_of_pos_left (d+1) ht
  have h₂ := Nat.le_mul_of_pos_right t hd
  have h₃ : n = t*d+t := by rw [hn,Nat.mul_succ]
  have hH := blocks_degree (show d < n by omega)
  have hG := headClique_degree (show t < n by omega)
  exact ⟨hH,hG,by rw [hH,hG,Nat.mul_comm]; omega,blocks_not_pack (by omega) hn.le⟩

/-- Every vertex has a unique neighbor. In particular the source is a perfect matching. -/
theorem matching_obstruction (ht : 0 < t) :
    let H := blocks (2*t) 1
    let G := headClique (2*t) t
    H.IsRegularOfDegree 1 ∧ (H.maxDegree+1)*(G.maxDegree+1) = 2*t+2 ∧ ¬Packs H G := by
  obtain ⟨hH,hG,_,hn⟩ := equal_blocks_example (d := 1) le_rfl ht
    (show 2*t = t*(1+1) by omega)
  refine ⟨?_,by rw [hH,hG]; omega,hn⟩
  intro x
  apply le_antisymm (((blocks (2*t) 1).degree_le_maxDegree x).trans hH.le)
  apply ((blocks (2*t) 1).degree_pos_iff_exists_adj x).mpr
  let y : Fin (2*t) :=
    ⟨if x.val%2 = 0 then x.val+1 else x.val-1,by split <;> omega⟩
  refine ⟨y,?_⟩
  change x ≠ y ∧ x.val/2 = y.val/2
  unfold y
  simp only [ne_eq,Fin.ext_iff]
  split <;> omega

end Papers.Paper02
