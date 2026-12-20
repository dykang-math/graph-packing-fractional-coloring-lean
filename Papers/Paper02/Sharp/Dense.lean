module

public import Papers.Paper02.Sharp.Completion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Papers.Paper02.Sharp

open scoped Classical
open Papers.Shared
variable {V W : Type} {n d b t q s k N ℓ : ℕ} {r : ℝ}


def side (b : ℕ) (x : Fin n) : Fin 2 := if x.val < b then 0 else 1

def across (n b : ℕ) : SimpleGraph (Fin n) where
  Adj x y := side b x ≠ side b y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem across_degree (hb : b < n) (hn : n ≤ 2*b) : (across n b).maxDegree = b := by
  let z : Fin n := ⟨b,hb⟩
  have h₁ (x : Fin n) (hx : b ≤ x.val) : nbr (across n b) x = Finset.Iio z := by
    ext y
    rw [mem_nbr,Finset.mem_Iio]
    change side b x ≠ side b y ↔ y.val < b
    by_cases hy : y.val < b <;> simp [side,hy,not_lt.mpr hx]
  refine max_exact _ ?_ (x := z) (by rw [h₁ z le_rfl,Fin.card_Iio])
  intro x
  rcases lt_or_ge x.val b with hx|hx
  · have h₂ : nbr (across n b) x = Finset.Ici z := by
      ext y
      rw [mem_nbr,Finset.mem_Ici]
      change side b x ≠ side b y ↔ b ≤ y.val
      rw [← not_lt]
      by_cases hy : y.val < b <;> simp [side,hy,hx]
    rw [h₂,Fin.card_Ici]
    change n-b ≤ b
    omega
  rw [h₁ _ hx,Fin.card_Iio]

/-- Orient the star away from zero, and continue one leaf as a path. -/
def forward (d : ℕ) (x y : Fin n) :=
  x.val < y.val ∧ ((x.val = 0 ∧ y.val ≤ d) ∨ (d ≤ x.val ∧ y.val = x.val+1))

def broom (n d : ℕ) : SimpleGraph (Fin n) where
  Adj x y := forward d x y ∨ forward d y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => lt_irrefl _ (h.elim And.left And.left)⟩

def depth (d : ℕ) (x : Fin n) := if x.val = 0 then 0 else x.val-d+1

def paint (d : ℕ) (x : Fin n) : Fin 2 := ⟨depth d x % 2, Nat.mod_lt _ (by decide)⟩

theorem forward_color (hd : 2 ≤ d) {x y : Fin n} (h : forward d x y) :
    paint d x ≠ paint d y := by
  intro he
  have he' := congrArg Fin.val he
  simp only [paint,depth] at he'
  unfold forward at h
  split_ifs at he' <;> omega

theorem broom_degree (hd : 2 ≤ d) (hn : d < n) : (broom n d).maxDegree = d := by
  let z : Fin n := ⟨0,by omega⟩
  let a : Fin n := ⟨d,hn⟩
  have eq : nbr (broom n d) z = Finset.Ioc z a := by
    ext y
    rw [mem_nbr,Finset.mem_Ioc]
    change forward d z y ∨ forward d y z ↔ 0 < y.val ∧ y.val ≤ d
    simp [forward,z]
    omega
  have ez : (nbr (broom n d) z).card = d := by rw [eq,Fin.card_Ioc,Nat.sub_zero]
  refine max_exact _ ?_ ez
  intro x
  by_cases hx : x = z
  · exact hx ▸ ez.le
  have hx' : x.val ≠ 0 := fun h => hx (Fin.ext h)
  let P := Finset.univ.filter (fun y => forward d y x)
  let S := Finset.univ.filter (forward d x)
  have hp : P.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    have ha := (Finset.mem_filter.mp hu).2
    have hb := (Finset.mem_filter.mp hv).2
    unfold forward at ha hb
    exact Fin.ext (by omega)
  have hs : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    have ha := (Finset.mem_filter.mp hu).2
    have hb := (Finset.mem_filter.mp hv).2
    unfold forward at ha hb
    exact Fin.ext (by omega)
  have sub : nbr (broom n d) x ⊆ P ∪ S := by
    intro y hy
    simpa [P,S,or_comm] using (show forward d x y ∨ forward d y x from mem_nbr.mp hy)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by omega))

theorem broom_obstructs (hd : 2 ≤ d) (hb : b < n) (hp : 0 < b) :
    ¬Packs (broom n d) (across n b) := by
  rintro ⟨e,he⟩
  let z : Fin n := ⟨0,by omega⟩
  have same (x : Fin n) : side b (e z) = side b (e x) := by
    induction hx : x.val using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      by_cases h : k = 0
      · rw [show x = z from Fin.ext (hx.trans h)]
      by_cases hk : k ≤ d
      · exact not_not.mp (he z x (.inl ⟨by change 0 < x.val; omega,.inl ⟨rfl,hx.le.trans hk⟩⟩))
      let y : Fin n := ⟨k-1,by omega⟩
      have hy : y.val = k-1 := rfl
      exact (ih (k-1) (by omega) y hy).trans (not_not.mp
        (he y x (.inl ⟨by omega,.inr ⟨by omega,by omega⟩⟩)))
  have eq := (same (e.symm z)).symm.trans (same (e.symm ⟨b,hb⟩))
  simp [side,z,hp] at eq

theorem dense_example (hd : 2 ≤ d) (h₁ : d < n) (hb : b < n)
    (hn : n ≤ 2*b) (hr : 2 ≤ r) : Counterexample n d b r := by
  have ht : 2 ≤ ⌊r⌋₊ := Nat.le_floor (by norm_num; exact hr)
  refine ⟨broom n d,across n b,broom_degree hd h₁,across_degree hb hn,
    SimpleGraph.Colorable.mono ht ⟨SimpleGraph.Coloring.mk (paint d) ?_⟩,
    SimpleGraph.Colorable.mono ht ⟨SimpleGraph.Coloring.mk (side b) (fun h => h)⟩,
    broom_obstructs hd hb (by omega)⟩
  intro x y h
  exact h.elim (forward_color hd) (fun a => (forward_color hd a).symm)

end Papers.Paper02.Sharp
