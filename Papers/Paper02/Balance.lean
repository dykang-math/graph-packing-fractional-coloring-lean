module

public import Papers.Paper02.Shared.Capacity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
variable {V W : Type*} {X R : Finset V} {U C : Finset W} {w Q : V → W → ℝ} {M m η : ℝ}

def InBox (X : Finset V) (U : Finset W) (w : V → W → ℝ) (M : ℝ) :=
  ∀ x ∈ X, ∀ u ∈ U, w x u ∈ Set.Icc 0 M

def Spread (X : Finset V) (U : Finset W) (w : V → W → ℝ) (m M : ℝ) :=
  ∀ R ⊆ X, ∀ C ⊆ U, m/(2*M) ≤ R.card →
    rect w R C ≤ R.card * ((C.card:ℝ)+m/(8*M))

def Heavy (X : Finset V) (U : Finset W) (w : V → W → ℝ) (m η : ℝ) :=
  ∀ x ∈ X, (1-η)*m ≤ ∑ u ∈ U, w x u

theorem InBox.transpose (h : InBox X U w M) : InBox U X (flip w) M :=
  fun u hu x hx => h x hx u hu

theorem Spread.mono (h : Spread X U w m M)
    (hw : ∀ x ∈ X, ∀ u ∈ U, Q x u ≤ w x u) : Spread X U Q m M :=
  fun R hr C hc hs => (rect_mono fun x hx u hu => hw x (hr hx) u (hc hu)).trans
    (h R hr C hc hs)

theorem balance_slice (hr : R ⊆ X) (hc : C ⊆ U)
    (hm : 1 ≤ M) (he : 1/(8*M) ≤ η) (hw : InBox X U w M)
    (hs : Spread X U w m M)
    (hb : (R.card:ℝ) ≤ m) (hc1 : (C.card:ℝ) ≤ R.card) (hc2 : (C.card:ℝ) ≤ m/2) :
    rect w R C ≤ m*R.card/2 + η*m*R.card ∧
    rect w R C ≤ m*C.card + η*m*R.card := by
  have hm' : 0 < M := by linarith
  have ha : 0 ≤ m := (Nat.cast_nonneg _).trans hb
  have hi : 0 ≤ η := (by positivity : 0 ≤ 1/(8*M)).trans he
  rcases le_total (m/(2*M)) (R.card:ℝ) with hl|hl
  · have h := hs R hr C hc hl
    have h' : m/(8*M) ≤ η*m := by
      simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right he ha
    have h0 := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) R.card)
    constructor
    · linarith only [h,h0,mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg (α := ℝ) R.card)]
    linarith only [h,h0,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) C.card)]
  have h := rect_bound (w := w) (X := R) (U := C)
    fun x hx u hu => (hw x (hr hx) u (hc hu)).2
  have h0 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hl)
    (Nat.cast_nonneg (α := ℝ) C.card)
  have hp : 0 ≤ η*m*R.card := by positivity
  constructor
  · linarith only [h,h0,hp,mul_le_mul_of_nonneg_left hc1 ha]
  linarith only [h,h0,hp,show 0 ≤ m*(C.card:ℝ) by positivity]

theorem balance_cut_small (hr : R ⊆ X) (hc : C ⊆ U)
    (hx : (X.card:ℝ) = m) (hu : (U.card:ℝ) = m)
    (hm : 1 ≤ M) (he : 1/(8*M) ≤ η) (he' : η < 1/4)
    (hw : InBox X U w M) (hs : Spread X U w m M) (hh : Heavy X U w m η)
    (hle : R.card ≤ C.card) (hpos : m < (R.card:ℝ) + C.card) :
    ((R.card:ℝ)+C.card-m)*((1-4*η)*m) ≤ rect w R C := by
  have hr' : (R.card:ℝ) ≤ m := (Nat.cast_le.mpr (Finset.card_le_card hr)).trans_eq hx
  have ha : (R.card:ℝ) ≤ C.card := by exact_mod_cast hle
  have hco := (Capacity.card_compl_real hc).trans (congrArg (· - (C.card:ℝ)) hu)
  have hi : 0 ≤ η := (by have : 0 < M := by linarith
                         positivity : 0 ≤ 1/(8*M)).trans he
  have ⟨h₁,h₂⟩ := balance_slice hr (show U \ C ⊆ U from Finset.sdiff_subset)
    hm he hw hs hr' (by linarith) (by linarith)
  rw [hco] at h₂
  have hsum : (R.card:ℝ)*((1-η)*m) ≤ rect w R U := by
    simpa [rect] using Finset.sum_le_sum (s := R) (fun x hx => hh x (hr hx))
  have heq := rect_sdiff w R hc
  have hlow : m*R.card/2-2*η*m*R.card ≤ rect w R C := by linarith only [h₁,heq,hsum]
  have hlow' : m*(R.card+C.card-m)-2*η*m*R.card ≤ rect w R C := by linarith only [h₂,heq,hsum]
  linarith only [mul_le_mul_of_nonneg_left hlow (show 0 ≤ 4*η by positivity),
    mul_le_mul_of_nonneg_left hlow' (show 0 ≤ 1-4*η by linarith only [he'])]

/-- Unit row and column sums under the scaled original entry capacities. -/
theorem balance [Fintype V] [Fintype W]
    (hx : (X.card:ℝ) = m) (hu : (U.card:ℝ) = m) (ha : 1 ≤ m)
    (hm : 1 ≤ M) (he : 1/(8*M) ≤ η) (he' : η < 1/4)
    (hw : InBox X U w M) (hs : Spread X U w m M) (hs' : Spread U X (flip w) m M)
    (hh : Heavy X U w m η) (hh' : Heavy U X (flip w) m η) :
    ∃ Q, Doubly X U Q ∧ ∀ x ∈ X, ∀ u ∈ U, Q x u ≤ w x u / ((1-4*η)*m) := by
  have hp : 0 < (1-4*η)*m := mul_pos (by linarith) (by linarith)
  apply doubly_of_cuts (w := fun x u => w x u / ((1-4*η)*m))
    (Nat.cast_injective (R := ℝ) (hx.trans hu.symm)) (fun x h u g => div_nonneg (hw x h u g).1 hp.le)
  intro R hr C hc
  rw [hu]
  simp only [rect,div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  change _ ≤ rect w R C
  rcases le_or_gt ((R.card:ℝ)+C.card) m with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le).trans
      (rect_nonneg fun x h u g => (hw x (hr h) u (hc g)).1)
  rcases le_total R.card C.card with hle|hle
  · exact balance_cut_small hr hc hx hu hm he he' hw hs hh hle h
  rw [← rect_transpose,add_comm]
  exact balance_cut_small hc hr hu hx hm he he' hw.transpose hs' hh' hle
    (by rwa [add_comm])

def Lemma33 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] {X : Finset V} {U : Finset W} {w : V → W → ℝ}
    {m M η : ℝ}, (X.card:ℝ) = m → (U.card:ℝ) = m → 1 ≤ m → 1 ≤ M →
    1/(8*M) ≤ η → η < 1/4 → InBox X U w M → Spread X U w m M →
    Spread U X (flip w) m M → Heavy X U w m η → Heavy U X (flip w) m η →
    ∃ Q, Doubly X U Q ∧ ∀ x ∈ X, ∀ u ∈ U, Q x u ≤ w x u / ((1-4*η)*m)

theorem lemma33 : Lemma33 := by
  intro V W _ _ X U w m M η
  exact balance

end Papers.Paper02
