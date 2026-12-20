module

public import Papers.Paper02.Lines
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

variable [Fintype I] {F : Board V W I} {S T : Finset I}


namespace Board

@[simp] theorem mem_area : i ∈ F.area X U ↔ F.row i ∈ X ∧ F.col i ∈ U := by simp [area]

@[simp] theorem mem_linked : i ∈ F.linked x u ↔
    (F.row i ∈ F.X ∧ F.H.Adj x (F.row i)) ∧ (F.col i ∈ F.U ∧ F.G.Adj u (F.col i)) := by
  simp [linked]

theorem linked_rev (F : Board V W I) (x : V) (u : W) :
    F.rev.linked u x = F.linked x u := Finset.inter_comm _ _

omit [Fintype I] in
theorem vicinity_sub (F : Board V W I) (x y : V) : F.vicinity x y ⊆ F.X :=
  Finset.union_subset (nb_sub ..) (nb_sub ..)

theorem linked_strip (F : Board V W I) (x y : V) (u : W) : F.linked x u ⊆ F.strip x y :=
  (Finset.inter_subset_left).trans (tracks_mono _ Finset.subset_union_left)

namespace Valid
variable [Fintype V] [Fintype W]
variable (h : F.Valid)
include h

theorem dp : 0 < F.d := by
  have := h.large.pos
  exact (by positivity : 0 < F.M^99).trans_le h.dl

theorem bp : 0 < F.b := h.rev.dp
theorem np : 0 < F.n := h.dp.trans_le h.dn

theorem mp : 0 < F.m := by
  have hm := h.large.pos
  exact pos_of_mul_pos_right (h.np.trans_le h.nm) (by positivity)

theorem md : F.M ≤ F.d := (h.large.pow (by decide)).trans h.dl

theorem mn : F.m ≤ F.n :=
  h.xm.symm.le.trans ((Nat.cast_le.mpr F.X.card_le_univ).trans_eq h.nv)

theorem room {a : ℝ} (ha : F.d ≤ a) : 1 ≤ a*gamma F.M := by
  have := h.large.pos
  rw [gamma,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_right₀ h.large.one (show 70 ≤ 99 by decide)).trans (h.dl.trans ha)

theorem w0 (S : Finset I) : 0 ≤ F.weight S := Finset.sum_nonneg fun i _ => h.q0 i

theorem mono (hst : S ⊆ T) : F.weight S ≤ F.weight T :=
  Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ => h.q0 i

theorem union (S T : Finset I) : F.weight (S ∪ T) ≤ F.weight S + F.weight T :=
  (le_add_of_nonneg_right (h.w0 (S ∩ T))).trans_eq Finset.sum_union_inter

theorem rows (hx : X ⊆ F.X) : F.weight (tracks F.row X) = X.card := by
  rw [weight,tracks_sum]
  change ∑ x ∈ X, F.weight (tracks F.row {x}) = _
  rw [Finset.sum_congr rfl (fun x hx' => h.rq x (hx hx'))]
  simp

theorem one (i : I) : F.q i ≤ 1 := by
  rw [← h.rq _ (h.rx i)]
  exact Finset.single_le_sum (f := F.q) (fun j _ => h.q0 j) (by simp)

theorem total : F.weight Finset.univ = F.m := by
  have hh : tracks F.row F.X = Finset.univ := Finset.eq_univ_of_forall fun i =>
    mem_tracks.mpr (h.rx i)
  rw [← hh,h.rows (Finset.Subset.refl _),h.xm]

theorem mass_le (S : Finset I) : F.weight S ≤ F.n :=
  (h.mono (Finset.subset_univ _)).trans (h.total.le.trans h.mn)

theorem vicinity_card (hx : x ∈ F.X) (hy : y ∈ F.X) :
    ((F.vicinity x y).card:ℝ) ≤ 2*F.d := by
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add,two_mul]
  exact add_le_add (h.dh x hx) (h.dh y hy)

theorem strip_le (hx : x ∈ F.X) (hy : y ∈ F.X) : F.weight (F.strip x y) ≤ 2*F.d :=
  (h.rows (F.vicinity_sub x y)).le.trans (h.vicinity_card hx hy)

theorem area_card (X : Finset V) (U : Finset W) :
    (F.area X U).card ≤ X.card * U.card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn (fun i => (F.row i,F.col i))
    (fun i hi => Finset.mem_product.mpr (mem_area.mp hi))
    (fun i _ k _ hh => h.inj i k (congrArg Prod.fst hh) (congrArg Prod.snd hh))

theorem area_le (X : Finset V) (U : Finset W) :
    F.weight (F.area X U) ≤ X.card * (U.card:ℝ) * (2*F.M/F.m) := by
  have := h.large.pos
  have := h.mp
  unfold weight
  apply (Finset.sum_le_sum (s := F.area X U) (fun i _ => h.q1 i)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast h.area_card X U

theorem linked_le (hx : x ∈ F.X) (hu : u ∈ F.U) :
    F.weight (F.linked x u) ≤ 4 * F.M^2 := by
  have hm := h.large.pos
  have hn := h.np
  have ha := h.mp
  have hb := h.bp
  apply (h.area_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (h.dh x hx) (h.dg' u hu)
    (by positivity) h.dp.le) (by positivity)).trans
  calc
    _ = 4 * F.M * (F.d*F.b) / F.n := by field_simp; ring
    _ ≤ 4 * F.M * (F.M * F.n) / F.n := by gcongr _ * ?_ / _; exact h.db
    _ = _ := by field_simp

theorem conflict_le (i : I) :
    F.weight (Finset.univ.filter (F.Conflict i)) ≤ 6*F.M^2 := by
  have hs : Finset.univ.filter (F.Conflict i) ⊆
      tracks F.row {F.row i} ∪ tracks F.col {F.col i} ∪ F.linked (F.row i) (F.col i) := by
    intro k hk
    simp only [Finset.mem_union,mem_tracks,Finset.mem_singleton,mem_linked]
    rcases (Finset.mem_filter.mp hk).2 with e|e|⟨a,b⟩
    · exact .inl (.inl e.symm)
    · exact .inl (.inr e.symm)
    exact .inr ⟨⟨h.rx k,a⟩,h.cu k,b⟩
  refine (h.mono hs).trans ((h.union _ _).trans ?_)
  refine (add_le_add ((h.union _ _).trans_eq (congrArg₂ (·+·)
    (h.rq _ (h.rx i)) (h.cq _ (h.cu i)))) (h.linked_le (h.rx i) (h.cu i))).trans ?_
  linarith only [one_le_pow₀ (n := 2) h.large.one]

/-- The mass of a strip in any one perpendicular line is negligible. -/
theorem strip_line (hx : x ∈ F.X) (hy : y ∈ F.X) (u : W) :
    F.weight (F.strip x y ∩ tracks F.col {u}) ≤ theta F.M := by
  have hm := h.large.pos
  have hb := h.bp
  have hn := h.np
  have ha := h.mp
  apply (h.area_le (F.vicinity x y) {u}).trans
  rw [Finset.card_singleton,Nat.cast_one,mul_one]
  apply (mul_le_mul_of_nonneg_right (h.vicinity_card hx hy) (by positivity)).trans
  have h₀ : F.d*F.M^99 ≤ F.M*(4*F.M^2*F.m) :=
    (mul_le_mul_of_nonneg_left h.bl h.dp.le).trans
      (h.db.trans (mul_le_mul_of_nonneg_left h.nm hm.le))
  rw [theta]
  field_simp
  have h₂ : 16 ≤ F.M^55 := (by linarith only [h.large.size] : 16 ≤ F.M).trans
    (h.large.pow (by decide))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ F.M^44*F.d by have := h.dp; positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 4*F.M^3 by positivity)
  linarith only [h₀,h₃]

end Valid
end Board

end Papers.Paper02
