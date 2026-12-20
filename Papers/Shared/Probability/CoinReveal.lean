module

public import Papers.Shared.Probability.CoinCondition

@[expose] public section

noncomputable section

namespace Papers.Shared.Coins

open scoped Classical

open MeasureTheory PermutationStats

variable {I : Type*}
  {i : I} {S : Finset I} {x y z : I → Bool}

def pin (i : I) (b : Bool) := fill {i} (fun _ => b)

theorem pin_same (i : I) (b : Bool) (ω : I → Bool) : pin i b ω i = b :=
  fill_in (Finset.mem_singleton_self i) _ _

theorem pin_ne {k : I} (h : k ≠ i) (b : Bool) (ω : I → Bool) : pin i b ω k = ω k :=
  fill_out (by simpa using h : k ∉ ({i} : Finset I)) _ _

theorem fill_pin [DecidableEq I] (hi : i ∉ S) (b : Bool) (x y : I → Bool) :
    fill S x (pin i b y) = fill (insert i S) (pin i b x) y := by
  funext k
  by_cases hk : k = i
  · subst k
    rw [fill_out hi,fill_in (Finset.mem_insert_self _ _),pin_same,pin_same]
  by_cases h : k ∈ S
  · rw [fill_in h,fill_in (Finset.mem_insert_of_mem h),pin_ne hk]
  rw [fill_out h,fill_out (by simp [h,hk] : k ∉ insert i S),pin_ne hk]

variable [Fintype I] (p : Bias I)

theorem Bias.restricts_prob (S : Finset I) (x : I → Bool) :
    p.avg (fun ω => flag (restricts S x ω)) = ∏ i ∈ S, p.bit i (x i) := by
  rw [p.avg_flag]
  let B := fun i => {ω : I → Bool | ω i = x i}
  have he : {ω | restricts S x ω} = ⋂ i ∈ S, B i := by
    ext
    simp [B,restricts]
  have hm (i : I) (_ : i ∈ S) :
      MeasurableSet[Draws.coordinate (fun _ : I => Bool) i] (B i) :=
    Draws.coord_event i (V := fun _ : I => Bool) (measurableSet_singleton (x i))
  rw [he,Bias.law,Measure.real,(Draws.indep_coordinates p.coin).meas_biInter hm,
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ =>
    (Draws.coord_prob p.coin i (measurableSet_singleton (x i))).trans (p.coin_real _ _)

theorem Bias.pin_avg (i : I) (b : Bool) (f : (I → Bool) → ℝ) :
    p.avg (fun ω => flag (ω i = b) * f ω) = p.bit i b * p.avg (fun ω => f (pin i b ω)) := by
  have h := p.condition {i} (fun _ => b) f
  rw [p.restricts_prob, Finset.prod_singleton] at h
  simpa [restricts,pin,Bias.expose] using h

theorem Bias.split_avg (i : I) (f : (I → Bool) → ℝ) :
    p.avg f = p.prob i * p.avg (fun ω => f (pin i true ω)) +
      (1 - p.prob i) * p.avg (fun ω => f (pin i false ω)) := by
  have he (b : Bool) := p.pin_avg i b f
  have h := congrArg₂ (· + ·) (he true) (he false)
  rw [← p.avg_add] at h
  apply Eq.trans _ h
  apply p.avg_congr
  intro ω
  cases ω i <;> simp [flag]

theorem Bias.reveal [DecidableEq I] (f : (I → Bool) → ℝ) (hi : i ∉ S) (x : I → Bool) :
    p.expose f S x =
      p.prob i * p.expose f (insert i S) (pin i true x) +
      (1 - p.prob i) * p.expose f (insert i S) (pin i false x) := by
  unfold Bias.expose
  rw [p.split_avg i]
  simp only [fill_pin hi]

theorem Bias.before_pin (f : (I → Bool) → ℝ) (hi : i ∉ S) (b : Bool) (x : I → Bool) :
    p.expose f S (pin i b x) = p.expose f S x :=
  p.expose_eq (x := x) (y := pin i b x) f
    (fun k hk => pin_ne (i := i) (k := k) (fun h => hi (h ▸ hk)) _ _)

theorem Bias.expose_empty (f : (I → Bool) → ℝ) (x : I → Bool) :
    p.expose f ∅ x = p.avg f := by
  apply p.avg_congr
  intro y
  have h : fill ∅ x y = y := funext fun i => fill_out (Finset.notMem_empty _) _ _
  rw [h]

theorem Bias.expose_all (f : (I → Bool) → ℝ) (x : I → Bool) :
    p.expose f Finset.univ x = f x := by
  apply Eq.trans _ (p.avg_const (f x))
  apply p.avg_congr
  intro y
  have h : fill Finset.univ x y = x := funext fun i => fill_in (Finset.mem_univ i) _ _
  rw [h]

end Papers.Shared.Coins
