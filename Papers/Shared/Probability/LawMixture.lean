module

public import Papers.Shared.Probability.OrderedDraw

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] [Fintype I] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}

theorem Law.avg_nonneg (p : Law Ω) (hf : ∀ x, 0 < p.mass x → 0 ≤ f x) :
    0 ≤ p.avg f := (p.avg_const 0).symm.le.trans (p.avg_mono hf)

theorem Law.avg_congr (p : Law Ω) (h : ∀ x, 0 < p.mass x → f x = g x) :
    p.avg f = p.avg g :=
  le_antisymm (p.avg_mono (fun i hi => (h i hi).le)) (p.avg_mono (fun i hi => (h i hi).ge))

theorem Law.avg_sub (p : Law Ω) (f g : Ω → ℝ) :
    p.avg (fun i => f i - g i) = p.avg f - p.avg g := by
  simp only [avg,sub_mul,Finset.sum_sub_distrib]

theorem Law.prob_of_all (p : Law Ω) (h : ∀ i, 0 < p.mass i → E i) : p.prob E = 1 :=
  (p.avg_congr (g := fun _ => 1) (fun i hi => by simp [flag,h i hi])).trans (p.avg_const 1)

theorem Law.prob_of_none (p : Law Ω) (h : ∀ i, 0 < p.mass i → ¬E i) : p.prob E = 0 :=
  (p.avg_congr (g := fun _ => 0) (fun i hi => by simp [flag,h i hi])).trans (p.avg_const 0)

theorem Law.mass_le (p : Law Ω) (i : Ω) : p.mass i ≤ 1 :=
  (Finset.single_le_sum (f := p.mass) (fun j _ => p.nonneg j)
    (Finset.mem_univ i)).trans_eq p.total

def Law.point (x : Ω) : Law Ω where
  mass y := if y = x then 1 else 0
  nonneg y := by split <;> simp
  total := by simp

theorem Law.point_avg (x : Ω) (f : Ω → ℝ) : (Law.point x).avg f = f x := by
  simp [avg,point]

/-- Draw i from p and then use the law q i. -/
def Law.mix (p : Law I) (q : I → Law Ω) : Law Ω where
  mass x := p.avg (fun i => (q i).mass x)
  nonneg x := p.avg_nonneg (fun i _ => (q i).nonneg x)
  total := by
    rw [← p.avg_sum Finset.univ (fun x i => (q i).mass x)]
    simp only [Law.total,p.avg_const]

theorem Law.mix_avg (p : Law I) (q : I → Law Ω) (f : Ω → ℝ) :
    (p.mix q).avg f = p.avg (fun i => (q i).avg f) := by
  change ∑ x, f x * p.avg (fun i => (q i).mass x) = _
  simp only [← p.avg_mul]
  exact (p.avg_sum Finset.univ (fun x i => f x * (q i).mass x)).symm

theorem Law.mix_prob (p : Law I) (q : I → Law Ω) (E : Ω → Prop) :
    (p.mix q).prob E = p.avg (fun i => (q i).prob E) := p.mix_avg q _

theorem Law.mix_support {p : Law I} {q : I → Law Ω} {x : Ω}
    (hx : 0 < (p.mix q).mass x) : ∃ i, 0 < p.mass i ∧ 0 < (q i).mass x := by
  by_contra! he
  have hh : (p.mix q).mass x ≤ p.avg (fun _ => 0) := p.avg_mono he
  exact hx.not_ge (hh.trans_eq (p.avg_const 0))

def Law.push (p : Law I) (f : I → Ω) : Law Ω := p.mix (fun i => Law.point (f i))

theorem Law.push_avg (p : Law I) (f : I → Ω) (g : Ω → ℝ) :
    (p.push f).avg g = p.avg (fun i => g (f i)) := by
  simp only [push,mix_avg,point_avg]

theorem Law.push_prob (p : Law I) (f : I → Ω) (E : Ω → Prop) :
    (p.push f).prob E = p.prob (fun i => E (f i)) := p.push_avg f _

theorem Law.push_support {p : Law I} {f : I → Ω} {x : Ω}
    (hx : 0 < (p.push f).mass x) : ∃ i, 0 < p.mass i ∧ f i = x := by
  obtain ⟨i,hp,hi⟩ := Law.mix_support hx
  exact ⟨i,hp,by by_contra h; simp [point,Ne.symm h] at hi⟩

end Papers.Shared.Draws
