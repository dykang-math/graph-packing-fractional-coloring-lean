import Papers.Paper02.Main

/- Independent statement checks through the public interface only.
The specifications below do not use the nine named proposition abbreviations. -/
open Papers.Shared Papers.Shared.Draws Papers.Shared.PermutationStats
open Papers.Paper02 Papers.Paper02.Trials
open scoped Classical

noncomputable section
namespace Paper02Audit

private abbrev packingSpec (c : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ r : ℝ, 2 ≤ r →
    ∀ (V W : Type) [Fintype V] [Fintype W], Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
      (∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
        (∀ S, 0 < w S → H.IsIndepSet (S : Set V)) ∧
        (∑ S, w S) ≤ r ∧ ∀ x, 1 ≤ ∑ S, flag (x ∈ S) * w S) →
      (H.maxDegree:ℝ)*G.maxDegree ≤
        c*n*max 1 (Real.log (min H.maxDegree G.maxDegree : ℕ)/Real.log r) →
      ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬ G.Adj (e x) (e y)

private abbrev nonpackingSpec (C : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ r : ℝ, 2 ≤ r → ∀ d b : ℕ,
    1 ≤ d → d < n → 1 ≤ b → b < n →
    C*n*max 1 (Real.log (min d b : ℕ)/Real.log r) ≤ (d:ℝ)*b →
    ∃ H G : SimpleGraph (Fin n), H.maxDegree = d ∧ G.maxDegree = b ∧
      H.Colorable ⌊r⌋₊ ∧ G.Colorable ⌊r⌋₊ ∧
      ¬ ∃ e : Fin n ≃ Fin n, ∀ x y, H.Adj x y → ¬ G.Adj (e x) (e y)

example : ∃ c : ℝ, 0 < c ∧ packingSpec c := mainPartI
example : ∃ C : ℝ, 1 ≤ C ∧ nonpackingSpec C := mainPartII
example : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ packingSpec c ∧ nonpackingSpec C := theorem12

example : ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 0 < n → ∀ r : ℝ, 2 ≤ r →
      ∀ (V W : Type) [Fintype V] [Fintype W], Fintype.card V = n → Fintype.card W = n →
      ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
        (∀ z, FractionalLE (H.induce (H.neighborSet z)) r) →
        (H.maxDegree:ℝ)*G.maxDegree ≤
          c*n*max 1 (Real.log (min H.maxDegree G.maxDegree : ℕ)/Real.log r) →
        ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬ G.Adj (e x) (e y) := by
  obtain ⟨c,hc,hpack⟩ := theorem13
  refine ⟨c,hc,?_⟩
  intro n hn r hr V W _ _ hv hw H G _ _ hl h
  refine hpack n hn r hr V W hv hw H G (fun z => ?_) h
  -- The classical and adjacency-based neighbor fintypes are propositionally equal.
  convert hl z using 1

example : ∃ D : ℕ, 0 < D ∧
    ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
      Fintype.card V = n → Fintype.card W = n →
      ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
        D ≤ min H.maxDegree G.maxDegree →
        (H.maxDegree:ℝ)*G.maxDegree ≤
          (1-((min H.maxDegree G.maxDegree : ℕ) : ℝ)^(-(1:ℝ)/100))*n →
        ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬ G.Adj (e x) (e y) := theorem14

example : ∃ C : ℝ, 1 ≤ C ∧
    ∀ n : ℕ, 0 < n → ∀ r : ℝ, 2 ≤ r → ∀ d b : ℕ,
      1 ≤ d → d < n → 1 ≤ b → b < n →
      C*n*max 1 (Real.log ((n:ℝ)/(max d b : ℕ))/Real.log r) ≤ (d:ℝ)*b →
      ∃ H G : SimpleGraph (Fin n), H.maxDegree = d ∧ G.maxDegree = b ∧
        H.Colorable ⌊r⌋₊ ∧ G.Colorable ⌊r⌋₊ ∧
        ¬ ∃ e : Fin n ≃ Fin n, ∀ x y, H.Adj x y → ¬ G.Adj (e x) (e y) := theorem71

example : ∀ c : ℝ, 0 < c → c ≤ 1/100000 → ∀ r : ℝ, 2 ≤ r →
    ∀ {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
      [DecidableRel H.Adj] [DecidableRel G.Adj],
      Fintype.card V = Fintype.card W → 0 < Fintype.card V →
      H.maxDegree ≤ G.maxDegree → (LocallyFractional H r ∨ LocallyFractional G r) →
      (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree →
      (H.maxDegree:ℝ)*G.maxDegree ≤ c*Fintype.card V*L r H.maxDegree →
      ∀ j < last (scale H.maxDegree), ∀ s, Good (Arena.ofGraphs H G) r s j →
        ∃ t, (t.X ⊆ s.X ∧ t.U ⊆ s.U ∧ ∀ x ∉ s.X, t.e x = s.e x) ∧
          Good (Arena.ofGraphs H G) r t (j+1) := lemma31

example : ∃ D : ℕ, 0 < D ∧
    ∀ {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
      [DecidableRel H.Adj] [DecidableRel G.Adj],
      Fintype.card V = Fintype.card W →
      D ≤ H.maxDegree → H.maxDegree ≤ G.maxDegree →
      (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree →
      (H.maxDegree:ℝ)*G.maxDegree ≤ Real.log H.maxDegree * Fintype.card V →
      ∀ r : ℝ, 2 ≤ r → ∀ s, Good (Arena.ofGraphs H G) r s (last (scale H.maxDegree)) →
        ∃ z : V ≃ W, (∀ x ∉ s.X, z x = s.e x) ∧
          ∀ x y, H.Adj x y → ¬ G.Adj (z x) (z y) := lemma32

example : ∀ {V W : Type} [Fintype V] [Fintype W] {X : Finset V} {U : Finset W}
    {w : V → W → ℝ} {m M η : ℝ},
    (X.card:ℝ) = m → (U.card:ℝ) = m → 1 ≤ m → 1 ≤ M →
    1/(8*M) ≤ η → η < 1/4 →
    (∀ x ∈ X, ∀ u ∈ U, w x u ∈ Set.Icc 0 M) →
    (∀ R ⊆ X, ∀ C ⊆ U, m/(2*M) ≤ R.card →
      (∑ x ∈ R, ∑ u ∈ C, w x u) ≤ R.card * ((C.card:ℝ)+m/(8*M))) →
    (∀ C ⊆ U, ∀ R ⊆ X, m/(2*M) ≤ C.card →
      (∑ u ∈ C, ∑ x ∈ R, w x u) ≤ C.card * ((R.card:ℝ)+m/(8*M))) →
    (∀ x ∈ X, (1-η)*m ≤ ∑ u ∈ U, w x u) →
    (∀ u ∈ U, (1-η)*m ≤ ∑ x ∈ X, w x u) →
    ∃ Q : V → W → ℝ, ((∀ x ∈ X, ∀ u ∈ U, 0 ≤ Q x u) ∧
      (∀ x ∈ X, ∑ u ∈ U, Q x u = 1) ∧ (∀ u ∈ U, ∑ x ∈ X, Q x u = 1)) ∧
      ∀ x ∈ X, ∀ u ∈ U, Q x u ≤ w x u/((1-4*η)*m) := lemma33

example : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 0 < D ∧
    ∀ {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
      [DecidableRel H.Adj] [DecidableRel G.Adj],
      Fintype.card V = Fintype.card W →
      D ≤ H.maxDegree → H.maxDegree ≤ G.maxDegree →
      (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree →
      (H.maxDegree:ℝ)*G.maxDegree ≤ Real.log H.maxDegree * Fintype.card V →
      let B := Arena.ofGraphs H G
      ∀ j < last B.M, ∀ (X : Finset V) (U : Finset W),
        Shape H G X U B.M H.maxDegree G.maxDegree (Fintype.card V) j →
        ∀ Q : V → W → ℝ, Doubly X U Q →
        (∀ x ∈ X, ∀ u ∈ U, Q x u ≤ 2*B.M/X.card) →
        ∀ (A : Entry X U Q → Type) [∀ i, Fintype (A i)] (P : Draw A),
        TrialsFor (B.board X U Q) P →
        ∀ (w : V → W → ℝ) (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ),
        Update (B.board X U Q) P w hat Φ →
        ∃ ω, Outcome (B.board X U Q) P w hat Φ j ω (ε/B.M^50) := by
  intro ε hε
  simpa only [Arena.shape, Arena.ofGraphs, sigma, div_eq_mul_inv, one_mul] using lemma41 ε hε

example : ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, ∀ b : ℝ, (d:ℝ) ≤ b →
    let M := 2*(d:ℝ)^((1:ℝ)/100)
    ∀ (I : Type) [Fintype I] [DecidableEq I] (A : I → Type) [∀ i, Fintype (A i)]
      (p : ∀ i, Law (A i)) (off : ∀ i, A i) (Q : I → ℝ) (S : Finset I),
      (∀ i ∈ S, (p i).prob (· ≠ off i) ≤ 2*((1/M^40)*Q i)) →
      (∑ i ∈ S, Q i) ≤ 2*b →
      ∀ f : (∀ i, A i) → ℝ, (∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) →
        (∀ i ∈ S, ∀ x, |f x - f (Function.update x i (off i))| ≤ 2*M^3/b) →
        (joint p).prob (fun x => 1/M^50/M < |f x - (joint p).avg f|) ≤
          Real.exp (-2*b*(1/M^70)) := lemma51

/- Check the stronger conclusion directly on the original trial data. This
second check does not posit disjointness, Update, Shape, or any estimate on
the bad events. The two sides use the same outcome, even in the edge sums. -/
private abbrev avg {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    (P : Draw A) (f : (∀ i, A i) → ℝ) : ℝ := P.dist.avg f

example {I V : Type} [Fintype I] (r : I → V) (X : Finset V) (S : Finset I) :
    kept r X S = X.filter fun x => ∀ i ∈ S, r i ≠ x := rfl

private abbrev remaining {V : Type} (H : SimpleGraph V) (X : Finset V) (a : ℝ) :=
  ∀ x ∈ X, ((X.filter (H.Adj x)).card:ℝ) ≤ a

private abbrev linesAndEdges {V W I : Type} [Fintype I] {A : I → Type}
    [∀ i, Fintype (A i)] (H : SimpleGraph V) (G : SimpleGraph W)
    (U : Finset W) (Y : Finset V) (T : Finset W)
    (P : Draw A) (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ)
    (n b M ε : ℝ) (ω : ∀ i, A i) :=
  (∀ x ∈ Y,
    |(∑ u ∈ T, Φ (hat ω x u))/n -
      (1-1/M^40)*avg P (fun z => (∑ u ∈ U, Φ (hat z x u))/n)| ≤ ε*(1/M^50)) ∧
  (∀ x ∈ Y, ∀ y ∈ Y, H.Adj x y →
    |(∑ e ∈ (T ×ˢ T).filter (fun a => G.Adj a.1 a.2), hat ω x e.1 * hat ω y e.2)/(b*n) -
      (1-1/M^40)^2*avg P (fun z =>
        (∑ e ∈ (U ×ˢ U).filter (fun a => G.Adj a.1 a.2), hat z x e.1 * hat z y e.2)/(b*n))| ≤
      ε*(1/M^50))

example : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 0 < D ∧
    ∀ {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
      [DecidableRel H.Adj] [DecidableRel G.Adj],
      Fintype.card V = Fintype.card W →
      D ≤ H.maxDegree → H.maxDegree ≤ G.maxDegree →
      (Fintype.card V:ℝ) ≤ 2*H.maxDegree*G.maxDegree →
      (H.maxDegree:ℝ)*G.maxDegree ≤ Real.log H.maxDegree * Fintype.card V →
      let M := 2*(H.maxDegree:ℝ)^((1:ℝ)/100)
      let n : ℝ := Fintype.card V
      ∀ j < last M, ∀ (X : Finset V) (U : Finset W), X.card = U.card →
        |X.card/n - time M j| ≤ j*sigma M →
        remaining H X ((time M j+j*sigma M)*H.maxDegree) →
        remaining G U ((time M j+j*sigma M)*G.maxDegree) →
        ∀ Q : V → W → ℝ,
        (∀ x ∈ X, ∀ u ∈ U, 0 ≤ Q x u) →
        (∀ x ∈ X, ∑ u ∈ U, Q x u = 1) → (∀ u ∈ U, ∑ x ∈ X, Q x u = 1) →
        (∀ x ∈ X, ∀ u ∈ U, Q x u ≤ 2*M/X.card) →
        ∀ (A : Entry X U Q → Type) [∀ i, Fintype (A i)] (P : Draw A),
        (∀ i, (P.law i).prob (P.yes i) = (1/M^40)*Q i.val.1 i.val.2) →
        (∀ i, 1 - 2*((1/M^40)*Q i.val.1 i.val.2) ≤ (P.law i).prob (· = P.off i)) →
        ∀ (w : V → W → ℝ) (hat : (∀ i, A i) → V → W → ℝ) (Φ : ℝ → ℝ),
        (∀ x ∈ X, ∀ u ∈ U, 0 ≤ w x u ∧ w x u ≤ M) →
        (∀ z, ∀ x ∈ X, ∀ u ∈ U, 0 ≤ hat z x u ∧ hat z x u ≤ M) →
        (∀ x ∈ X, ∀ u ∈ U, avg P (fun z => hat z x u) = w x u) →
        (∀ x ∈ X, ∀ u ∈ U, ∀ z z' : ∀ i, A i,
          (∀ i, H.Adj x i.val.1 → G.Adj u i.val.2 → z i = z' i) → hat z x u = hat z' x u) →
        (∀ x ∈ X, ∀ u ∈ U, 0 ≤ Φ (w x u) ∧ Φ (w x u) ≤ M) →
        (∀ z, ∀ x ∈ X, ∀ u ∈ U, 0 ≤ Φ (hat z x u) ∧ Φ (hat z x u) ≤ M) →
        ∃ ω,
          let Y := kept (fun i : Entry X U Q => i.val.1) X (P.chosen ω)
          let T := kept (fun i : Entry X U Q => i.val.2) U (P.chosen ω)
          (∀ i ∈ P.chosen ω, ∀ k ∈ P.chosen ω, i.val.1 = k.val.1 ∨ i.val.2 = k.val.2 ∨
            H.Adj i.val.1 k.val.1 ∧ G.Adj i.val.2 k.val.2 → i = k) ∧
          Y.card = T.card ∧ |Y.card/n - time M (j+1)| ≤ (↑(j+1:ℕ))*sigma M ∧
          remaining H Y ((time M (j+1)+↑(j+1:ℕ)*sigma M)*H.maxDegree) ∧
          remaining G T ((time M (j+1)+↑(j+1:ℕ)*sigma M)*G.maxDegree) ∧
          fourth (hat ω) Y T n ≤ fourth w X U n + gamma M ∧
          fourth (hat ω) Y T n ≤ fourth w X U n + ε*gamma M ∧
          linesAndEdges H G U Y T P hat Φ n G.maxDegree M ε ω ∧
          linesAndEdges G H X T Y P (fun z => flip (hat z)) Φ n H.maxDegree M ε ω := by
  intro ε he
  obtain ⟨D,hD,h⟩ := lemma41_uniform ε he
  refine ⟨D,hD,?_⟩
  intro V W _ _ H G _ _ hc hd ho hl hu M n j hj X U heq hs hH hG Q hq hr ht hQ A _
    P hp ha w hat Φ hw hw' hm hR hΦ hΦ'
  obtain ⟨ω,a,b⟩ := h H G hc hd ho hl hu j hj X U ⟨heq,hs,hH,hG⟩ Q ⟨hq,hr,ht⟩ hQ
    A P hp ha w hat Φ ⟨hw,hw',hm,fun x hx u hu z z' e => hR x hx u hu z z'
      (fun i h₁ h₂ => e i (Board.mem_linked.mpr
        ⟨⟨(entry_spec i).1.1,h₁⟩,⟨(entry_spec i).1.2,h₂⟩⟩)),hΦ,hΦ'⟩
  refine ⟨ω,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact a.free
  · exact a.shape.1
  · exact a.shape.2.1
  · exact a.shape.2.2.1
  · exact a.shape.2.2.2
  · exact a.bound
  · exact b
  · exact ⟨a.rows.lines,a.rows.edges⟩
  · exact ⟨a.cols.lines,a.cols.edges⟩

end Paper02Audit
