module

public import Papers.Paper02.Sharp.Design
public import Papers.Paper02.LocalPacking
public import Papers.Paper02.Polynomial

@[expose] public section

noncomputable section
namespace Papers.Paper02

open scoped Classical
theorem theorem71 : Theorem71 :=
  ⟨Sharp.constant,by norm_num [Sharp.constant],Sharp.sharp_at_constant⟩

theorem mainPartII : MainPartII := mainPartII_of_sharp theorem71

/-- Both absolute constants work simultaneously. -/
theorem theorem12 : Theorem12 := theorem12_of_local_and_sharp theorem13 theorem71

theorem explicit_constants :
    GlobalAt (1/100000) ∧ NonpackingAt (10^10) ∧ LocalAt (1/100000) ∧ SharpAt (10^10) :=
  ⟨local_at_constant.global,
    Sharp.sharp_at_constant.nonpacking (by norm_num [Sharp.constant]),
    local_at_constant,Sharp.sharp_at_constant⟩

theorem all_theorems : Theorem12 ∧ Theorem13 ∧ Theorem14 ∧ Theorem71 :=
  ⟨theorem12,theorem13,theorem14,theorem71⟩

theorem all_results :
    Theorem12 ∧ Theorem13 ∧ Theorem14 ∧ Theorem71 ∧
    Lemma31 ∧ Lemma32 ∧ Lemma33 ∧ Lemma41 ∧ Lemma51 :=
  ⟨theorem12,theorem13,theorem14,theorem71,lemma31,lemma32,lemma33,lemma41,lemma51⟩

end Papers.Paper02
