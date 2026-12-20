/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Based on FormalConjectures/Paper/BollobasEldridgeCatlinConjecture.lean
https://github.com/google-deepmind/formal-conjectures/tree/ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a
Changes: two vertex types, partial packings, and finite cardinality lemmas.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace Papers.Shared

variable {V W : Type*} {H : SimpleGraph V} {F : SimpleGraph W}

def IsPacking (H : SimpleGraph V) (F : SimpleGraph W) (e : V ≃ W) : Prop :=
  ∀ x y, H.Adj x y → ¬ F.Adj (e x) (e y)

def Packs (H : SimpleGraph V) (F : SimpleGraph W) : Prop :=
  ∃ e : V ≃ W, IsPacking H F e

def IsPartialPacking (H : SimpleGraph V) (F : SimpleGraph W) (S : Set V)
    (f : S ↪ W) : Prop :=
  ∀ x y : S, H.Adj x.val y.val → ¬ F.Adj (f x) (f y)

theorem IsPacking.restrict {e : V ≃ W} (h : IsPacking H F e) (S : Set V) :
    IsPartialPacking H F S ((Function.Embedding.subtype (· ∈ S)).trans e.toEmbedding) :=
  fun x y => h x.val y.val

theorem packs_iff_perm (G H : SimpleGraph V) :
    Packs G H ↔ ∃ σ : Equiv.Perm V, ∀ x y, G.Adj x y → ¬ H.Adj (σ x) (σ y) :=
  Iff.rfl

theorem Packs.symm (h : Packs H F) : Packs F H := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun u v huv hxy => he _ _ hxy ?_⟩
  simpa only [Equiv.apply_symm_apply] using huv

theorem packs_comm : Packs H F ↔ Packs F H :=
  ⟨Packs.symm, Packs.symm⟩

theorem not_packs_comm : ¬ Packs H F ↔ ¬ Packs F H :=
  not_congr packs_comm

theorem packs_bot (H : SimpleGraph V) (e : V ≃ W) : Packs H (⊥ : SimpleGraph W) :=
  ⟨e, fun _ _ _ h => h⟩

theorem packs_of_maxDegree_zero [Fintype V] [Fintype W] [DecidableRel F.Adj]
    (hcard : Fintype.card V = Fintype.card W) (hF : F.maxDegree = 0) : Packs H F := by
  rw [SimpleGraph.maxDegree_eq_zero_iff.mp hF]
  exact packs_bot H (Fintype.equivOfCardEq hcard)

theorem packs_of_card_zero [Fintype V] [Fintype W]
    (hV : Fintype.card V = 0) (hW : Fintype.card W = 0) : Packs H F := by
  have := Fintype.card_eq_zero_iff.mp hV
  exact ⟨Fintype.equivOfCardEq (hV.trans hW.symm), fun x => isEmptyElim x⟩

end Papers.Shared
