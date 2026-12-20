# Attribution and notices

The original Lean formalization and verification scripts are licensed under the [Apache License, Version 2.0](LICENSE).

Two modules adapt work released under the [Apache License, Version 2.0](LICENSES/Apache-2.0.txt). Both files retain the original copyright notices and identify the changes made for this project.

## Graph packing

Copyright 2026 The Formal Conjectures Authors.

[Packing.lean](Papers/Shared/GraphTheory/Packing.lean) adapts the packing definition from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a/FormalConjectures/Paper/BollobasEldridgeCatlinConjecture.lean). The adaptation allows the graphs to have different vertex types. It also adds a definition of partial packing and lemmas about the cardinalities of finite sets.

## Sauer–Spencer theorem

Copyright 2026 The Formal Conjectures Authors.

Copyright 2026 Wentao Li.

[SauerSpencer.lean](Papers/Shared/GraphTheory/SauerSpencer.lean) adapts [Wentao Li's proof in FCPalomar](https://github.com/VictorLiwentao/fc-palomar-proofs/blob/b452164b17ccd6ed00110e9610a3cc023611d326/FCPalomar/SauerSpencer/Solution.lean). The adaptation narrows the imports, uses the packing definition above and handles graphs on different finite vertex types of equal cardinality.

## Build dependencies

Lean, Mathlib and the other build dependencies remain subject to their respective licenses.
