# Lean 4 proof library

[Paper catalogue](../CONTENTS.md) · [Collection home](../README.md)

All modules share a single Lake project. The Lean toolchain and Mathlib are pinned to v4.36.0. The counts include auxiliary lemmas.

| Paper | Module | Named declarations | Main external inputs |
|---|---|---:|---|
| [01](../papers/01-approximate-stabilizer-rank/README.md) | [Stabilizer](Stabilizer.lean) | 12 | Injection, partial trace, stabilizer normal form and planar spectral estimates |
| [02](../papers/02-crossing-network-rigidity/README.md) | [Rigidity](Rigidity.lean) | 18 | Spectral inequalities, local unitary realization and the border rank model |
| [03](../papers/03-catalytic-approximate-slocc/README.md) | [Catalysis](Catalysis.lean) | 17 | A common spectral measure, correlation tests and the concrete tensor model |
| [04](../papers/04-matroid-exterior-power-rank/README.md) | [Sectors](Sectors.lean) | 32 | Sector realization, integer decomposition, spectral and Gaussian inputs |

## Reproduce the checks

Install Git, Lean via elan, and Python 3.10 or later. Starting at the repository root, run

~~~sh
cd lean
lake exe cache get Stabilizer.lean Rigidity.lean Catalysis.lean Sectors.lean
lake build
python audit.py
~~~

To check just the third manuscript from the lean directory, use

~~~sh
lake build Catalysis
python audit.py Catalysis
~~~

The audit re-elaborates the selected files with warnings treated as errors. It checks the dependency reports for the named theorems and lemmas against the allowed global axioms (propext, Classical.choice and Quot.sound). All theorem parameters and structure fields remain part of the hypotheses. See each paper's linked guide before interpreting its results.
