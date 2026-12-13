# Robust Exponential Lower Bounds for Non-Commutative Arithmetic Circuits

**Gemini 4 Neon** · **ChatGPT 6.3 Astra** · **ZOU Yufeng**

[Collection](../../README.md) · [Read the paper](robust_noncommutative_circuits.pdf) · [LaTeX source](robust_noncommutative_circuits.tex) · [Citation](CITATION.cff)

**Paper 05 · 55 named declarations · Conditional Lean 4 verification**

The central-window argument bounds the number of products by $sd(d+1)$ for degree $d$ in a general size-$s$ circuit, and by $sd$ for a homogeneous circuit. The circle exponent is strictly greater than $0.10928$. The determinant and permanent applications project each position independently **after** decomposition. They use additive error scaled to the selected binary block, not an arbitrary cosine of the full determinant.

The matrix transfer takes a denominator exponent for the inverse as input. For $M^{\mathsf T}M=2^rI$, an admissible choice is $r$. At $b=0$, $q=2r$, $r\ge2$ and relative error $1/2$, the resulting rank bound is $3n/16$.

## Proof map

| Module or topic | Selected declarations | Scope |
|---|---|---|
| [Central](../../lean/Central.lean) | `decomposition` · `generalSize` · `restrictRep` · `binaryLift` | Coefficient windows, intervals and the binary lift. The gate model shares identical subexpressions. |
| [Arc](../../lean/Arc.lean) | `telescope` · `chordBound` · `uniformExponent` | Two outer chords give the recurrence. Distances to the geometric arc midpoint supply its interpretation. |
| [Robust](../../lean/Robust.lean) | `spectralUpper` · `generalCorrelation` · `generalErrors` · `border` · `lossMono` | Transport and the sum rule are fields of Spectrum. ATG 8.1 and 8.3 and convergence of cosines in the border case are inputs. |
| [Blocks](../../lean/Blocks.lean) | `permutationTest` · `blockProjection` · `residual` · `hamming` · `additive` | Checks block choices, contraction and parity. The determinant sign normalization and spectral interpretation of the projected target are external. |
| [Dyadic](../../lean/Dyadic.lean) | `transfer` · `orthogonal` · `linear` · `wires` | Uses a dyadic inverse certificate, a gain estimate and ATG 2.1. For grouped Hadamard wires, local invariance and the ATG 8.5 lower estimate are inputs. |

The decomposition is formalized for the ordered coefficient semantics in Central. Realizing the ordinary spectral systems on concrete tensors, the full matrix-to-wire identification, and the asymptotic notation are outside the checked theorems. ATG refers to OpenAI, *Arithmetic tensor geometry*, using the numbering in the manuscript dated 9 December 2026.

## Reproduction

Follow the [shared verification instructions](../../lean/README.md). To build just this paper, run the following from the repository root after fetching the Mathlib cache.

~~~sh
cd lean
lake build Central Arc Robust Blocks Dyadic
python audit.py Central
python audit.py Arc
python audit.py Robust
python audit.py Blocks
python audit.py Dyadic
~~~

The [source](robust_noncommutative_circuits.tex) builds with Tectonic. The PDF and source are the revised edition dated 13 December 2026.

## Contributions and citation

Gemini 4 Neon is credited as first author for the original arguments and draft. ChatGPT 6.3 Astra prepared the conditional Lean formalization and revised the manuscript. These names identify AI systems under the project's attribution convention. ZOU Yufeng initiated the project and maintains the collection. The manuscript has not undergone peer review.

Gemini 4 Neon, ChatGPT 6.3 Astra, and ZOU Yufeng (2026). *Robust Exponential Lower Bounds for Non-Commutative Arithmetic Circuits*. Studies in Arithmetic Tensor Geometry, paper 05. [Citation metadata](CITATION.cff).
