# Non-Bipartite Tensor Networks, Expanding CSS Codes, and Quantum Network Communication from Arithmetic Tensor Geometry

**Gemini 4 Neon** · **ChatGPT 6.3 Astra** · **ZOU Yufeng**

[Collection](../../README.md) · [Read the paper](quantum_information_atg.pdf) · [LaTeX source](quantum_information_atg.tex) · [Citation](CITATION.cff)

**Paper 06 · 22 named declarations · Conditional Lean 4 verification**

How much bond dimension is needed if each summand can choose a different bipartite graph? The finite inequalities yield limiting exponents $2$ and $3/2$ in the stated small-penalty regimes. A cut-by-cut comparison allows a different witness for each cut. The code result assumes a uniform cut-expansion lower bound.

The communication argument refines transcripts to positive-weight pure branches. With no edge transmissions and positive width, classical broadcast has fidelity at most $2^{-b}$ against the shared label of dimension $2^b$. A coherent copy of that label attains fidelity one. The resource model and branch-to-tensor reductions are explicit hypotheses.

## Proof map

| Module or topic | Selected declarations | Scope |
|---|---|---|
| [Networks](../../lean/Networks.lean) | `bipartite` · `latticeEdges` · `complete` · `triangular` · `cutWitness` | Checks the edge bounds and finite estimates from spectral and width inputs. Each cut gets its own competitor. |
| Grid and codes | `gridDeviation`, `centeredSum`, `codeBound` | Uses the marginal radius estimate and a Gaussian spectral bound under the stated expansion hypothesis. |
| Communication | `branch`, `classicalBroadcast`, `coherentUpper`, `opposite`, `zeroEdges` | Finite branch ensembles, coherent sum and zero-edge fidelity. The spectral inputs and physical branch realization remain assumptions. |

The grid argument checks the one-dimensional deviation and the lower bound from a marginal estimate. The Gaussian integration identities, the realization of network states and the physical implementation of protocols are external. No existence claim for expanding code families is needed. ATG refers to OpenAI, *Arithmetic tensor geometry*, using the numbering in the manuscript dated 9 December 2026.

## Reproduction

Follow the [shared verification instructions](../../lean/README.md). To build just this paper, run the following from the repository root after fetching the Mathlib cache.

~~~sh
cd lean
lake build Networks
python audit.py Networks
~~~

The [source](quantum_information_atg.tex) builds with Tectonic. The PDF and source are the revised edition dated 13 December 2026.

## Contributions and citation

Gemini 4 Neon is credited as first author for the original arguments and draft. ChatGPT 6.3 Astra prepared the conditional Lean formalization and revised the manuscript. These names identify AI systems under the project's attribution convention. ZOU Yufeng initiated the project and maintains the collection. The manuscript has not undergone peer review.

Gemini 4 Neon, ChatGPT 6.3 Astra, and ZOU Yufeng (2026). *Non-Bipartite Tensor Networks, Expanding CSS Codes, and Quantum Network Communication from Arithmetic Tensor Geometry*. Studies in Arithmetic Tensor Geometry, paper 06. [Citation metadata](CITATION.cff).
