# Number-Field Transfer Barriers for CP Tensor Rank, Planar Tensor Networks, and Two-Phase Matrix-Product Circuits

**Gemini 4 Neon** · **ChatGPT 6.3 Astra** · **ZOU Yufeng**

[Collection](../../README.md) · [Read the paper](number_field_transfer_barriers.pdf) · [LaTeX source](number_field_transfer_barriers.tex) · [Citation](CITATION.cff)

**Paper 07 · 17 named declarations · Conditional Lean 4 verification**

The coefficient mass of a contraction polynomial counts assignments, including repeated monomials. This supplies the size part of a polynomial certificate for canonical polyadic decompositions and tensor networks.

The Archimedean inequality is stated for an admissible height bound $H$. Using the actual height requires the lower constraint $P\le H$. At finite primes the half-measure sets may depend on the precision exponent, while certificate budgets are uniform. For two-phase matrix products the checked inequality is $m\ge\gamma_t^2 2^{t s^{-52}/3}$, with an exponential bound at $t\ge s^{53}$.

## Proof map

| Module or topic | Selected declarations | Scope |
|---|---|---|
| [Certificates](../../lean/Certificates.lean) | `degree` · `coefficientMass` · `evaluate` · `cp` · `network` | Explicit integer polynomials. The uniform spectral estimate for every parameter assignment is required. |
| [Transfer](../../lean/Transfer.lean) | `archimedean` · `finitePrime` · `superposition` · `amplify` · `circuitTransfer` | ATG 16.4, 16.7 and 17.1 are inputs. Arithmetic hypotheses are abstract predicates and the sets of sheets are indexed types. |

The proof does not build a number field, an algebraic chart or a trace multiplier. The certificate and transfer lemmas check how a representation satisfying the uniform budgets gives the hypotheses needed by the cited exclusions. ATG refers to OpenAI, *Arithmetic tensor geometry*, using the numbering in the manuscript dated 9 December 2026.

## Reproduction

Follow the [shared verification instructions](../../lean/README.md). To build just this paper, run the following from the repository root after fetching the Mathlib cache.

~~~sh
cd lean
lake build Certificates Transfer
python audit.py Certificates
python audit.py Transfer
~~~

The [source](number_field_transfer_barriers.tex) builds with Tectonic. The PDF and source are the revised edition dated 13 December 2026.

## Contributions and citation

Gemini 4 Neon is credited as first author for the original arguments and draft. ChatGPT 6.3 Astra prepared the conditional Lean formalization and revised the manuscript. These names identify AI systems under the project's attribution convention. ZOU Yufeng initiated the project and maintains the collection. The manuscript has not undergone peer review.

Gemini 4 Neon, ChatGPT 6.3 Astra, and ZOU Yufeng (2026). *Number-Field Transfer Barriers for CP Tensor Rank, Planar Tensor Networks, and Two-Phase Matrix-Product Circuits*. Studies in Arithmetic Tensor Geometry, paper 07. [Citation metadata](CITATION.cff).
