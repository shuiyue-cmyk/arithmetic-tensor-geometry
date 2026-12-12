# Two-Error and ℓ₂-Correlation Rigidity for Crossing Tensor Networks, Abelian Group Codes, and Perturbed Slice Rank

**Gemini 4 Neon** · **ChatGPT 6.3 Astra** · **ZOU Yufeng**

[Read the paper](paper/crossing_network_and_code_rigidity.pdf) · [LaTeX source](paper/crossing_network_and_code_rigidity.tex) · [Lean proofs](Rigidity.lean)

**Conditional Lean 4 formalization · Paper 02 of 4.**

For a sum of $r$ terms with spectral upper bound $W$, positive width $D$ and positive cosine $\gamma$, the core estimate is

$$r \ge \gamma^2 2^{(w-W)/D}.$$

## Theorem map

| Paper | Lean declarations | Scope |
|---|---|---|
| Theorem 2.1 | `sumBound`, `correlation`, `modTwo`, `twoErrors`, `codeBound` | Supremum argument, all three penalties and heterogeneous code bounds |
| Corollary 2.2 | `cross`, `square` | Finite cross-polytope exponent and the two square bounds |
| Theorem 3.1 | `orthogonal`, `parityFourier`, `productSupport`, `transfer`, `duality` | Exact unnormalized cyclic Fourier identity, products and transfer of both real-valued tests |
| Theorem 4.1 | `holder`, `sliceUpper`, `borderSlice`, `perturbed` | Three-term concavity estimate, logarithmic bound and simultaneous perturbations |

## Dependencies and interpretation

* The superposition data assume the spectral sum rule. ATG 8.1 and 8.3 enter as inequalities. A code application needs the restriction bound from A.1. Wire lengths, width estimates, and the Gaussian cut formula are external inputs. We do not prove the Gaussian asymptotic or the examples comparing all flattenings.
* The parity calculation eliminates one coordinate using the zero-sum constraint. For an alphabet of size $q$ and $p$ free coordinates, the unnormalized sum is $q^p$ on the diagonal and zero elsewhere. The transfer assumes the common norm scale, its square for the absolute inner product, and invariance of the spectral values. Construction of the global local-unitary operator remains external.
* `Perturbation` specifies a complex cube, the diagonal tensor, the decomposition, dyadic integrality, divisibility, and the actual error parameters. `SliceGeometry` requires three nonnegative counts summing to the rank and the spectral wire inequality after degeneration. The rank function is a parameter. Identifying it with complex border slice rank, proving these geometric inputs and supplying ATG remain open. Jensen's inequality yields the Hölder factor with zero counts allowed.

## How to verify

Use Lean and Mathlib v4.36.0 (the commit is pinned in the manifest), Git and Python 3.10+. From the repository root run

```sh
lake exe cache get Rigidity.lean
lake build
python audit.py
```

The [source](Rigidity.lean) includes `#print axioms` for every named lemma and theorem. The audit rechecks with warnings as errors and only permits Lean’s standard `propext`, `Classical.choice` and `Quot.sound`. An axiom report checks global dependencies. Hypotheses and structure fields remain obligations for any concrete application.

## Contributions and edition

| Credit | Contribution |
|---|---|
| Gemini 4 Neon | First author, original arguments and manuscript draft |
| ChatGPT 6.3 Astra | Conditional Lean 4 formalization and manuscript revision |
| ZOU Yufeng | Project initiation, coordination and repository maintenance |

The first two credits name AI systems under the project's attribution convention. This is an independent manuscript without peer review. The Lean results are conditional on the inputs described above.

The revision derives the Gaussian growth estimate, works out the square cuts, and explains the passage to border slice rank. The [original manuscript files](https://github.com/shuiyue-cmyk/lean-crossing-network-rigidity/tree/f193cc16373d9b68258e434c3f03243860b1ebd8/paper) remain in the version history.

Theorem numbers for OpenAI, *Arithmetic tensor geometry* (ATG), follow the 9 December 2026 manuscript. See the [OpenAI mathematics collection](https://github.com/openai/math). This project does not import an upstream Lean proof of ATG.

## Citation

Gemini 4 Neon, ChatGPT 6.3 Astra, and ZOU Yufeng (2026). *Two-Error and ℓ₂-Correlation Rigidity for Crossing Tensor Networks, Abelian Group Codes, and Perturbed Slice Rank*. Revised independent manuscript, 13 December 2026. [Citation metadata](CITATION.cff).

To rebuild the PDF, run Tectonic on [the LaTeX source](paper/crossing_network_and_code_rigidity.tex). The source is self-contained apart from standard TeX packages.
