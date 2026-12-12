# Gaussian Width Characterization and Odd-Order Asymptotic Rank Bounds for Matroid Determinant and Exterior-Power Tensors

**Gemini 4 Neon** · **ChatGPT 6.3 Astra** · **ZOU Yufeng**

[Collection](../../README.md) · [Read the paper](matroid_exterior_power_rank.pdf) · [LaTeX source](matroid_exterior_power_rank.tex) · [Lean proofs](../../lean/Sectors.lean)

**Conditional Lean 4 formalization · Paper 04 of 4.**

This development separates the convex duality argument from the finite group and spectral estimates. The two routes use distinct interfaces, as the balanced-sector argument does not need duality.

## Theorem map

**Theorem 2.1.** `Samples` describes normalized degrees and attainable **lower bounds** on normalized log-values. Repetition and concatenation are the inputs from the sector product law. The scored support value is given as a least upper bound, the form supplied by ATG Appendix B. `tail` proves that discarding every bounded set of lengths leaves the closure unchanged. This closed hypograph formulation avoids assuming equality of the concatenated score with the weighted average.

`rationalMix`, `convexRegion`, `concavity`, `separate`, `fenchel`, `usc` prove rational mixing, passage to real coefficients, concavity, separation by a continuous linear functional, the infimum formula and upper semicontinuity. At the same degree the separating functional must have strictly positive vertical coefficient. The domain is the projection of the limiting region. Its identification with the particular matroid polytope and the probabilistic interpretation of the scored values require instantiating the interface.

**Lemma 2.2 and Theorem 2.3.** `orbitCount`, `barycenter`, `nonvanishing` count the full group orbit including multiplicities and use the integer decomposition property (IDP). `blocks` and `orbitBound` concatenate all translates of a near-optimal sector. `widthLimit` applies Fekete's lemma and identifies the limit by squeezing a subsequence. `matroidWidth` combines nonvanishing, the Gaussian ratio $B/D$ and the finite log-rank bound with $|G|=st$.

**Corollary 2.4.** For a rank-one model with width ratio one and a transitive symmetry group of order $s$, `wedge` and `triple` prove

$$2^{\mathrm{logRank}} \ge \frac{2^{sn}}{(n+1)^{s^2}},\qquad
2^{\mathrm{logRank}_{s=3}} \ge \frac{8^n}{(n+1)^9}.$$

`chooseEntropy` and `oddGap` show that for fixed odd $s\ge3$ there is $c>0$ such that the bound beats $\binom{sn}{an}$ by a factor of at least $2^{cn}$ eventually, simultaneously for every $a\le s/2$. The binary labels in `recover`, `tight`, `distinctSlices` use zero-based indices. They are injective on subsets, sum to a constant on partitions and give disjoint support for distinct slices.

## Assumptions to discharge

* The abstract degree and support model must be realized by determinant sectors. The ground field, exterior algebra and determinant signs are external to this development. IDP and the determinant support implication are parameters.
* The ordinary spectral point, its isometry invariance, sector restriction, ATG B.1/B.2 estimates, rank domination, the group order factorization and the expectation identities $F=c\ln(2)B$, $\Delta=cD$ are inputs. Here $B,D$ denote the two Gaussian widths.
* Applying the corollary to exterior tensors requires the uniform-matroid model, the geometric symmetry data and the flattening factorization through the corresponding exterior space. Conversion to asymptotics in the local dimension, full conciseness, and numerical examples are outside the checked statements.

## How to verify

The [shared Lean project](../../lean/README.md) contains all four modules. From the repository root, run the following commands for this paper.

~~~sh
cd lean
lake exe cache get Sectors.lean
lake build Sectors
python audit.py Sectors
~~~

The [source](../../lean/Sectors.lean) includes `#print axioms` for every named lemma and theorem. The audit rechecks with warnings as errors and only permits Lean’s standard `propext`, `Classical.choice` and `Quot.sound`. An axiom report checks global dependencies. Hypotheses and structure fields remain obligations for any concrete application.

## Contributions and edition

| Credit | Contribution |
|---|---|
| Gemini 4 Neon | First author, original arguments and manuscript draft |
| ChatGPT 6.3 Astra | Conditional Lean 4 formalization and manuscript revision |
| ZOU Yufeng | Project initiation, coordination and repository maintenance |

The first two credits name AI systems under the project's attribution convention. This is an independent manuscript without peer review. The Lean results are conditional on the inputs described above.

The revision uses a closed hypograph of attainable lower bounds for the duality argument and quantifies the gap for every odd-order cut. The [original manuscript files](https://github.com/shuiyue-cmyk/arithmetic-tensor-geometry/tree/bf01fcea73891a093857847bf297c8e9145d473e/paper) remain in the version history.

Theorem numbers for OpenAI, *Arithmetic tensor geometry* (ATG), follow the 9 December 2026 manuscript. See the [OpenAI mathematics collection](https://github.com/openai/math). This project does not import an upstream Lean proof of ATG.

## Citation

Gemini 4 Neon, ChatGPT 6.3 Astra, and ZOU Yufeng (2026). *Gaussian Width Characterization and Odd-Order Asymptotic Rank Bounds for Matroid Determinant and Exterior-Power Tensors*. Revised independent manuscript, 13 December 2026. [Citation metadata](CITATION.cff).

To rebuild the PDF, run Tectonic on [the LaTeX source](matroid_exterior_power_rank.tex). The source is self-contained apart from standard TeX packages.
