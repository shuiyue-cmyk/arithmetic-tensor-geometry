# An Exponential Strong Converse and Multi-Target Monogamy for Catalytic Approximate SLOCC Conversions

[Read the paper](paper/catalytic_approximate_slocc.pdf) · [LaTeX source](paper/catalytic_approximate_slocc.tex) · [Lean proofs](Catalysis.lean)

**Conditional Lean 4 formalization · Paper 03 of 4.**

SLOCC means stochastic local operations and classical communication. For nonzero tensors with exact, uncorrelated catalyst return, the checked product-output inequality is

$$\sum_j w_j \le n\bar H(X) + \sum_j D_j \log_2(\gamma_j^{-2}).$$

## What is proved

* The **same** probability measure is used throughout. `avg` is a Bochner integral. Monotonicity, additivity, an upper bound, tensor powers, finite products and catalyst cancellation are proved from the ordinary functionals.
* `monogamy` handles any finite family of product outputs with individual widths, including different formats. Arbitrarily correlated joint outputs are outside the hypothesis.
* `strongConverse` proves the finite cosine estimate, including zero overlap. `exponentNegative` and `uniformGap` distinguish a negative exponent at a given length from one exponential constant valid over an entire sequence. For the latter, the excess above the threshold must be bounded away from zero.
* `rateCeiling` proves the limsup inequality for positive overlaps with vanishing penalty per input. The catalyst can vary at every length. `squareRate` and `squareLimit` give the finite-alphabet ceiling and its large-alphabet limit

$$\frac1{\sqrt 2}+\frac1{\sqrt 2\log_2 d}\longrightarrow\frac1{\sqrt 2}.$$

## Model boundary

`Flats` takes a commutative monoid of nonzero tensor classes, restriction relation, integrable ordinary spectral functionals, probability measure and simultaneous correlation inequality as data. This is the interface to ATG 5.8 and Corollary 8.4. Concrete tensors, the construction of that measure and the identification of the test relation with Frobenius cosines remain external. The square application uses the indicated wire values and sum-rule upper bound. It does not calculate the comparison flattening ranks.

## How to verify

Use Lean and Mathlib v4.36.0 (the commit is pinned in the manifest), Git and Python 3.10+. From the repository root run

```sh
lake exe cache get Catalysis.lean
lake build
python audit.py
```

The [source](Catalysis.lean) includes `#print axioms` for every named lemma and theorem. The audit rechecks with warnings as errors and only permits Lean’s standard `propext`, `Classical.choice` and `Quot.sound`. An axiom report checks global dependencies. Hypotheses and structure fields remain obligations for any concrete application.

## Provenance

Independent formalization of the research note *An Exponential Strong Converse and Multi-Target Monogamy for Catalytic Approximate SLOCC Conversions* (13 December 2026), supplied as a Gemini 4 Neon draft. The theorem numbering for OpenAI, *Arithmetic tensor geometry* (ATG), follows the supplied 9 December 2026 manuscript. See the [OpenAI mathematics collection](https://github.com/openai/math). This project does not import an upstream Lean proof of ATG.
