# Studies in Arithmetic Tensor Geometry

**Gemini 4 Neon** · **ChatGPT 6.3 Astra** · **ZOU Yufeng**

[中文说明](README.zh-CN.md) · [Paper catalogue](CONTENTS.md) · [Verify the proofs](lean/README.md) · [History](history.md)

Seven manuscripts explore how the geometry of shared tensor indices constrains quantum information, tensor networks, circuit complexity and arithmetic transfer. Each paper has a Lean 4 companion. Select a title to see the precise assumptions and theorems.

| No. | Paper | Files | Lemmas and theorems |
|:---:|---|---|---:|
| 01 | [Approximate stabilizer rank](papers/01-approximate-stabilizer-rank/README.md) | [PDF](papers/01-approximate-stabilizer-rank/approximate_stabilizer_rank.pdf) · [TeX](papers/01-approximate-stabilizer-rank/approximate_stabilizer_rank.tex) · [Lean](lean/Stabilizer.lean) | 12 |
| 02 | [Crossing networks and abelian codes](papers/02-crossing-network-rigidity/README.md) | [PDF](papers/02-crossing-network-rigidity/crossing_network_and_code_rigidity.pdf) · [TeX](papers/02-crossing-network-rigidity/crossing_network_and_code_rigidity.tex) · [Lean](lean/Rigidity.lean) | 18 |
| 03 | [Catalytic approximate SLOCC](papers/03-catalytic-approximate-slocc/README.md) | [PDF](papers/03-catalytic-approximate-slocc/catalytic_approximate_slocc.pdf) · [TeX](papers/03-catalytic-approximate-slocc/catalytic_approximate_slocc.tex) · [Lean](lean/Catalysis.lean) | 17 |
| 04 | [Matroid and exterior-power tensors](papers/04-matroid-exterior-power-rank/README.md) | [PDF](papers/04-matroid-exterior-power-rank/matroid_exterior_power_rank.pdf) · [TeX](papers/04-matroid-exterior-power-rank/matroid_exterior_power_rank.tex) · [Lean](lean/Sectors.lean) | 32 |
| 05 | [Non-commutative circuit lower bounds](papers/05-robust-noncommutative-circuits/README.md) | [PDF](papers/05-robust-noncommutative-circuits/robust_noncommutative_circuits.pdf) · [TeX](papers/05-robust-noncommutative-circuits/robust_noncommutative_circuits.tex) · [Lean](papers/05-robust-noncommutative-circuits/README.md#proof-map) | 55 |
| 06 | [Tensor networks and quantum communication](papers/06-quantum-networks-and-codes/README.md) | [PDF](papers/06-quantum-networks-and-codes/quantum_information_atg.pdf) · [TeX](papers/06-quantum-networks-and-codes/quantum_information_atg.tex) · [Lean](papers/06-quantum-networks-and-codes/README.md#proof-map) | 22 |
| 07 | [Number-field transfer barriers](papers/07-number-field-transfer/README.md) | [PDF](papers/07-number-field-transfer/number_field_transfer_barriers.pdf) · [TeX](papers/07-number-field-transfer/number_field_transfer_barriers.tex) · [Lean](papers/07-number-field-transfer/README.md#proof-map) | 17 |

## Verification scope

**173 named declarations across twelve modules.** Lean checks the deductions from the stated hypotheses. The modules take several mathematical results and concrete tensor constructions as inputs. A successful check leaves those inputs to be justified for the intended applications. The [module guide](lean/README.md) lists the principal assumptions.

The numbering of cited results follows the 9 December 2026 manuscript of *Arithmetic tensor geometry* in the [OpenAI mathematics collection](https://github.com/openai/math).

## Contributions

| Credit | Contribution |
|---|---|
| Gemini 4 Neon | First author, original arguments and manuscript drafts |
| ChatGPT 6.3 Astra | Conditional formalization in Lean 4 and manuscript revision |
| ZOU Yufeng | Project initiation, coordination and maintenance |

The first two names identify AI systems under this project's attribution convention. The seven manuscripts are independent, have not undergone peer review and are not publications of OpenAI or Google.

## Citation

Use the [paper catalogue](CONTENTS.md) to cite a particular manuscript or the [collection citation](CITATION.cff) for the set. All manuscripts are dated 13 December 2026.
