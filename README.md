# Trace-Norm Loss and Relative-Entropy Production in Classical and Quantum Channels

This Lean development formalizes Ryan Kielhorn's [published version 2 paper, 14 August 2026](https://doi.org/10.5281/zenodo.21933087). It concerns finite classical channels and finite-dimensional quantum channels that preserve a faithful reference state.

## Mathematical scope

The 221 compared declarations cover the published results in Sections 2 through 9:

- The sharp universal trace-norm loss bound in terms of the minimum binary relative entropy, its attained finite-law envelope on the stated range from zero up to but not including two, and the recovered-mass refinement. The proof constructs the rotated recovery map and establishes complete positivity, trace preservation, fixed-reference recovery and the finite complete-positive/Kraus representation.
- The matrix Bogoliubov-Kubo-Mori integral and local entropy expansion, the tangent coefficient hierarchy, and the exact unital-qubit coefficient formula including its limiting least-singular direction.
- The strongly convex binary-input optimization under the stated nondegeneracy hypotheses, its unique interior optimum for reference mass strictly between zero and one and positive overlap, boundary and optimizer classifications, and equivalent covariance and maximal-correlation expressions.
- The revealed Potts mixture and finite-alphabet optimization, including its exact flag distribution, parity-dependent optimizers and finite frontier.
- The finite classical convex formulation, normalization and feasibility constraints, quantitative deficit and reset bounds, and the identity endpoint.
- The primitive nonunital qubit family, its actual quantum channel realization, separation from the tangent coefficient and almost-dephasing limit.
- Composition, tensor-product enhancement and heterogeneous and repeated tensor bounds. The finite real hyperbolic expression is stated for positive least singular values; a separate theorem proves equality to one for both coefficients when a nonempty product of unital qubit channels has a zero least-singular-value factor.

The proof objects use actual finite laws, density matrices and channel maps. The mathematical assumptions in the theorems are expressed as hypotheses, not introduced as additional axioms. No general nonunital coefficient formula is claimed.

## Reproduction

The pinned versions are Lean 4.36.0-rc2 and Mathlib commit `69552756cd8a2d2d48763cf7279fd814d6a1224d`.

```sh
lake build TraceNormV2Solution
```

The 71 proof modules are imported by `TraceNormV2Solution.lean`. The independent `TraceNormV2Challenge.lean` defines the canonical statement surface with 221 intentional theorem placeholders. No definition is a proof hole. The Challenge is not imported by the Solution. The exact declaration list is in `comparator.json`; `formalization.yaml` maps each target to its proof source.

A clean local native replay of all proof modules, the separate Challenge, and the integrated Solution passed. The 221 named Solution axiom reports use only `propext`, `Quot.sound`, and `Classical.choice`. The unmodified stock comparator's statement and axiom phases passed. Its two local kernel launches could not execute because the environment denied the required sandbox namespace; hosted Palomar mechanical verification is a separate gate and is not claimed here. The manual workflow uses the standard pinned Palomar preflight procedure.

## Attribution

The source is the published version 2 paper and its bibliography. The mathematical background includes the recovery inequalities of Sutter, Berta and Tomamichel, binary divergence bounds of Fedotov, Harremoës and Topsøe, the monotone metric framework of Lesniewski and Ruskai, the Potts semigroup analysis of Gu and Polyanskiy, and the finite-dimensional Choi representation theorem. Their mathematical inputs are credited and are not assumed as extra Lean axioms.

The Lean formalization was substantially AI-assisted using OpenAI ChatGPT under the author's direction. Kernel verification is the evidence for the formalized statements. This is not a claim of novelty, human peer review, or official registry acceptance.
