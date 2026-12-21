# Lean proofs for the strong-monitoring estimates

These proofs accompany [version 2.0](../paper.pdf). They check implications from explicit mathematical data. The construction of the data from a monitored stochastic evolution is in the paper.

## Rebuild

Use Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With elan, Git and Python 3.11 or later on PATH, run the following from the directory containing this file.

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 2 --report my-verification.txt
```

Alternatively, supply the pinned dependency builds on `LEAN_PATH` and pass the matching Lean executable with `--lean`. The verifier copies the proof sources into a fresh directory and rebuilds them with warnings as errors. It does not use prebuilt project objects. The ordinary library build is `lake build Monitoring`.

The [recorded run](verification.txt) lists hashes of 42 proof files and the aggregate import, with 146 named theorems or lemmas and 38 named definitions or abbreviations. The audit runs `#print axioms` on those 184 declarations and accepts only subsets of `propext`, `Classical.choice` and `Quot.sound`. Structure fields are hypotheses. Automatically generated declarations are outside the count.

## Reading the statements

All names below are in namespace `Monitoring`. The paper uses site labels 1 through L. The finite chain in Lean uses 0 through L−1. Its discount z equals 1/u, so the spatial denominator in the two conventions is related by z^δ/(1−z^δ) = 1/(u^δ−1). The variable x in the graph count plays the role of the activity in the graph expansion.

| Entry point | Inputs supplied by the paper | Verified implication |
| --- | --- | --- |
| [history_bound](Monitoring/History.lean), [Rooted.bound](Monitoring/Rooted.lean) | A prefix-free family of finite histories with bounds on the cost of successive choices | The total cost bound, including restarts with a different first-step budget |
| [deterministic](Monitoring/Deterministic.lean), [graph_white and chain_white](Monitoring/Prices.lean), [initial_layer](Monitoring/Layers.lean) | Rate inequalities and the scalar block prices | The small-time deterministic inequality, explicit white-noise choices and the initial fractional interval |
| [Expansion.row and Expansion.coherence](Monitoring/Expansion.lean) | The grouped record maps, integral estimates, reach alternatives and Born identity | A direction chosen after the record, an expected Euclidean row estimate and the two coherence discounts |
| [entropy_from_projection](Monitoring/Compression.lean), [binary_bound](Monitoring/BinaryEntropy.lean) | A Hermitian compression of a projection with the indicated cross block | The spectral entropy functional is bounded by the sum of row powers, including order one |
| [area_law and product_area_law](Monitoring/AreaLaw.lean) | Per-row expansions, a cut, a covariance projection, reach and integrability | The Gaussian chain estimate with explicit constants, including zero initial contribution |
| [graph_area](Monitoring/GraphArea.lean) | A restarted exploration at each boundary crossing and assignments of the same components to their sources | The graph bound with the shell correction, which vanishes from the expression at orders at least one half |
| [Marks.estimate](Monitoring/Marks.lean), [swap_moment](Monitoring/Swap.lean) | An expansion by compatible families of marks, the swap comparison, and the two kinds of rooted search | The product bound and the order-one-half exponential moment in Proposition 7.2 |
| [real_transport](Monitoring/Transport.lean) | A cost at the interface of minimum occupancy, coverage of each layer, and a rooted exploration | The bound in Lemma 7.3 for each fixed input |
| [opposite_signs and compare_vectors](Monitoring/CompressionTest.lean), [occupation_moment](Monitoring/Generating.lean) | Scalar norm comparisons from compression, comparisons with fixed words, each word's transport bound, and change of measure | The two-sign estimate, subset generating identity and exponential occupation moment in Proposition 8.2 |
| [two_copy_bound](Monitoring/TwoCopy.lean) | Fixed-word tests, actual row powers, projection, squared deviation controlled by occupations, Schmidt comparison and integrability | Exponential tilt, mean excitation count, entropy of the auxiliary Gaussian state and transfer to the small-order entropy bound (8.7) |
| [one_leg](Monitoring/OneLeg.lean), [exterior_mean](Monitoring/ExteriorMean.lean), [arbitrary_bound](Monitoring/Arbitrary.lean) | Singular data, an orthogonal pairing, row integrals, degree bounds from exterior powers and the stated moment, covariance and Schmidt inputs | Separate intermediate inequalities and the alternative criterion of Section 9 |

The implication in [two_copy_bound](Monitoring/TwoCopy.lean) takes the fixed-word estimates as fields of `Tests`. The construction and use of the marked components in the proof of [real_transport](Monitoring/Transport.lean) are distinct steps. Likewise, the hypotheses of `Occupations` in [TailBound](Monitoring/TailBound.lean) include the two mean inequalities used by the alternative argument.

The stochastic equation, local norm and permutation arguments, graph encoding, actual reconstruction of the grouped expansion, Gaussian preservation, identification of entropy with its covariance formula, physical swap, conservation and motion of marks, the singular basis and its measurable choice, fixed-word operator comparison, exterior minors, Schmidt comparison, and the one-site asymptotics are proved in the paper. The Lean development does not formalize the stochastic process itself.
