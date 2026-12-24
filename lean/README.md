# Lean proofs for the strong-monitoring estimates

These proofs accompany [version 2.0](../paper.pdf). They check implications from explicit mathematical data. The supplements of 23 December 2026 add estimates for recorded operators, the two-copy argument, entropy measurability and measurable selection of Majorana bases. The supplements of 24 December prove a normal form for limits of quadratic products, give a time discretization test for convergence and bound the mean entropy of every positive order in terms of cross-cut row moments and an amplified one-leg estimate. The estimates below also follow from bounds on finite histories at each time resolution. The construction of these histories for the stochastic equation remains in the paper.

## Rebuild

Use Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With elan, Git and Python 3.11 or later on PATH, run the following from the directory containing this file.

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 2 --report my-verification.txt
```

Alternatively, supply the pinned dependency builds on `LEAN_PATH` and pass the matching Lean executable with `--lean`. The verifier copies the proof sources into a fresh directory and rebuilds them with warnings as errors. It does not use prebuilt project objects. The ordinary library build is `lake build Monitoring`.

The [recorded run](verification.txt) lists hashes of 218 proof files and the aggregate import, with 1000 named theorems or lemmas and 327 named definitions, abbreviations, structures or inductive types. The audit runs `#print axioms` on those 1327 declarations and accepts only subsets of `propext`, `Classical.choice` and `Quot.sound`. Structure fields are hypotheses. Automatically generated declarations are outside the count.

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

## Entropy bound

[RecordMoment.lean](Monitoring/RecordMoment.lean) proves `Monitoring.trajectory_moment`. For a measurable record weight and measurable regional entropy of order a ≥ 1/2, the exponential of the entropy is integrable under the Born measure. Its integral is at most

    exp (2 |cut| boundaryPrice(q,x) + 2 |A| T).

Here |cut| counts boundary edges and |A| counts sites. The variable x in this statement is the input to `boundaryPrice`. The chain substitution is given by `chain_parameter`. A normalized physical law additionally has total Born mass one. Normalization of the law is unnecessary for this inequality.

## Proof and assumptions

* An unnormalized record vector is its coefficient matrix M across the region and the complement, including any spectator. The regional Gram matrix is M M†. The record weight is its trace. `spectralRenyi` uses natural logarithms and the entropy at a = 1 is defined by the Shannon sum.
* `polar_data` and `schmidt_spectrum` prove the singular value formula, also for rectangular and rank-deficient matrices. `physical_swap` identifies the product of quarter turns in the occupation basis with row exchange followed by a local phase on states of even parity. `even_swap_value` proves the exact weighted half-order identity.
* For an arbitrary M, `flag` stores regional parity in a spectator bit. Its Gram matrix is the average with the regional parity conjugate. Concavity of the trace of the square root is proved in [RootConcavity.lean](Monitoring/RootConcavity.lean). It yields `arbitrary_swap_value`. The pointwise proof uses a regional parity flag. The final construction below attaches a total parity bit at the input.
* `renyi_le_half` covers all real orders a ≥ 1/2. A tangent estimate at the rescaled spectral weights proves both power regimes and the logarithmic case. `renyi_swap` handles weight zero separately. `swap_integral` derives integrability and the integral bound from the density with respect to the reference measure.
* The component expansion and its prices for the flagged two-copy cost enter through `Marks`. The assignments to sites, edges and layers and the counting estimates enter through `Rooted`. These are explicit hypotheses. The proof supplies the integral comparison used by `swap_moment`.

## Transport along a component

[MarkTravel.lean](Monitoring/MarkTravel.lean) proves the transport and local price assertions in Section 7. The dimension, number of layers and site subsets can vary. Each copy uses the full occupation basis with an arbitrary finite spectator. The proof works with the matrix of the two-copy vector and its trace norm.

* [MajoranaEntries.lean](Monitoring/MajoranaEntries.lean) proves the Clifford relations for the concrete Jordan–Wigner matrices. In [SiteHamiltonian.lean](Monitoring/SiteHamiltonian.lean), `regional_conservation` proves commutation for the tensor square of a quadratic exponential with no term across the specified cut. [LocalOutcome.lean](Monitoring/LocalOutcome.lean) treats arbitrary complex diagonal responses at a site, including both occupation projections. Products and convergent limits preserve the relation.
* The two copies differ on a subset of sites. The projector `sector` fixes this subset. On such a sector the generator of any block acts only on sites where the two copies differ. The theorem `component_step` moves the generator across one projected layer. Linearity and passage to limits of the intertwining relation are in [Travel.lean](Monitoring/Travel.lean).
* A `MarkPath` gives the full odd label and its subset belonging to the component at each interface. Each layer commutes with the two-copy generator on its union of blocks. The output and input subsets equal the intersections of that union with the respective odd labels. These conditions allow the blocks to change between layers. `MarkPath.cut` splits the actual matrix product at any listed interface.
* `MarkPath.vanish` proves exact cancellation at an empty interface. `MarkPath.rotation` and `MarkPath.boost_bound` give the local trace norm bounds 2 and 2 exp(2 |t| d) respectively. Here d is the minimum number of odd edges of the component across all interfaces. In the second result a nonzero term has d ≥ 1. Both estimates compare inputs to the same remaining product of layers. The price bound is local to the chosen interface.

## Recorded operators and isolated sites

[FreshRecords.lean](Monitoring/FreshRecords.lean) proves the estimate of Section 2 for recorded matrices acting on either side of an arbitrary input. For each input vector v, suppose the squared norm of A(ω)v is integrable, with integral at most a times the squared norm of v. Impose the corresponding bound b for B. Both a and b are nonnegative and the matrices are measurable entry by entry. The theorem `record_pair_price` bounds the integrated trace norm of

    (A(ω) ⊗ I) M (B(ω) ⊗ I)†

by √(a b) times the trace norm of M. The spectator dimension is arbitrary. The argument treats rectangular input matrices and permits a or b to vanish. It uses two positive matrices from the polar decomposition of M, controls both traces by summing squared column norms, and optimizes a scalar inequality. The trace norm is measurable by the dual formula.

* `instrument_twin` gives the two-copy version with A and its entrywise conjugate. This is the action of A ⊗ A on the two-copy vector. The observation is shared by the two factors.
* `vectorBound.fresh` and `recordPrice.step` compose estimates over successive independent record spaces, including the integrability assertion, by Fubini's theorem for s-finite measures.
* `parity_price` proves contractivity of both parity projections. [OddDecay.lean](Monitoring/OddDecay.lean) and [TwinDecay.lean](Monitoring/TwinDecay.lean) give the isolated-site odd price exp(−(μ + γ cos² φ / 2) τ). The two-copy result uses the transpose on the right. These proofs assume the stated exponential amplitudes on the no-ring event of reference mass exp(−μ τ), with arbitrary on-site phases. They assume the two amplitudes have zero product on a ring. The decay follows from cancellation of the record increment and integration of a constant on that event.

## Grouping and the initial spectator

In [FamilyExpansion.lean](Monitoring/FamilyExpansion.lean), `grouped_history` starts with a finite sum of histories having prescribed final parity sectors. In each history the active regions form a disjoint partition of the final odd sites in the observed set. The commuting local exponentials are expanded in a common order. Each subset of marked components multiplies the sum of precisely the histories containing it. The empty subset is included when there is a history. In [GroupedRecords.lean](Monitoring/GroupedRecords.lean), `marks_of_histories` derives the decomposition, integrability and norm bounds required by `Marks` from joint prices on the grouped vectors.

[InitialBit.lean](Monitoring/InitialBit.lean) attaches a bit for the exclusive or of the regional and complementary parities before the record acts. For any propagator preserving total parity, `bit_through` identifies the evolved vector with the flagged output. Its regional Gram matrix agrees with the one for the pointwise flag. The spectator is carried unchanged through the record.

[HistoryMoment.lean](Monitoring/HistoryMoment.lean) proves `history_moment`. Its input is a measurable parity-preserving matrix field K, a finite labelled expansion of the lifted tensor square, the final partitions, measurability of the regional entropy and an integrated trace norm price for each grouped vector. If the latter prices are bounded by products of nonnegative component weights, the exponential moment at every specified real order a ≥ 1/2 is at most the exponential of the sum of those weights. The measured state and the Born measure come from the original K and the original input. The proof uses the initial spectator, the grouped expansion and the quarter-turn identity.

## Entropy of measurable matrix fields

The theorem [history_moment_measurable](Monitoring/MomentEntropy.lean) gives the same integrability and moment estimate as `history_moment` with the entropy measurability hypothesis removed. It suffices that every entry of K is measurable. The assumptions on parity, the labelled expansion and the joint prices are unchanged.

To see why this works, let M be the evolving coefficient matrix. The traces of the powers of M M† are polynomials in the entries of M and their conjugates. [MomentTrace.lean](Monitoring/MomentTrace.lean) identifies these traces with power sums of the eigenvalues. Normalizing by the record weight gives measurable power sums for the normalized spectrum. At weight zero the normalized coefficients are defined to be zero.

[MomentContinuous.lean](Monitoring/MomentContinuous.lean) approximates any continuous function on [0,1] uniformly by polynomials and sums over the finite spectrum. Apply this result to x ↦ xᵃ for a > 0, a ≠ 1, or to x ↦ x log x at a = 1. This proves measurability without choosing an ordering of the eigenvalues. The proof covers repeated eigenvalues and all positive orders, including those below one half. The moment bound above still requires a ≥ 1/2.

## Measurable selection of Majorana bases

For k sites let D(r) be diagonal in the occupation basis. Its entry at a set A of occupied sites is the product of rⱼ over j in A, with 0 ≤ rⱼ ≤ 1. Consider the matrices

    K = ‖K‖ U D(r) V†

where ‖K‖ is the operator norm on the Euclidean space of occupation amplitudes. Conjugation by each of U and V acts on the Majorana operators by a real orthogonal matrix. Both orientations are allowed.

[SelectionNormal.lean](Monitoring/SelectionNormal.lean) proves `Monitoring.Frame.measurable_majorana_form`. Assume the record field is entrywise measurable and almost every K is a limit of matrices of the displayed form. The theorem chooses U, V, their two orthogonal matrices and r simultaneously as measurable functions, with the equality holding on a common set of full measure. One Borel choice on matrix space works for all record fields. It also applies at K = 0 and when some ratios vanish.

The proof of [compact_lift](Monitoring/SelectionCompact.lean) constructs a measurable section of a continuous image of a nonempty compact metric space. Successive centres approach a common fibre with summable displacements. [SelectionFrame.lean](Monitoring/SelectionFrame.lean) proves compactness of the allowed changes of basis. [SelectionOccupation.lean](Monitoring/SelectionOccupation.lean) proves continuity of the parametrization. [SelectionScale.lean](Monitoring/SelectionScale.lean) handles the normalization of nonzero matrices and passage to limits.

## Normal form of a quadratic product

[FormSolved.lean](Monitoring/FormSolved.lean) proves `Frame.majorana_normal_form` for every finite number of modes. Let E denote the complex span of the Majorana operators. For an invertible matrix A, the assumption `regular A` says that both A and A† carry E into E by conjugation. The conclusion gives the two unitary changes of basis and the diagonal occupation factors displayed above.

The proof studies the action of A on E. If R is the matrix of this action, the Majorana anticommutation relations give RᵀR = I. The induced action of A†A has matrix R†R. Complex conjugation pairs its eigenvalues λ and 1/λ. The proof in [FormSpectrum.lean](Monitoring/FormSpectrum.lean), [FormPlane.lean](Monitoring/FormPlane.lean) and [FormFan.lean](Monitoring/FormFan.lean) removes one real orthogonal two-plane at a time, including when the remaining eigenvalues are all one. In each plane it chooses λ ≤ 1 and sets r = √λ. The corresponding creation operator multiplies the eigenvalue of A†A by λ. This constructs the occupation basis, including repeated singular values. [FormReduction.lean](Monitoring/FormReduction.lean) assembles the argument.

A word may contain either exponentials of finite complex linear combinations of Majorana pairs or a one-site diagonal operator whose entries depend on whether that site is empty or occupied. [SelectionSlice.lean](Monitoring/SelectionSlice.lean) and [SelectionNormalizer.lean](Monitoring/SelectionNormalizer.lean) check regularity for the invertible factors. For an occupation projection one of the diagonal entries vanishes. [SelectionProducts.lean](Monitoring/SelectionProducts.lean) replaces every zero entry by a common nonzero parameter and passes to the limit. Consequently `Frame.measurable_quadratic_normal_form` applies to any entrywise measurable matrix field approximated in mean square by almost everywhere finite words of this kind, provided the approximating fields are almost everywhere strongly measurable. No measurable choice of the word itself is required.

## Time discretization

[EnergySelect.lean](Monitoring/EnergySelect.lean) gives a sufficient test for the convergence used above. Write x for the current error in the Hilbert space of square-integrable matrices with the Hilbert–Schmidt norm. Let P be conditional expectation given the past at the current step. The error x is measurable with respect to this past. With step size h in (0,1], suppose that the next error has norm at most ‖x + v + w‖, where v is the increment due to propagation of x and w is the local error incurred on this step. [EnergyPast.lean](Monitoring/EnergyPast.lean) uses the following four bounds with a fixed c ≥ 0 and a step-dependent r ≥ 0.

| Quantity | Upper bound |
| --- | --- |
| ‖v‖² | c h ‖x‖² |
| ‖Pv‖² | c h² ‖x‖² |
| ‖w‖² | c h² + r |
| ‖Pw‖² | c h³ + h r |

The component of v + w perpendicular to the past has zero inner product with x + P(v + w). This prevents a factor of order √h in the growth of the squared error. Steps with h = 0, such as projections at fixed jump times, may be inserted whenever they do not increase the error norm.

Suppose the initial error vanishes, the total time is at most T, the mesh is at most δ, and the sum of the r terms is at most R. Applying [the grid estimate](Monitoring/EnergyGrid.lean) with coefficients 4c and 4R bounds the terminal squared error by

    exp((1 + 8c) T) · 8 (c δ T + R).

Thus the error tends to zero as δ and R tend to zero. [EnergyCompare.lean](Monitoring/EnergyCompare.lean) passes from the Hilbert–Schmidt norm to the maximum absolute entry used in the selection proof. It also treats comparison against an intermediate scheme whose convergence is supplied separately. In `Frame.local_grid_normal_form` the endpoint error is measured directly against the target field.

## The low-order comparison for arbitrary inputs

Fix a cut with m sites on the left and n on the right, and set k = m + n > 0. Represent an input by a rectangular complex matrix X with tr(XX†) = 1. Its second index allows a finite reference system. The output on record ω has unnormalized amplitudes K(ω)X. All expectations in the comparison below use the measure with density tr(KXX†K†) relative to the reference measure.

[FlipLaw.lean](Monitoring/FlipLaw.lean) derives normalization of this law from the entrywise identity ∫K†K = I and integrability of those entries. [FlipMain.lean](Monitoring/FlipMain.lean) assumes a measurable Majorana normal form and an amplified one-leg estimate with constant T > 0. The latter, defined in [FlipTransfer.lean](Monitoring/FlipTransfer.lean), bounds the integral of a trace norm after a single Majorana insertion and partial trace over the physical sites. It allows every input matrix on the physical system tensored with a spectator of dimension 2k. Verifying this estimate for the physical evolution remains a separate step.

Put ε = min(1, √(2k) T). Let N be the mean number of occupied output modes in the selected frame on one record, and let R be the sum of the k singular ratios in the normal form. Two estimates hold.

* `Sector.first_moment` gives E[max(N,R)] ≤ k ε. The maximum is taken before integration. [FlipCost.lean](Monitoring/FlipCost.lean) controls both terms by the same sum of row norms. A witness constructed from ρ = XX† has trace norm √(2k) tr(ρ) by [FlipWitness.lean](Monitoring/FlipWitness.lean). Its partial trace reads a whole row at once by [FlipReadout.lean](Monitoring/FlipReadout.lean).
* For 0 < b ≤ 1/2, `Sector.entropy_transfer` gives E[S_b(output)] ≤ E[S_b(vacuum)] + 6k ε^b. The comparison state is column ∅ of the output frame, reshaped at the same cut. Its entropy is averaged with the input's record law. [ClipPowers.lean](Monitoring/ClipPowers.lean) proves trace subadditivity for the relevant matrix powers. [ClipRatio.lean](Monitoring/ClipRatio.lean) bounds the cost of replacing a general output by that column. [SectorBlocks.lean](Monitoring/SectorBlocks.lean) makes the sum of weights at a fixed Majorana degree independent of the chosen frame. [SectorAverage.lean](Monitoring/SectorAverage.lean) then bounds its integral by the number of words of that degree. These estimates control the tails without a separate integrability assumption on either entropy.

`Sector.uniform_frame` selects one measurable frame for all normalized inputs with a fixed reference index type and all orders in this range, assuming almost-sure membership in the closure of the normal forms. The next step controls this vacuum entropy using the cross-cut correlations of the actual output.

## Entropy from the restricted covariance

The next estimate eliminates the comparison state from the hypotheses. Consider the cut after the first m sites in the occupation basis, with n sites to its right. Each record has an actual output Z = K(ω)X. For a left Majorana index i, let rᵢ be the Euclidean norm of the vector with entries Im tr(γᵢ γⱼ ZZ†) / tr(ZZ†) over the right Majorana indices j. On a zero-weight record use rᵢ = 0.

For the vacuum of a Majorana frame, [CovBlock.lean](Monitoring/CovBlock.lean) realizes the full correlation matrix as a projection after the affine change C = (I + iΓ)/2. Its compression to the left has eigenvalues in pairs q and 1 − q, where 1/2 ≤ q ≤ 1. The argument includes the eigenspace at 1/2. In the local occupation basis determined by these pairs, [CovBalance.lean](Monitoring/CovBalance.lean) and [CovWeights.lean](Monitoring/CovWeights.lean) give a recurrence for the eigenvalues of the reduced density matrix. Adding occupation i multiplies an eigenvalue by (1 − qᵢ)/qᵢ. Normalization fixes the empty weight at ∏ᵢ qᵢ, even when some other weights vanish. Thus the entropy is a sum of binary entropies, one per pair. [CovProduct.lean](Monitoring/CovProduct.lean) handles orders other than one. [CovShannon.lean](Monitoring/CovShannon.lean) treats the von Neumann case directly and collects the identities in `Covariance.vacuum_all`.

For an arbitrary input, [CovError.lean](Monitoring/CovError.lean) bounds the squared Frobenius distance between the two cross-cut correlation matrices by 8N on every positive-weight record. Here N counts excitations in the selected output frame. This connects the vacuum formula to the row norms of the actual output.

Let α > 0 and b = min(α, 1/2). Suppose the record operators satisfy the completeness condition, belong almost surely to the closure of the Majorana normal forms and obey the amplified estimate with T > 0. If E[∑ᵢ rᵢ^(2b)] ≤ 2H, then [CovMain.lean](Monitoring/CovMain.lean) gives

    E[S_α(output)] ≤ (D_b / 2^(2b)) H + (D_b + 6) k ε^b,

where D_b = 2^b/(1 − b) for b < 1/2 and D_(1/2) = 2. This statement holds for every normalized amplitude matrix with a finite reference index. The proof derives the measurable frame and integrability of the entropies. Bounds on the row moment H and the one-leg constant T for the physical dynamics are separate inputs.

## Cut entropy from local histories

For each left Majorana index, consider a single finite expansion of its entire vector of unnormalized moments with the right Majoranas. The summands are complex matrices. A term has a terminal history, a bond count d and a visit count v. In [RawBook.lean](Monitoring/RawBook.lean) the integrated trace norm of each matrix is bounded by its history mass times z^d q^v R. Here z and q are discounts in [0,1]. The local budget and the terminal condition give a total history mass at most one.

For a spatial expansion take R = 1. Every term either has d at least the distance of the source from the other side, or has q^v ≤ T. [RawBound.lean](Monitoring/RawBound.lean) uses one trace-norm test for the full vector. Thus [RawSpatial.lean](Monitoring/RawSpatial.lean) bounds the Born mean of a row norm at distance j by max(z^j, T). For the temporal expansion the identity must hold for each auxiliary matrix, R is its trace norm and every term must have q^v ≤ T. [RawTemporal.lean](Monitoring/RawTemporal.lean) then gives the amplified one-leg estimate. Positivity of each matrix and independence of the terms are unnecessary.

Write δ(a) = min(1, 2a), A(a) = coefficient a and

    H(m,x,y) = ∑_{j=1}^m max(x^j,y) ≤ x/(1−x) + m y    (0 ≤ x < 1, y ≥ 0).

Under completeness and almost-sure membership in the closure of the Majorana normal forms, [PureAction.lean](Monitoring/PureAction.lean) and the accompanying lemmas establish the preservation of a frame vacuum up to a scalar, allowing the zero output. For such an input and a > 0, [PureArea.lean](Monitoring/PureArea.lean) gives

    E[S_a] ≤ A(a) H(m, z^δ(a), T^δ(a)).

This estimate requires the spatial expansions and T ≥ 0. For a normalized arbitrary amplitude on k = m + n > 0 sites add the temporal expansions and take T > 0. With b = min(a,1/2) and ε = min(1,√(2k) T), [RawArea.lean](Monitoring/RawArea.lean) gives

    E[S_a] ≤ A(b) H(m, z^(2b), T^(2b)) + (D_b + 6) k ε^b.

Both estimates apply to the first m sites in occupation order. The compact geometric upper bound on H needs z < 1. The finite sum remains valid at z = 1.

## Transfer from an approximating sequence

[LimitArea.lean](Monitoring/LimitArea.lean) passes the required moment estimates through convergence in measure, allowing the Born weights to change. The histories may change with the resolution. Uniform constants suffice, and no expansion of the limiting instrument is assumed. [LimitComplete.lean](Monitoring/LimitComplete.lean) derives completeness of a measurable limit from mean-square convergence of complete approximations. In [LimitMain.lean](Monitoring/LimitMain.lean), the grid estimates, admissible finite products, completeness and the corresponding history hypotheses at every resolution imply the two displayed bounds for the limit.

## Remaining hypotheses

For the continuous monitoring equation one must still construct the fields and prove the local moment bounds for the actual random increments, including the approximation of time-dependent coefficients and the treatment of random clock records. The grid and product theorems above specify how these inputs imply the measurable normal form.

The finite histories, their geometric labels and joint bounds on each grouped exterior sum remain inputs to the entropy moment estimate. The stochastic equation, the change of fermionic ordering for a general region, verification of the product and grid hypotheses for the physical equation, mixed differences, exterior resummation, history enumeration, fixed-word operator comparison, exterior minor estimates, the construction and bounds of the required component families for the physical model and one-site asymptotics are treated in the paper. The formal coverage of the main results is partial.
