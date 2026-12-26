# Strong local monitoring of free fermions

This is the Lean 4.19.0 supplement to version 3 of [An area law for free fermions under strong local monitoring](../paper.pdf). The statements here concern mean entropy at the signed thresholds. The paper also proves stronger rates by separating the deterministic insertions from the noise.

## Principal theorems

[Monitoring.Bond.physical_area](BondMultiPhysical.lean) constructs one complete instrument that works simultaneously for every finite reference space, every normalized input, and every positive Rényi order, at any prescribed real time t ≥ 0. [Monitoring.Bond.density_area](BondMultiStates.lean) gives the conclusion directly for every positive matrix of trace one. [BondMultiDensity](BondMultiDensity.lean) identifies the conditional spectrum with the ordinary partial trace in the occupation order that places the subsystem first. [BondMultiStateCosts](BondMultiStateCosts.lean) checks normalization of its eigenvalues outside a null set and integrability of the entropy.

For k = m + n > 0 and β = min(α, 1/2) the decay rate c is a β log(21/20) / 3. The perimeter counts crossing edges. The arbitrary-input estimate on any chain, including disconnected subgraphs and arbitrary subsystems, is

    E Sα ≤ areaConstant(β) · perimeter + memoryConstant(β) · k · exp(−c t).

[BondMultiDecay](BondMultiDecay.lean) gives the positive constants. Physical positions are encoded by an injection of the k occupation labels into the k chain positions, with incident endpoints at distance at most one. [BondMultiChain](BondMultiChain.lean) accounts for the two sides of every crossing and charges a separate temporal term for capped distances.

For a graph, [BondMultiShell](BondMultiShell.lean) gives graphPrice as the boundary price plus the exact geometric shell sum. The spatial contribution is 14.49 times the perimeter when α ≥ 1/2, and it vanishes for the whole system at every order. When 0 < α < 1/2 each left site contributes a multiple of (20/21) raised to its distance times 2α/(1−2α). Sites disconnected from the right have zero such weight. Thus a uniform bound on the shell sum per crossing yields the area law at low orders.

## Inputs

Each clock has rate μ ≥ 0. Independent slabs have length 1/(2a), with a positive, preceded by an initial interval of duration t minus the total length of the full slabs. [BondMultiAtTime](BondMultiAtTime.lean) computes these lengths, including zero complete slabs. [BondMultiPrepend](BondMultiPrepend.lean) allows arbitrary independent complete evolution before the full slabs. The initial interval uses the same family of physical devices without any rate restriction.

[BondMultiDevice](BondMultiDevice.lean) allows a nonempty finite array of channels per interval, with an independent Wiener coordinate for each channel. Unused channels may have zero coefficient. A diffusive occupancy readout has strength γ ≥ 0 and phase φ. The sum of γ cos² φ / 2 per site plus μ is at least a. A deterministic single-site potential may have two distinct bounded measurable energies. An edge matrix is a Hermitian combination of Majorana pairs with locally integrable coefficients, consisting of on-site terms and hopping or pairing on that edge. Its norm is controlled by a bounded measurable function. The sums of drift controls and squared noise controls per edge at each time are bounded by h and ν. [BondMultiRates](BondMultiRates.lean) transfers these pointwise aggregate bounds to interval averages.

For a graph of degree at most Δ ≥ 1 the sufficient threshold is a ≥ 32 Δ h + 512 Δ² ν. An alternative for degree at most two is a ≥ 105 h / 2 + 11025 ν / 8. The one-dimensional Wiener process is given by joint measurability and ordinary independent Gaussian increments on a probability space. [BondMultiBrownian](BondMultiBrownian.lean) uses a Gaussian coordinate of variance 1/2 multiplied by the square root of twice the duration.

## Verified transitions

[BondMultiCounts](BondMultiCounts.lean), [BondMultiTimes](BondMultiTimes.lean), [BondMultiLights](BondMultiLights.lean), [BondMultiKernel](BondMultiKernel.lean) and [BondMultiObserved](BondMultiObserved.lean) construct the Poisson counts, uniform event times, sorted clocks, independent Wiener channels and unweighted binary outcomes. The conditional reference law carries one counting coordinate per ring. The mixture is σ-finite. [BondMultiChoice](BondMultiChoice.lean) and [BondMultiMeas](BondMultiMeas.lean) give common versions at the random times.

[BondMultiKinetic](BondMultiKinetic.lean) handles an on-site term and hopping term driven by the same Gaussian coordinate without commutation. [BondMultiNet](BondMultiNet.lean), [BondMultiCharge](BondMultiCharge.lean) and [BondMultiClockRows](BondMultiClockRows.lean) handle arbitrary interleavings of marked blocks and the exterior instrument. [RowGraphLimit](RowGraphLimit.lean) builds the actual single-copy covariance rows. [BondMultiSplice](BondMultiSplice.lean) gives the independent prefix maps from product measures. [BondMultiTrajectory](BondMultiTrajectory.lean) and [BondMultiActual](BondMultiActual.lean) apply the bounds to the products at the actual ordered clocks. [RefineAveraged](RefineAveraged.lean) compares the nested products at all resolutions. The resulting theorem has no independent layer-price, port-expansion, whole-grid comparison or prescribed limiting matrix hypotheses.


[BondMultiEulerMatrix](BondMultiEulerMatrix.lean) identifies the spectral Euler gate with its matrix polynomial, including the drift −|w|² H²/2 − i a₀ H and noise w H. [RefineProbe](RefineProbe.lean) writes the simultaneous Euler update as a sum of stochastic and drift increments, all at the same left endpoint, with exact projection increments at the ordered clock events. [RefineSimEnd](RefineSimEnd.lean) bounds both mixed and self Gram errors on arbitrary finite event histories. [BondMultiSimPhysical](BondMultiSimPhysical.lean) averages over the true Poisson times and concatenates all slabs. [BondMultiIto](BondMultiIto.lean) supplies the simultaneous Itô sums. The split exponentials, the one-channel-at-a-time Euler rule, and the simultaneous left-endpoint sums converge in matrix L² to the same instrument.

## Scope

The stochastic object in these statements is defined through convergence of the explicit left-endpoint sums at each prescribed terminal time. Its identification with an independently specified adapted solution of the stochastic integral equation remains a separate analytic step. The paper's mixed-noise criteria (including a ≥ 28 h + 600 ν on the chain), the lower deterministic threshold a > 4 Δ h, coherence and exponential-moment claims, and the improved transients for special initial states are outside the scope of these new end-to-end theorems.

## Reproduction

[Bond98Physical.log](Bond98Physical.log) prints the exact terminal theorem signatures and axiom dependencies. [Bond98Continuum.log](Bond98Continuum.log), [RefineAudit.log](RefineAudit.log) and [RowAudit.log](RowAudit.log) cover intermediate results. The [manifest](manifest.json) gives the 600 modules in dependency order. We checked each source against compiled dependencies using Lean and mathlib 4.19.0. [checks.json](checks.json) records digests and diagnostics for the extension. We replaced a redundant proof of AlmostPaired.refresh with an import and rebuilt the 20 affected modules. The two downstream audit outputs remained byte for byte identical.

We also ran [kernel.py](kernel.py) on the compiled modules. The [log](kernel-log.txt) reports six consecutive groups. Each group imports its external prerequisites and already checked prerequisites, reads the objects for that group as data, and replays safe declarations through Lean.Environment.replay. Repeated declarations must agree in type, universe parameters and value. New axioms are rejected. Columns after PASS give the position within the group, object name, number of replayed declarations and number of exact duplicates. Unsafe and partial compiler declarations are excluded. This replay and the individual compilation records are separate from a complete clean build.

Run `python verify.py --hashes` for the source hashes, dependency order and saved audit checks. With a full mathlib 4.19.0 build on the Lean search path, `python verify.py --lean /path/to/lean --jobs 1 --kernel` compiles every module in a fresh temporary directory, checks the designated axiom reports and repeats the kernel run. For instance, from a matching mathlib checkout use `lake env python /path/to/lean/verify.py --kernel`. Omit `--kernel` to stop after compilation and the axiom checks.
