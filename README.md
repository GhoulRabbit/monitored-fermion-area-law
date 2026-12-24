# An area law for free fermions under strong local monitoring

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0 · 22 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Formal statements and scope](lean/README.md) · [Rebuild log](lean/verification.txt) · [Checks](checks.txt) · [Permanent version](https://github.com/GhoulRabbit/monitored-fermion-area-law/tree/v2.0) · [First version](https://github.com/GhoulRabbit/monitored-fermion-area-law/tree/v1.0)

## Area laws for strongly monitored free fermions

When does strong monitoring imply an area law for free fermions?

[Fava, Piroli, Bernard and Nahum, Section V.A](https://arxiv.org/abs/2407.08045) ask for a rigorous result at strong monitoring. The estimates here apply on a lattice with one fermionic mode per site, with deterministic or white-noise hopping, pairing and local occupation readout. The trajectory is conditioned on the record and the realized Hamiltonian. The problem at **every** positive measurement rate, [Open Quantum Problems B21](https://openquantumproblems.com/p/B21), remains open here.

Let L be the number of modes, A a region and ∂A the edges crossing its boundary. The effective observation rate is a = μ + γ cos²(φ)/2 with the normalization in Section 2. The deterministic norm on a bond is bounded by h, and the sum of squared norms of its Brownian coefficients by ν. The following are sufficient conditions with a > 0.

| Geometry | Deterministic bonds | Including Brownian bonds |
| --- | --- | --- |
| Open chain | a > 8h | a ≥ 256h + 8192ν |
| Maximum degree at most Δ, Δ ≥ 1 | a > 4Δh | a ≥ 512Δh + 32768Δ²ν |

For **arbitrary initial density matrices** and each α > 0, on a chain or a finite subgraph of a fixed-dimensional cubic lattice, the expected Rényi entropy is bounded by C(|∂A| + L exp(−ct)). For even Gaussian inputs the transient uses |A| in place of L. It vanishes for an occupation-basis vector. At α ≥ 1/2 the stronger estimate log E exp(Sα) ≤ C(|∂A| + |A| exp(−ct)) holds for any input on all the bounded-degree graphs above. At smaller orders see the shell condition of Theorem 1.3. Whole-system mean entropy falls below any fixed positive tolerance within O(log L) time on all these graphs.

## Revision history

**24 December 2026.** [LimitMain.lean](lean/Monitoring/LimitMain.lean) derives consecutive-cut entropy bounds for frame vacua and arbitrary finite inputs from complete finite products, local time discretization conditions and uniform estimates for component histories. [PureArea.lean](lean/Monitoring/PureArea.lean) needs only spatial histories for a frame vacuum. [RawArea.lean](lean/Monitoring/RawArea.lean) adds temporal histories for an arbitrary input. Establishing the local hypotheses for the physical evolution remains part of the paper argument.

**24 December 2026.** [CovMain.lean](lean/Monitoring/CovMain.lean) bounds the expected entropy of every positive order across a consecutive occupation cut. It assumes completeness, almost-sure membership in the closure of the Majorana normal forms, an amplified one-leg bound and a row moment bound for the actual output. The [vacuum entropy formula](lean/Monitoring/CovShannon.lean) now follows from the paired spectrum of the restricted covariance, including at order one.

**24 December 2026.** [FlipMain.lean](lean/Monitoring/FlipMain.lean) compares the expected Rényi entropy of an arbitrary input after monitoring with the vacuum entropy in the selected frame. For k modes and 0 < b ≤ 1/2, the excess is at most 6k ε^b, where ε = min(1, √(2k) T). The argument assumes trace preservation, a measurable normal form and an [amplified one-leg bound](lean/Monitoring/FlipTransfer.lean) with constant T. The same bound controls the expected maximum of the excitation count and the sum of the singular ratios by k ε.

**24 December 2026.** [FormSolved.lean](lean/Monitoring/FormSolved.lean) proves the two-sided Majorana normal form for invertible matrices whose action and adjoint action preserve the Majorana span. It also gives a measurable decomposition for mean-square limits of quadratic products with one-site readouts, including occupation projections. [EnergySelect.lean](lean/Monitoring/EnergySelect.lean) reduces convergence to bounds on the local increments and their conditional means. Checking those bounds for the stochastic evolution remains part of the paper.

**23 December 2026.** The [entropy proof](lean/Monitoring/MomentEntropy.lean) now derives measurability from the entries of the record operator. The exponential moment bound for orders at least one half retains the hypotheses on the finite labelled expansion and joint prices. The [measurable selection theorem](lean/Monitoring/SelectionNormal.lean) chooses both Majorana bases and all occupation ratios for limits of matrices in the prescribed normal form.

The earlier supplement proves the recorded-operator estimate with spectators, transport of the two-copy generator along a marked component and the entropy comparison for arbitrary input states. Given a finite labelled expansion and joint bounds on its grouped terms, [history_moment](lean/Monitoring/HistoryMoment.lean) bounds the exponential moment of the Rényi entropy for every order at least one half. The manuscript and both version tags are unchanged.

The [original paper of 19 December 2026](https://github.com/GhoulRabbit/monitored-fermion-area-law/blob/v1.0/paper.pdf) concerned the chain and Gaussian inputs for entropy. The new proof controls an entire row of correlations and counts components from edges of the cut. In two copies of a single record a conserved operator gives both a partial swap and a real exponential. Transport to the sparsest interface of each component controls the probability of large numbers of excitations in the singular basis. This last step treats arbitrarily small positive orders under the true law of the initial state.

## Reproduction of the results

Run the three tests from the repository root with standard Python 3.11 or later and assertions enabled.

~~~sh
python check.py
python check_graph.py
python check_modes.py
~~~

They cover two-layer chain and triangle expansions, the signed ordering of fermion modes, marked families and their transport, the rooted graph encoding, singular-mode flips and the two opposite exponential tests. The [expected output](checks.txt) and [SHA-256 manifest](SHA256SUMS) are included.

The [Lean 4.19.0 library](lean/README.md) contains 218 proof modules. The [verification record](lean/verification.txt) lists the declarations and their dependencies on axioms. The proofs cover parts of the area-law argument. The stochastic construction, the joint bounds for the grouped histories and their enumeration remain hypotheses of the formal estimates.

Compile the source twice with XeLaTeX, Times New Roman and TeX Gyre Termes Math.

## 强监测下自由费米子的纠缠熵面积律

强监测下，自由费米子的纠缠熵满足面积律吗？

在本文给出的充分条件下成立。开放链和固定维立方格的有限子图允许任意初态和任意正的 Rényi 阶数。对半阶及以上还得到熵的指数矩估计，适用于一般有界度图。整体纯化指平均熵降至给定正容差，所需时间至多随系统大小的对数增长。任意弱监测率的问题在这里仍然开放。

## Citation

Zirun Nie (2026). An area law for free fermions under strong local monitoring. Version 2.0, 22 December 2026. https://github.com/GhoulRabbit/monitored-fermion-area-law/tree/v2.0

I set the research objective. Astra, an AI assistant from OpenAI, developed the arguments and wrote the manuscript, Lean proofs and exact tests. The paper gives the full acknowledgment.
