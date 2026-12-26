# An area law for free fermions under strong local monitoring

Zirun Nie · Qiuzhen College, Tsinghua University · Version 3.0, 26 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Formal statements](lean/README.md) · [Kernel replay](lean/kernel-log.txt) · [Second version](https://github.com/GhoulRabbit/monitored-fermion-area-law/tree/v2.0) · [First version](https://github.com/GhoulRabbit/monitored-fermion-area-law/tree/v1.0)

## Area law under local monitoring

Free fermions obey an area law at strong monitoring. On a chain a ≥ 28h + 600ν suffices, with positive noise tolerance whenever a > 8h. Lean verifies the mean bound at stronger rates for a stochastic matrix limit.

Here a = μ + γ cos²(φ)/2, h bounds the norm of the deterministic interaction on each edge and ν bounds the sum of the squared norms of its Brownian coefficients. Assume a > 0. On a graph of maximum degree at most Δ, Δ ≥ 1, either of the following suffices.

* a ≥ 18 Δ h + 232 Δ² ν.
* a > 4 Δ h and (a − 4 Δ h)³ ≥ 336 Δ² ν a².

At Rényi orders below one half the graph estimate involves the shell sum of Theorem 1.3. This sum is bounded by a multiple of the boundary size on every fixed-dimensional lattice. For the whole system the mean entropy reaches any fixed positive tolerance in at most logarithmic time in the system size. The [question at every positive monitoring rate](https://openquantumproblems.com/p/B21) remains open here.

## Changes in version 3

The second version used a sufficient rate of 256 h + 8192 ν on the chain with noise. Assigning a sign to each active bond fixes the outgoing parities from the incoming ones. We then expand the deterministic terms separately and average the complex noise estimate over a circle. This gives a positive noise allowance at every rate strictly above the deterministic criterion.

The [Lean supplement](lean/README.md) verifies the mean entropy bound for arbitrary initial density matrices and any fixed time using a stochastic matrix limit. The thresholds in that result are a ≥ 32 Δ h + 512 Δ² ν on a graph or a ≥ 105 h/2 + 11025 ν/8 at degree at most two, with a > 0. The final declarations and their dependencies are in [Bond98Physical.log](lean/Bond98Physical.log). The stronger rates above, identification with a separately specified adapted solution, coherence, exponential moments and refined transients remain paper arguments.

## Reproduction

The [source manifest](lean/manifest.json) contains 600 Lean 4.19.0 modules in dependency order. See the [reproduction instructions](lean/README.md) for source checks, a fresh build and kernel replay. Run [check_rates.py](check_rates.py) with Python 3 to check the numerical inequalities using rational arithmetic. Running check.py, check_graph.py and check_modes.py in sequence gives [the exact finite tests](checks.txt). Compile paper.tex three times with XeLaTeX, Times New Roman and TeX Gyre Termes Math. [SHA256SUMS](SHA256SUMS) covers the release files.

The Acknowledgment in the paper describes my research decisions and the contributions of Astra, an AI assistant from OpenAI.

## Problem and version links

[Fava, Piroli, Bernard and Nahum, Section V.A](https://arxiv.org/abs/2407.08045) · [Paper page](https://ghoulrabbit.github.io/monitored-fermion-area-law/) · [Version 3.0](https://github.com/GhoulRabbit/monitored-fermion-area-law/tree/v3.0) · [Citation](CITATION.cff)

When does strong monitoring imply an area law for free fermions? For one mode per site we allow hopping, pairing, Hamiltonian Brownian noise and both diffusive and Poisson readout. For a positive readout rate a and bond bounds h on deterministic coupling and ν on noise variance, a chain admits any ν ≤ (a − 8h)³/(1344 a²) if a > 8h. The mean bound holds at every positive Rényi order on chains and fixed-dimensional lattices for arbitrary initial density matrices. At orders at least one half the exponential moment is controlled on general graphs of bounded degree under the corresponding graph criterion.

强监测下自由费米子的纠缠熵何时满足面积律？对开放链，正的读出率达到 28h + 600ν 即可。这里 h 是每条边的确定性耦合上界，ν 是噪声方差率上界。只要读出率严格超过 8h，就还允许一定强度的噪声。结论适用于任意初态和任意正的 Rényi 阶数。Lean 已核查较强读出条件下随机矩阵极限的平均熵界。

Zirun Nie. An area law for free fermions under strong local monitoring. Preprint, version 3.0, 26 December 2026. https://github.com/GhoulRabbit/monitored-fermion-area-law/tree/v3.0
