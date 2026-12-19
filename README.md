# An area law for free fermions under strong local monitoring

Zirun Nie · Qiuzhen College, Tsinghua University · 19 December 2026 · Version 1.0

[Paper](paper.pdf) · [Source](paper.tex) · [Fixed version](https://github.com/GhoulRabbit/monitored-fermion-area-law/tree/v1.0) · [Research page](https://ghoulrabbit.github.io/monitored-fermion-area-law/) · [Checks](check.py)

## Is there a rigorous area law for monitored free fermions at strong monitoring?

Yes for the single-flavor chain specified here. The question is posed in [Fava, Piroli, Bernard and Nahum, Sec. V.A](https://arxiv.org/abs/2407.08045). For nearest-neighbor deterministic or white-noise hopping and sufficiently strong diffusive or Poisson occupation measurements, the expected conditional entanglement satisfies an area law at every positive Rényi order, including the von Neumann entropy.

For occupation-basis initial vectors the bound holds uniformly in time. Arbitrary mixed Gaussian inputs contribute an exponentially decaying transient. For ordinary deterministic hopping of amplitude J, a sufficient per-site rate for projective readout alone is greater than 8|J|. These are sufficient rates. The weak-monitoring part of [problem B21](https://openquantumproblems.com/p/B21) remains open.

## How are correlations estimated after conditioning?

The proof bounds the average absolute coherence directly. Retaining the measurement records cancels the Born normalization. Local parity then selects one connected set of spacetime cells. Summing its exterior restores a normalized quantum instrument. A complex parameter on each bond controls the contribution of a whole interval of Brownian hopping.

## 监测下的自由费米子能严格证明面积律吗？

一维单组分自由费米子在足够强的局域监测下，平均轨迹纠缠熵满足面积律。证明覆盖确定跃迁、白噪声跃迁、连续读出和泊松投影。任意混合高斯初态的附加项随时间指数衰减。弱监测情形仍待解决。

## Verification

Run `python check.py` with standard Python 3 for the exact finite checks, including all 8,192 patterns in the two-layer experiment. The continuous-time estimates are proved in the paper. Compile `paper.tex` twice with XeLaTeX using Times New Roman and TeX Gyre Termes Math.

The author set the research objective and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the problem, reviewed the literature, developed the proofs and wrote the paper and the verification program.

## Citation

Zirun Nie (2026). *An area law for free fermions under strong local monitoring*. Version 1.0. https://github.com/GhoulRabbit/monitored-fermion-area-law/tree/v1.0
