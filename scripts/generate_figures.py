"""Generate 3 publication-grade vector figures for ARR-2026-70T922KQ6294MT24 (v2)."""

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), constrained_layout=True)

    # Panel (a): Sharp truncation bound vs v1 Lemma 7.3
    s = np.linspace(0.05, 1.0, 200)
    ax1.plot(s, 2.0 * (1.0 - s), color="#c0392b", lw=2.0, ls="--",
             label=r"v1 Lemma 7.3: $2\|f\|_\infty(1-s)$")
    ax1.plot(s, 1.0 * (1.0 - s), color="#1f618d", lw=2.2,
             label=r"v2 Sharp bound (Thm 3.1(2)): $(\mathrm{hi}-\mathrm{lo})(1-s)$")
    ax1.fill_between(s, 1.0 * (1.0 - s), 2.0 * (1.0 - s), color="#e74c3c", alpha=0.10,
                     label="Factor-2 slack removed")
    # 4-state witness at s = 7/10
    s_w = 0.7
    ax1.scatter([s_w, s_w, s_w], [47/280, 9/40, 3/5],
                color=["#196f3d", "#1f618d", "#c0392b"], zorder=5, s=38)
    ax1.annotate(r"4-state witness ($s=\frac{7}{10}$):" "\n" r"exact $\frac{47}{280} \leq \frac{9}{40} < \frac{3}{5}$",
                 xy=(s_w, 47/280), xytext=(0.24, 0.25),
                 arrowprops=dict(arrowstyle="->", color="#196f3d", lw=1.0),
                 fontsize=8.2, bbox=dict(boxstyle="round,pad=0.25", fc="#eafaf1", ec="#196f3d", lw=0.7))
    ax1.set_title(r"(a) Conditioning Truncation Error ($f \in [0,1]$)")
    ax1.set_xlabel(r"Small-field mass $s = \mu(\Omega_{\mathrm{sf}})$")
    ax1.set_ylabel(r"Truncation error $|\mathbb{E}_\mu[f] - \mathbb{E}_{\mu(\cdot|\Omega_{\mathrm{sf}})}[f]|$")
    ax1.set_xlim(0.05, 1.02)
    ax1.set_ylim(-0.04, 2.05)
    ax1.legend(loc="upper right", frameon=True)

    # Panel (b): 4D Lemma 7.5 volume-factor phase diagram
    ks = np.arange(0, 9)
    ax2.semilogy(ks, 4.0 ** ks, "o-", color="#c0392b", lw=2.0, ms=5,
                 label=r"Full 4D volume: $16^k \cdot 4^{-k} = 4^k$ (blow-up)")
    ax2.semilogy(ks, np.ones_like(ks, dtype=float), "s--", color="#d68910", lw=2.0, ms=5,
                 label=r"$\ell^2$-root link count: $4^k \cdot 4^{-k} = 1$ (divergent)")
    ax2.semilogy(ks, 0.5 ** ks, "^-", color="#196f3d", lw=2.0, ms=5,
                 label=r"Subcritical ($V=4, q=\frac{1}{8}$): $(Vq)^k = 2^{-k}$")
    ax2.semilogy(ks, 0.25 ** ks, "d:", color="#1f618d", lw=1.8, ms=4.5,
                 label=r"Local support ($V=1, q=\frac{1}{4}$): $4^{-k}$")
    ax2.set_title(r"(b) 4D Lemma 7.5 Volume-Factor Competition ($L=2, d=4$)")
    ax2.set_xlabel(r"Renormalization depth $k$")
    ax2.set_ylabel(r"Effective one-step factor $V^k q^k$ (log scale)")
    ax2.set_xticks(ks)
    ax2.legend(loc="lower left", frameon=True)

    fig.savefig(OUT / "fig1_truncation_and_volume_phase.pdf")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), constrained_layout=True)

    # Panel (a): Triadic (F-SUM) vs 4^-k rescue AND (F-SQRT) block sequence
    ns = np.arange(0, 6)
    H_tri = [sum(1.0 / (k + 1) for k in range(3 ** n)) for n in ns]
    lb_tri = [1.0 + (2.0 / 3.0) * n for n in ns]
    rescued = [sum((0.25 ** k) / (k + 1) for k in range(3 ** n)) for n in ns]
    fsqrt_l1 = [float(n) for n in ns]
    fsqrt_l2 = [(1.0 - 0.25 ** n) / 3.0 for n in ns]

    ax1.plot(ns, H_tri, "o-", color="#c0392b", lw=2.0, label=r"$H_{3^n} = \sum_{k<3^n} \frac{1}{k+1}$")
    ax1.plot(ns, lb_tri, "s--", color="#e67e22", lw=1.8, label=r"Triadic bound $1 + \frac{2}{3}n$ (Thm 5.1(2))")
    ax1.plot(ns, fsqrt_l1, "^-", color="#8e44ad", lw=1.9, label=r"(F-SQRT) $\sum \sigma_i = n$ (Thm 5.2(2))")
    ax1.plot(ns, rescued, "d-", color="#1f618d", lw=1.9, label=r"Rescued $\sum 4^{-k}/(k+1) < \frac{4}{3}$")
    ax1.plot(ns, fsqrt_l2, "v:", color="#196f3d", lw=1.9, label=r"(F-SQRT) $\sum \sigma_i^2 = \frac{1-4^{-n}}{3} < \frac{1}{3}$")
    ax1.set_title(r"(a) (F-SUM) Triadic Divergence & (F-SQRT) $\ell^2 \nsubseteq \ell^1$")
    ax1.set_xlabel(r"Block / triadic stage $n$")
    ax1.set_ylabel("Cumulative partial sum")
    ax1.set_xticks(ns)
    ax1.legend(loc="upper left", frameon=True, fontsize=7.8)

    # Panel (b): Coherent zigzag refutation of v1 Remark 9.1 (blocks 1..3, 84 steps)
    steps = []
    for j in range(1, 4):
        cnt = 4 ** j
        sign = -1.0 if j % 2 == 1 else 1.0
        steps.extend([sign / (2.0 * cnt)] * cnt)
    means = np.concatenate([[0.0], np.cumsum(steps)])
    energy = np.concatenate([[0.0], np.cumsum(np.array(steps) ** 2)])
    t_idx = np.arange(len(means))
    b_ends = [0, 4, 20, 84]

    ax2.plot(t_idx, means, color="#1f618d", lw=2.0, label=r"Coherent mean $m_t = \mathbb{E}[\bar{X}_N]$")
    ax2.scatter(b_ends, [means[b] for b in b_ends], color="#c0392b", s=40, zorder=5,
                label=r"Block boundaries ($|m_{B_{j+1}}-m_{B_j}|=\frac{1}{2}$)")
    ax2.plot(t_idx, energy, color="#196f3d", lw=1.9, ls="--",
             label=r"Cumulative energy $\sum_{s<t} \Delta_s^2 < \frac{1}{12}$")
    ax2.axhline(1.0 / 12.0, color="#196f3d", lw=1.0, ls=":")
    ax2.set_title(r"(b) Coherent Zigzag Refutation of v1 Remark 9.1")
    ax2.set_xlabel(r"Step index $t$ (blocks $j=1,2,3$: $B_1=4, B_2=20, B_3=84$)")
    ax2.set_ylabel("Expectation / cumulative squared energy")
    ax2.set_ylim(-0.62, 0.22)
    ax2.legend(loc="lower right", frameon=True, fontsize=7.8)

    fig.savefig(OUT / "fig2_summability_and_zigzag.pdf")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), constrained_layout=True)

    # Panel (a): Crossover exponent (2*(1+eps))^10 vs eps
    eps = np.linspace(0.0, 0.08, 300)
    y = (2.0 * (1.0 + eps)) ** 10
    ax1.plot(eps, y, color="#1f618d", lw=2.2, label=r"Exact exponent $(2(1+\varepsilon))^{10}$")
    ax1.axhspan(0, 1024, color="#e74c3c", alpha=0.10, label=r"Algebraically unreachable ($< 2^{10}=1024$)")
    ax1.axhline(210, color="#c0392b", lw=1.7, ls="--", label=r"v1 text claim: $210$ (impossible for $\varepsilon \geq 0$)")
    ax1.scatter([0.0], [1024.0], color="#196f3d", s=50, zorder=6)
    ax1.annotate(r"$\varepsilon=0 \Rightarrow 2^{10}=1024$", xy=(0.0, 1024), xytext=(0.012, 740),
                 arrowprops=dict(arrowstyle="->", color="#196f3d", lw=1.0), fontsize=8.3)
    ax1.scatter([0.05], [1667.988], color="#8e44ad", s=50, zorder=6)
    ax1.annotate(r"v1 abstract $1668$:" "\n" r"$\varepsilon=\frac{1}{20} \Rightarrow (2.1)^{10} \approx 1667.99$",
                 xy=(0.05, 1668), xytext=(0.008, 1780),
                 arrowprops=dict(arrowstyle="->", color="#8e44ad", lw=1.0), fontsize=8.1,
                 bbox=dict(boxstyle="round,pad=0.22", fc="#f5eef8", ec="#8e44ad", lw=0.7))
    ax1.set_title(r"(a) v1 Remark 5.3 Crossover Erratum ($\theta_0 = \frac{11}{10}, A_0 = 1$)")
    ax1.set_xlabel(r"Safety margin $\varepsilon \geq 0$")
    ax1.set_ylabel(r"Crossover exponent $\log k_\star(\varepsilon)$")
    ax1.set_ylim(0, 2350)
    ax1.legend(loc="lower right", frameon=True, fontsize=7.6)

    # Panel (b): Amplitude-halving multiplier 2^{1/(theta0 - 1)}
    theta = np.linspace(1.08, 1.50, 300)
    mult = 2.0 ** (1.0 / (theta - 1.0))
    ax2.semilogy(theta, mult, color="#1f618d", lw=2.2,
                 label=r"Halving multiplier $2^{1/(\theta_0 - 1)}$ (Thm 5.5(2))")
    ax2.scatter([1.1], [1024.0], color="#c0392b", s=55, zorder=6)
    ax2.annotate(r"$\theta_0 = 1.1 \Rightarrow 2^{10} = 1024\times$" "\nin exponent of $e$",
                 xy=(1.1, 1024.0), xytext=(1.19, 1300.0),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0), fontsize=8.3,
                 bbox=dict(boxstyle="round,pad=0.25", fc="#fdedec", ec="#c0392b", lw=0.7))
    ax2.set_title(r"(b) (F-SQRT) Amplitude-Halving Amplification $A_0 \mapsto A_0/2$")
    ax2.set_xlabel(r"Polylog profile exponent $\theta_0 > 1$")
    ax2.set_ylabel(r"Exponent multiplier $2^{1/(\theta_0 - 1)}$ (log scale)")
    ax2.legend(loc="upper right", frameon=True)

    fig.savefig(OUT / "fig3_remark53_crossover_erratum.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 vector PDF figures in", OUT)
