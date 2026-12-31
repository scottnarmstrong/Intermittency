"""Figure walkers.gif: local dimensions -log_3 mu(Q_N) / N in the lognormal limit model (d = 2, gamma = 0.1, a = 2 gamma/(d+2)), for points chosen uniformly and by the dissipation; exact share of the volume which carries half of the dissipation."""
import os
import sys
import numpy as np
from PIL import Image
from scipy.special import erfc
from style import plt, INK, SOFT, LINE, BLUE, ORANGE, bare, frame, gif

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "walkers.gif")
D, GAMMA, N0, N1, FRAMES, WALKERS, SEED = 2, 0.1, 10, 400, 72, 18, 1
A, L3 = 2 * GAMMA / (D + 2), np.log(3.0)


def dimensions(rng, count, sign, n):
    """-log_3 mu(Q_N) / N for N = 1..n: the log density is a random walk with steps N(sign a log 3, 2 a log 3)."""
    s = np.cumsum(sign * A * L3 + (2 * A * L3) ** 0.5 * rng.standard_normal((count, n)), axis=1)
    return D - s / (L3 * np.arange(1, n + 1))


def share(n):
    """Smallest fraction of the volume which carries half of the dissipation, in the mean law (exact)."""
    return 0.5 * erfc((A * n * L3) ** 0.5)


def percent(x):
    if x >= 0.001:
        return f"{100 * x:.1f} %"
    e = int(np.floor(np.log10(100 * x)))
    return rf"${100 * x / 10.0 ** e:.0f}\times10^{{{e}}}$ %"


def palette(im, colors):
    """The palette of an image, and an exact white."""
    p = np.array(im.quantize(colors - 1).getpalette()[: 3 * (colors - 1)], dtype=np.uint8).reshape(-1, 3)
    p = np.concatenate([p[p.min(axis=1) < 246], [[255, 255, 255]]]).astype(np.uint8)
    return Image.fromarray(np.repeat(p[None], 4, axis=0))


def draw(n, U, V):
    fig = plt.figure(figsize=(8.5, 5.45), dpi=120)
    ax = fig.add_axes([0.075, 0.205, 0.49, 0.655])
    x = np.arange(N0, n + 1)
    for Y, c in ((U, BLUE), (V, ORANGE)):
        for y in Y:
            ax.plot(x, y[N0 - 1:n], color=c, lw=1.1, alpha=0.55)
        ax.plot(np.full(len(Y), n), Y[:, n - 1], "o", color=c, ms=5, mec="white", mew=0.6, zorder=6, clip_on=False)
    for v, t in ((D + A, "$d+a$"), (D - A, "$d-a$")):
        ax.axhline(v, color=INK, lw=1.4, ls=(0, (4, 2.5)), zorder=5)
        ax.text(N1 + 8, v, t, fontsize=15, va="center")
    ax.set_xlim(N0, N1), ax.set_ylim(1.72, 2.28), bare(ax)
    ax.set_xticks([10, 100, 200, 300, 400]), ax.set_yticks([1.8, 1.9, 2.0, 2.1, 2.2]), ax.tick_params(labelsize=12)
    ax.set_xlabel("number $N$ of scales", fontsize=13, labelpad=3)
    ax.text(N1, 2.265, "points chosen uniformly", color=BLUE, fontsize=13, ha="right", va="top", weight="bold")
    ax.text(N1, 1.735, "points chosen by the dissipation", color=ORANGE, fontsize=13, ha="right", va="bottom", weight="bold")
    fig.text(0.02, 0.94, r"local dimension  $-\log_3\mu(Q_N)\,/\,N$", fontsize=14, va="center")
    bx = fig.add_axes([0.745, 0.205, 0.225, 0.48])
    g = np.arange(N0, N1 + 1)
    bx.semilogy(g, share(g), color=LINE, lw=2)
    bx.semilogy(x, share(x), color=ORANGE, lw=2.8)
    bx.plot([n], [share(n)], "o", color=ORANGE, ms=9, mec="white", mew=1.2, clip_on=False, zorder=5)
    bx.set_xlim(N0, N1), bx.set_ylim(1e-11, 1), bare(bx)
    bx.set_yticks([1, 1e-3, 1e-6, 1e-9], ["100 %", "0.1 %", "$10^{-4}$ %", "$10^{-7}$ %"]), bx.minorticks_off()
    bx.set_xticks([10, 200, 400]), bx.tick_params(labelsize=12)
    bx.set_xlabel("number $N$ of scales", fontsize=13, labelpad=3)
    fig.text(0.655, 0.965, "share of the volume which\ncarries half of the dissipation", fontsize=13, va="top", linespacing=1.35)
    fig.text(0.655, 0.775, percent(share(n)), fontsize=19, va="center", weight="bold", color=INK)
    fig.text(0.02, 0.05, f"$N={n}$", fontsize=16, va="center")
    fig.text(0.97, 0.05, rf"computed for the limit model:  $d=2$, $\gamma={GAMMA}$, $a=\frac{{2\gamma}}{{d+2}}={A:g}$", fontsize=13, ha="right", va="center", color=INK)
    return frame(fig)


if __name__ == "__main__":
    rng = np.random.default_rng(SEED)
    U, V = dimensions(rng, WALKERS, -1, N1), dimensions(rng, WALKERS, 1, N1)
    if "--check" in sys.argv:
        r = np.random.default_rng(0)
        for n in (10, 100, 400):
            u, v = dimensions(r, 20000, -1, n)[:, -1], dimensions(r, 20000, 1, n)[:, -1]
            print(f"N={n}: uniform {u.mean():.4f} +- {u.std():.4f} (exact {D + A:.4f}, {(2 * A / (n * L3)) ** 0.5:.4f}), by the dissipation {v.mean():.4f} (exact {D - A:.4f})")
        for n in (10, 100, 400):                     # the share, from cells chosen by the dissipation: half of them lie above the median m
            z = A * n * L3 + (2 * A * n * L3) ** 0.5 * r.standard_normal(4_000_000)
            m = np.median(z)
            print(f"N={n}: half of the dissipation in the fraction {np.exp(-z[z > m]).sum() / z.size:.4g} (exact {share(n):.4g})")
        print("in the picture at N=400: uniform", U[:, -1].min(), U[:, -1].max(), " by the dissipation", V[:, -1].min(), V[:, -1].max())
    times = np.unique(np.round(N0 + (N1 - N0) * (np.arange(FRAMES + 1) / FRAMES) ** 1.6).astype(int))
    ims = [draw(n, U, V) for n in times]
    gif(ims, OUT, [900] + [90] * (len(ims) - 2) + [4500], colors=96, palette=palette(ims[-1], 96))
    print(len(ims), "frames", ims[0].size, os.path.getsize(OUT) // 1024, "KB")
