"""Figure one-flow.svg: growth exponents of the moments in the scalar lognormal cascade (d = 2, gamma = 1/4), exact in the mean, and measured in simulated trees with 9^10 and 9^8 cells."""
import os
import sys
import numpy as np
from concurrent.futures import ThreadPoolExecutor
from style import plt, INK, SOFT, LINE, BLUE, ORANGE, bare, save

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "one-flow.svg")
D, GAMMA, N, TOP, SEED = 2, 0.25, 10, 3, 1            # N generations; growth is measured from the generation TOP
SMALL, TREES = 8, 24
L3 = np.log(3.0)
MEAN, SD = GAMMA * D * L3 / (2 * (D + 2)), (GAMMA * L3 / (D + 2)) ** 0.5
PC = (2 * D * (D + 2) / GAMMA) ** 0.5
LO, STEP, BINS = -12.0, 1e-3, 24000                  # the values log w are counted in bins of width 0.001


def A(p):
    return p * (p + D) / (2 * (D + 2))


def one_tree(p):
    """Limit of log_3(average of w^p over the cells of one tree) / N: the parabola, then its tangent at PC (Biggins)."""
    return np.where(p <= PC, GAMMA * A(p), GAMMA * (A(PC) + (p - PC) * (2 * PC + D) / (2 * (D + 2))))


def subtree(args):
    """Counts of log w at the generations TOP+1, ..., N below one cell of generation TOP."""
    x, seed, depth = args
    rng, x, out = np.random.default_rng(seed), np.array([x], dtype=np.float32), []
    for _ in range(depth):
        x = np.repeat(x, 3 ** D)
        x += np.float32(MEAN) + np.float32(SD) * rng.standard_normal(x.size, dtype=np.float32)
        out.append(np.bincount(((x - LO) / STEP).astype(np.int32), minlength=BINS))
    return np.array(out)


def tree(seed, n):
    """Counts of log w at the generations 0, ..., n of one tree."""
    rng, x, counts = np.random.default_rng([seed, 0]), np.zeros(1), np.zeros((n + 1, BINS), dtype=np.int64)
    counts[0] = np.bincount(((x - LO) / STEP).astype(int), minlength=BINS)
    for k in range(1, TOP + 1):
        x = np.repeat(x, 3 ** D) + MEAN + SD * rng.standard_normal(x.size * 3 ** D)
        counts[k] = np.bincount(((x - LO) / STEP).astype(int), minlength=BINS)
    with ThreadPoolExecutor(3) as pool:
        for c in pool.map(subtree, [(v, [seed, 1, i], n - TOP) for i, v in enumerate(x)]):
            counts[TOP + 1:] += c
    return counts


def exponent(counts, p):
    """log_3 of the average of w^p over the cells, from the counts."""
    x = LO + STEP * (np.arange(BINS) + 0.5)
    e = p * x + np.log(np.maximum(counts, 1e-300))
    m = e.max()
    return (m + np.log(np.exp(e - m).sum()) - np.log(counts.sum())) / L3


def cached(seed, n):
    folder = os.environ.get("FIG_CACHE")
    f = folder and os.path.join(folder, f"one-flow-{seed}-{n}.npy")
    if f and os.path.exists(f):
        return np.load(f)
    c = tree(seed, n)
    if f:
        np.save(f, c)
    return c


def growth(counts, orders):
    """Exponents of the growth from the generation TOP to the last one, for each order."""
    n = len(counts) - 1
    return np.array([(exponent(counts[n], p) - exponent(counts[TOP], p)) / (n - TOP) for p in orders])


if __name__ == "__main__":
    orders = np.arange(2, 17, 2)
    counts = cached(SEED, N)
    big, small = growth(counts, orders), np.array([growth(cached(s, SMALL), orders) for s in range(100, 100 + TREES)])
    if "--check" in sys.argv:
        print("p_c", PC, " cells", counts[N].sum(), " range of log w", LO + STEP * np.flatnonzero(counts[N])[[0, -1]])
        x = LO + STEP * (np.arange(BINS) + 0.5)
        m = (counts[N] * x).sum() / counts[N].sum()
        print("mean, var of log w:", m, (counts[N] * (x - m) ** 2).sum() / counts[N].sum(), " exact in the mean:", N * MEAN, N * SD ** 2)
        for j, p in enumerate(orders):                # finite trees: the maximum lags by (3 / (2 p_c)) log N (Bramson, Addario-Berry and Reed)
            lag = 1.5 * p / PC * np.log(SMALL / TOP) / L3 / (SMALL - TOP) if p > PC else 0
            print(f"p={p:2d} mean {GAMMA * A(p):.3f}  limit in one tree {float(one_tree(p)):.3f}  large tree {big[j]:.3f}"
                  f"  small trees {small[:, j].mean():.3f} +- {small[:, j].std():.3f} (expected with the logarithmic lag {one_tree(p) - lag:.3f})")
    fig = plt.figure(figsize=(8.5, 5.9))
    ax = fig.add_axes([0.075, 0.115, 0.905, 0.865])
    p, q = np.linspace(0, 16.9, 400), np.linspace(PC, 16.9, 100)
    ax.fill_between(q, one_tree(q), GAMMA * A(q), color=BLUE, alpha=0.10, lw=0)
    ax.plot(p, GAMMA * A(p), color=BLUE, lw=3)
    ax.plot(p, one_tree(p), color=ORANGE, lw=3, ls=(0, (4, 1.6)))
    for row in small:
        ax.plot(orders, row, "o", color=ORANGE, ms=4, alpha=0.35, mew=0, zorder=3)
    ax.plot(orders, big, "o", color=ORANGE, ms=9, mec="white", mew=1.2, zorder=4)
    ax.plot([PC, PC], [-2.2, 4.0], color=INK, lw=1.2, ls=(0, (4, 3)))
    ax.text(PC, 4.55, r"$p_c=\left(\frac{2d(d+2)}{\gamma}\right)^{1/2}$", fontsize=17, ha="center", va="center")
    ax.text(14.35, 8.8, "average over all flows\n" + r"$\gamma A_d(p)$", fontsize=13.5, ha="right", va="center", color=INK, linespacing=1.4)
    ax.text(16.8, 4.15, "one flow: the\ntangent at $p_c$", fontsize=13.5, ha="right", va="center", linespacing=1.35)
    ax.text(4.3, 2.0, "the same exponent", fontsize=13.5, ha="center", va="center")
    for x, head, text in ((PC / 2, "the moment comes from", "typical cells"),
                          ((PC + 16.9) / 2, "the average comes from events", "which one flow does not contain")):
        ax.text(x, -0.62, head, ha="center", va="center", fontsize=12.5)
        ax.text(x, -1.3, text, ha="center", va="center", fontsize=13, weight="bold")
    ax.plot([0, 16.9], [0, 0], color=LINE, lw=1)
    ax.plot([0.45], [8.75], "o", color=ORANGE, ms=9, mec="white", mew=1.2)
    ax.text(0.85, 8.75, "one simulated flow, 3.5 billion cells", fontsize=12.5, va="center")
    ax.plot([0.45], [8.1], "o", color=ORANGE, ms=4, alpha=0.5, mew=0)
    ax.text(0.85, 8.1, f"{TREES} smaller ones, 43 million cells each", fontsize=12.5, va="center")
    ax.text(0.2, 7.35, "computed for the cascade model,\nnot for the equation;  $d=2$, $\\gamma=1/4$", fontsize=12.5, va="top", linespacing=1.35)
    ax.set_xlim(0, 16.9), ax.set_ylim(-1.9, 9.4), bare(ax)
    ax.set_xticks(range(0, 17, 4)), ax.set_yticks(range(0, 10, 2)), ax.tick_params(labelsize=12.5)
    ax.set_xlabel("order $p$ of the moment", fontsize=13.5, labelpad=3)
    ax.set_ylabel("growth exponent", fontsize=13.5, labelpad=5)
    save(fig, OUT)
    print(os.path.getsize(OUT) // 1024, "KB")
