"""Figure game.gif: the coin game of Section 1.3 (delta = 0.1), simulated for ten million players; exact share of the richest 1 % from the binomial law."""
import os
import sys
import numpy as np
from PIL import Image
from scipy.stats import binom
from style import plt, INK, SOFT, LINE, BLUE, ORANGE, bare, frame, gif

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "game.gif")
DELTA, PLAYERS, NMAX, FRAMES, TOP = 0.1, 10_000_000, 900, 84, 0.01
UP, DOWN = np.log10(1 + DELTA), np.log10(1 - DELTA)
WIDTH = UP - DOWN                                  # one bar for each number of heads


def money(heads, n):
    """log10 of the money after n flips."""
    return heads * UP + (n - heads) * DOWN


def exact(n):
    """Law of the number of heads, and the money held at each number of heads (the total is one)."""
    k = np.arange(n + 1)
    return binom.pmf(k, n, 0.5), binom.pmf(k, n, 0.5 * (1 + DELTA))


def richest(players, wealth):
    """Share of the money owned by the richest 1 % (bins ordered by increasing money)."""
    p, w = players[::-1] / players.sum(), wealth[::-1] / wealth.sum()
    return np.interp(TOP, np.concatenate([[0], np.cumsum(p)]), np.concatenate([[0], np.cumsum(w)]))


def dollars(x):
    return r"\$1" if x > 0.995 else (r"\$%.2f" % x if x >= 0.0995 else r"\$%.3f" % x)


def simulate():
    """Number of heads of every player at the times of the frames; the times are quadratic in the frame."""
    rng = np.random.default_rng(1)
    times = np.unique(np.round(NMAX * (np.arange(FRAMES + 1) / FRAMES) ** 2).astype(int))
    heads, n, states = np.zeros(PLAYERS, dtype=np.int64), 0, []
    for t in times:
        heads += rng.binomial(t - n, 0.5, PLAYERS)
        n = t
        players = np.bincount(heads, minlength=n + 1) / PLAYERS
        states.append((n, players, players * 10 ** money(np.arange(n + 1), n)))
    return states


def palette(im, colors):
    """The palette of an image, with an exact white."""
    q = im.quantize(colors)
    p = np.array(q.getpalette()[: 3 * colors], dtype=np.uint8).reshape(-1, 3)
    p[p.min(axis=1) > 246] = 255
    return Image.fromarray(np.repeat(p[None], 4, axis=0))


def draw(n, players, wealth, curve, dot):
    fig = plt.figure(figsize=(8.85, 6.3), dpi=1000 / 8.85)
    ax, bx = fig.add_axes([0.035, 0.475, 0.93, 0.425]), fig.add_axes([0.115, 0.095, 0.85, 0.245])
    x, peak = money(np.arange(n + 1), n), max(e.max() for e in exact(n))
    ax.bar(x, wealth / wealth.sum(), 0.84 * WIDTH, color=ORANGE, alpha=0.85, lw=0)
    ax.bar(x, players, 0.84 * WIDTH, color=BLUE, alpha=0.8, lw=0)
    ax.set_xlim(-6.7, 5.5), ax.set_ylim(0, 1.42 * peak)
    typical = 0.5 * n * np.log10(1 - DELTA ** 2)
    ax.plot([0, 0], [0, 1.4 * peak], color=INK, lw=1.6, ls=(0, (4, 2.5)))
    ax.plot([typical] * 2, [0, 1.17 * peak], color=BLUE, lw=1.6)
    ax.text(0.12, 1.33 * peak, r"mean: \$1, for every $N$", va="center", fontsize=13)
    ax.text(typical - 0.12, 1.12 * peak, "typical player: " + dollars(10 ** typical), ha="right", va="center", fontsize=13)
    ax.set_xticks([-4, -2, 0, 2, 4], [r"\$0.0001", r"\$0.01", r"\$1", r"\$100", r"\$10 000"], fontsize=12.5)
    ax.set_yticks([]), ax.spines["left"].set_visible(False), bare(ax)
    ax.set_xlabel("money of a player (logarithmic scale)", fontsize=12.5, labelpad=3)
    fig.text(0.035, 0.94, f"$N={n}$ flips", fontsize=17, va="center")
    for u, c, t in ((0.42, BLUE, "where the players are"), (0.72, ORANGE, "where the money is")):
        fig.patches.append(plt.Rectangle((u - 0.026, 0.928), 0.017, 0.024, transform=fig.transFigure, color=c, alpha=0.85, lw=0))
        fig.text(u, 0.94, t, fontsize=13, va="center")
    bx.plot(curve[0], 100 * curve[1], color=LINE, lw=2)
    m = curve[0] <= n
    bx.plot(curve[0][m], 100 * curve[1][m], color=ORANGE, lw=2.6)
    bx.plot([n], [100 * dot], "o", color=ORANGE, ms=9, mec="white", mew=1.2, clip_on=False, zorder=5)
    bx.set_xlim(0, NMAX * 1.02), bx.set_ylim(0, 100), bare(bx)
    bx.set_yticks([0, 50, 100], ["0 %", "50 %", "100 %"], fontsize=12.5)
    bx.set_xticks(range(0, 901, 300)), bx.tick_params(axis="x", labelsize=12.5)
    bx.set_xlabel("number $N$ of flips", fontsize=12.5, labelpad=2)
    bx.set_title("share of all the money owned by the richest 1 %", loc="left", fontsize=13, pad=7)
    bx.text(NMAX * 1.02, 6, r"$\delta=0.1$,  ten million players", ha="right", fontsize=12, color=SOFT)
    return frame(fig)


if __name__ == "__main__":
    states = simulate()
    grid = np.arange(NMAX + 1)
    curve = (grid, np.array([richest(*exact(n)) for n in grid]))
    if "--check" in sys.argv:
        for n, p, w in states[::12] + states[-1:]:
            ex, q2 = exact(n), ((1 + DELTA) ** 2 / 2 + (1 - DELTA) ** 2 / 2) ** n
            med = 10 ** money(np.searchsorted(np.cumsum(p), 0.5), n)
            print(f"N={n:4d} sample mean {w.sum():.4f} (exact 1, std {np.sqrt((q2 - 1) / PLAYERS):.4f})  median {med:.4f}"
                  f" typical {(1 - DELTA**2) ** (n / 2):.4f} e^(-Nd^2/2) {np.exp(-n * DELTA**2 / 2):.4f}"
                  f"  richest 1%: sample {richest(p, w):.4f} exact {curve[1][n]:.4f}  sum exact money {ex[1].sum():.6f}")
    ims = [draw(n, p, w, curve, richest(p, w)) for n, p, w in states]
    gif(ims, OUT, 90, last=4000, colors=96, palette=palette(ims[-1], 96))
    print(len(ims), "frames", ims[0].size, os.path.getsize(OUT) // 1024, "KB")
