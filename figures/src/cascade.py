"""Figure cascade.gif: energy density e^{-gamma t}|E_t e|^2 of the ordered product of independent matrices on the triadic cells of the unit square (exact law, d = 2, gamma = 0.3, six generations), with the histogram of its logarithm and the normal density."""
import os
import sys
import numpy as np
from PIL import Image
from scipy.stats import norm
from style import plt, INK, SOFT, LINE, HEAT, bare, frame, gif

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "cascade.gif")
GAMMA, K, SEED = 0.3, 6, 1
SHOWN = [8, 8, 8, 8, 6, 4]                           # frames in which the matrices of each generation unfold
STEPS = 48                                           # steps of the Brownian motion on SL(2) for one generation
L3 = np.log(3.0)
LO, HI, LEVELS = -4.0, 3.0, 28                       # colours: 28 classes of the logarithm
CLASSES = HEAT(np.linspace(0, 1, LEVELS))[:, :3]


def steps(rng, n, dt):
    """exp(G) for independent Gaussian G with the covariance C-hat of the paper times dt, d = 2; the determinant is one."""
    a, b, c = rng.normal(size=(3, n)) * dt ** 0.5
    g = np.stack([a / 2, b / 2 + c / 2 ** 0.5, b / 2 - c / 2 ** 0.5, -a / 2], -1)
    s = np.sqrt((g[:, 0] ** 2 + g[:, 1] * g[:, 2]).astype(complex))
    e = np.sinc(s * 1j / np.pi).real[:, None] * g
    ch = np.cosh(s).real
    e[:, 0] += ch
    e[:, 3] += ch
    return e


def cascade(seed, generations=K):
    """Yields the generation, the scale t = log(1/length) and the logarithm of the energy density on the cells."""
    rng = np.random.default_rng(seed)
    v = np.zeros((1, 1, 2))
    v[..., 0] = 1.0                                  # the images E_t e, for e the first basis vector
    yield 0, 0.0, np.zeros((1, 1))
    for k in range(1, generations + 1):
        v = np.repeat(np.repeat(v, 3, 0), 3, 1)
        for j in range(STEPS):                       # E = G_Q E on each cell Q of side 3^{-k}: the finer factor is on the left
            m = steps(rng, 9 ** k, GAMMA * L3 / STEPS).reshape(3 ** k, 3 ** k, 4)
            v = np.stack([m[..., 0] * v[..., 0] + m[..., 1] * v[..., 1], m[..., 2] * v[..., 0] + m[..., 3] * v[..., 1]], -1)
            if (j + 1) % (STEPS // SHOWN[k - 1]) == 0:
                t = (k - 1 + (j + 1) / STEPS) * L3
                yield k, t, np.log((v ** 2).sum(-1)) - GAMMA * t


def half(y):
    """Fraction of the area which carries half of the energy."""
    p = np.sort(np.exp(y).ravel())[::-1]
    c = np.cumsum(p) / p.sum()
    return np.interp(0.5, np.concatenate([[0], c]), np.arange(p.size + 1) / p.size)


W, H, PX = 10.0, 7.2, 729 / 120                      # inches; the map has one pixel for each of the 729 x 729 cells


def draw(k, t, y):
    fig = plt.figure(figsize=(W, H), dpi=120)
    n = 729 // y.shape[0]
    q = np.clip(((y - LO) / (HI - LO) * LEVELS).astype(int), 0, LEVELS - 1)
    fig.figimage(np.repeat(np.repeat(CLASSES[q], n, 0), n, 1), xo=24, yo=66, origin="upper")
    fig.text(0.02, 0.18 / H, "the limiting cascade, not a solution of the equation", fontsize=14.5, va="bottom", weight="bold")
    fig.text(0.02, (0.55 + PX + 0.1) / H, "energy density", fontsize=14.5, va="bottom")
    fig.text(0.02 + PX / W, (0.55 + PX + 0.1) / H, f"generation {k} of {K}", fontsize=14.5, va="bottom", ha="right")
    fig.text(6.72 / W, (0.55 + PX) / H, "each new cell brings its own\nindependent matrix", fontsize=14.5, va="top", linespacing=1.35)
    ax = fig.add_axes([6.72 / W, 2.3 / H, 3.08 / W, 2.75 / H])
    width = (HI - LO) / LEVELS                       # the bins are the classes of the colours, continued on both sides
    edges = LO + width * np.arange(-7, LEVELS + 5)
    count = np.histogram(y, edges)[0] / y.size / width
    var, x = GAMMA * t, np.linspace(edges[0], edges[-1], 600)
    top = 1.3 * norm.pdf(0, 0, max(var, 0.12) ** 0.5)
    ax.bar(edges[:-1], count, width, align="edge", color=CLASSES[np.clip(np.arange(-7, LEVELS + 4), 0, LEVELS - 1)], ec=SOFT, lw=0.5)
    if var > 0:
        ax.plot(x, norm.pdf(x, -var / 2, var ** 0.5), color=INK, lw=2.4)
    ax.set_xlim(edges[0], edges[-1]), ax.set_ylim(0, top), bare(ax)
    ax.set_yticks([]), ax.spines["left"].set_visible(False), ax.set_xticks([-4, -2, 0, 2, 4]), ax.tick_params(labelsize=13.5)
    ax.set_xlabel("log of the energy density", fontsize=14.5, labelpad=4)
    fig.text(6.72 / W, 5.4 / H, "bars: share of the area\nline: exact normal density", fontsize=14.5, va="center", linespacing=1.35)
    fig.text(6.72 / W, 1.12 / H, f"half of the energy lies in\n{100 * half(y):.0f} % of the area", fontsize=14.5, va="center", linespacing=1.35)
    fig.text(9.77 / W, 0.18 / H, rf"$d=2,\\ \gamma={GAMMA}$".replace("\\\\", "\\"), fontsize=15, va="bottom", ha="right")
    return frame(fig)


def palette():
    """The colours of the map, white, and the greys of the text."""
    p = [tuple(c) for c in np.round(255 * CLASSES).astype(int)] + [(255, 255, 255)]
    p += [tuple([int(v)] * 3) for v in np.linspace(25, 243, 19)]
    p = np.array(p, dtype=np.uint8)
    return Image.fromarray(np.repeat(p[None], 4, axis=0)), len(p)


def check():
    end = [[], []]
    for seed in range(200):                          # the exact law, over independent realizations of four generations
        *_, (k, t, y) = cascade(1000 + seed, 4)
        end[0].append(y.mean()), end[1].append((y ** 2).mean())
    m, v = np.mean(end[0]), np.mean(end[1]) - np.mean(end[0]) ** 2
    print("200 realizations of 4 generations: mean", m, "+-", np.std(end[0]) / 200 ** 0.5, "exact", -GAMMA * 4 * L3 / 2, " variance", v, "exact", GAMMA * 4 * L3)


if __name__ == "__main__":
    if "--check" in sys.argv:
        check()
    ims, ms, last = [], [], 0
    for k, t, y in cascade(SEED):
        ims.append(draw(k, t, y))
        whole = abs(t / L3 - k) < 1e-9
        ms.append(900 if whole else 110)
        if whole and "--check" in sys.argv:
            v = GAMMA * t
            print(f"generation {k}: mean {y.mean():.3f} (exact {-v / 2:.3f})  variance {y.var():.3f} (exact {v:.3f})  mean energy {np.exp(y).mean():.3f} (exact 1)  half in {half(y):.4f} (exact in the mean law {norm.cdf(-v ** 0.5):.4f})")
    ms[-1] = 5000
    pal, n = palette()
    gif(ims, OUT, ms, colors=n, palette=pal)
    print(len(ims), "frames", ims[0].size, os.path.getsize(OUT) // 1024, "KB")
