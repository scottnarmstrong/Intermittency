"""Figure tails.gif: the limit law of the increment along the path, sqrt(2)|F_lambda xi| Z with F the Brownian motion on SL(2), scaled to unit variance (exact density by quadrature; dots: two million simulated samples), and the same increment divided by the square root of the dissipation."""
import os
import sys
import numpy as np
from PIL import Image
from scipy.stats import norm
from style import plt, INK, SOFT, LINE, BLUE, ORANGE, bare, frame, gif

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tails.gif")
D, GAMMA, SCALES, FRAMES, SAMPLES, SEED = 2, 0.1, 20, 80, 2_000_000, 1
L3 = np.log(3.0)
NODES, WEIGHTS = np.polynomial.hermite_e.hermegauss(120)
WEIGHTS = WEIGHTS / WEIGHTS.sum()
EDGES = np.linspace(-10, 10, 51)
X = np.linspace(-10, 10, 401)


def density(x, lam):
    """Density of sigma Z, where log sigma has the law N(-lambda/(d+2), lambda/(d+2)), so that the variance is one."""
    b = 1 / (D + 2)
    s = np.exp(-b * lam + (b * lam) ** 0.5 * NODES)
    return (WEIGHTS * norm.pdf(x[:, None] / s) / s).sum(1)


def flatness(lam):
    return 3 * np.exp(4 * lam / (D + 2))


def step(rng, v, dt):
    """v -> exp(G) v for independent Gaussian G with the covariance C-hat of the paper times dt, d = 2 (trace-free: the determinant is one)."""
    a, b, c = rng.standard_normal((3, v.shape[1]), dtype=np.float32) * np.float32(dt ** 0.5)
    p, q, r = a / 2, b / 2 + c / 2 ** 0.5, b / 2 - c / 2 ** 0.5
    e = p * p + q * r                                # G^2 = e I
    ch, sh = 1 + e / 2 + e * e / 24, 1 + e / 6 + e * e / 120
    return np.stack([ch * v[0] + sh * (p * v[0] + q * v[1]), ch * v[1] + sh * (r * v[0] - p * v[1])])


def histogram(x):
    c = np.histogram(x, EDGES)[0]
    return np.where(c >= 20, c / x.size / (EDGES[1] - EDGES[0]), np.nan)


def simulate():
    """Histograms, and sample moments, of the increment M and of M A^{-1/2}, where A = 2|F xi|^2 is the dissipation along the path."""
    rng = np.random.default_rng(SEED)
    v = np.zeros((2, SAMPLES), dtype=np.float32)
    v[0] = 1
    w = rng.standard_normal((2, SAMPLES), dtype=np.float32)      # the displacement of the particle, independent of F
    out = []
    for k in range(FRAMES + 1):
        lam = GAMMA * SCALES * k / FRAMES * L3
        M, A = 2 ** 0.5 * (v * w).sum(0), 2 * (v ** 2).sum(0)
        x = M / 2 ** 0.5 * np.exp(-lam / 2)          # E[M^2] = 2 e^lambda
        y = M / A ** 0.5
        L = np.log(A / 2) / 2
        out.append((lam, histogram(x), histogram(y), (x.astype(float) ** 2).mean(), (x.astype(float) ** 4).mean(), (y.astype(float) ** 4).mean(), L.mean(), L.var()))
        for _ in range(6):
            v = step(rng, v, GAMMA * SCALES * L3 / FRAMES / 6)
    return out


def palette(im, colors):
    """The palette of an image, and an exact white."""
    p = np.array(im.quantize(colors - 1).getpalette()[: 3 * (colors - 1)], dtype=np.uint8).reshape(-1, 3)
    p = np.concatenate([p[p.min(axis=1) < 246], [[255, 255, 255]]]).astype(np.uint8)
    return Image.fromarray(np.repeat(p[None], 4, axis=0))


def draw(k, lam, h, g):
    fig = plt.figure(figsize=(8.5, 5.85), dpi=120)
    mid = (EDGES[1:] + EDGES[:-1]) / 2
    n = SCALES * k / FRAMES
    for j, (x0, color, title, dots) in enumerate(((0.085, ORANGE, "increment of the scalar\nalong the path", h),
                                                  (0.575, BLUE, "the same increment, divided by\nthe square root of the dissipation", g))):
        ax = fig.add_axes([x0, 0.225, 0.41, 0.63])
        ax.semilogy(X, norm.pdf(X), color=SOFT, lw=1.8, ls=(0, (4, 2.5)), zorder=2)
        if j == 0:
            for old in range(0, k, FRAMES // 4):
                ax.semilogy(X, density(X, lam * old / k), color=color, lw=1.2, alpha=0.4, zorder=1)
            ax.semilogy(X, density(X, lam), color=color, lw=3, zorder=3)
        else:
            ax.semilogy(X, norm.pdf(X), color=color, lw=3, zorder=3)
            ax.semilogy(X, norm.pdf(X), color=INK, lw=1.4, ls=(0, (4, 2.5)), zorder=4)
        ax.semilogy(mid, dots, "o", color=color, ms=5.5, mec="white", mew=0.9, zorder=5)
        ax.set_xlim(-10, 10), ax.set_ylim(1e-5, 1), bare(ax), ax.minorticks_off()
        ax.set_xticks([-8, -4, 0, 4, 8]), ax.set_yticks([1, 1e-2, 1e-4], ["1", "$10^{-2}$", "$10^{-4}$"] if j == 0 else [""] * 3)
        ax.tick_params(labelsize=12.5)
        ax.set_title(title, fontsize=13, pad=9, linespacing=1.3)
        value = flatness(lam) if j == 0 else 3
        ax.text(9.9, 0.62, f"flatness\n{value:.1f}", fontsize=15, ha="right", va="top", weight="bold", linespacing=1.3)
        ax.text(0, 3e-5, "Gaussian", fontsize=12.5, ha="center", va="center", color=INK)
        if j == 0:
            ax.text(-9.7, 0.62, "density", fontsize=12.5, ha="left", va="top", color=INK)
            ax.text(9.9, 0.075, r"$3\,e^{4\lambda/(d+2)}$", fontsize=15, ha="right", va="top")
        ax.set_xlabel("in units of the standard deviation", fontsize=12.5, labelpad=3)
    fig.text(0.02, 0.062, f"{n:.0f} scales", fontsize=17, va="center", weight="bold")
    fig.text(0.985, 0.092, rf"limit $\gamma\to0$ with $\lambda=\gamma(m-n)\log3={lam:.2f}$;  $d=2$, scales for $\gamma=0.1$", fontsize=12.5, ha="right", va="center")
    fig.text(0.985, 0.034, "lines: exact density;  dots: two million simulated samples", fontsize=12.5, ha="right", va="center")
    return frame(fig)


if __name__ == "__main__":
    S = simulate()
    if "--check" in sys.argv:
        x = np.linspace(-300, 300, 60001)
        for k in (0, 20, 40, 60, 80):
            lam, h, g, m2, m4, f, a, v = S[k]
            y = density(x, lam)
            i2, i4 = np.trapezoid(y * x ** 2, x), np.trapezoid(y * x ** 4, x)
            mid = (EDGES[1:] + EDGES[:-1]) / 2
            ex = np.array([np.trapezoid(density(np.linspace(p, q, 41), lam), np.linspace(p, q, 41)) / (q - p) for p, q in zip(EDGES[:-1], EDGES[1:])])
            print(f"lambda={lam:.3f}: density integral {np.trapezoid(y, x):.6f} variance {i2:.5f} flatness {i4 / i2 ** 2:.3f} (exact {flatness(lam):.3f});"
                  f" samples: variance {m2:.4f} flatness {m4 / m2 ** 2:.2f}, divided {f:.3f}; log|F xi| mean {a:.4f} var {v:.4f} (exact {lam / 4:.4f});"
                  f" largest relative error of a dot {np.nanmax(np.abs(h / ex - 1)):.3f}, where the density is above 1e-3: {np.nanmax(np.abs(h / ex - 1)[ex > 1e-3]):.3f}")
    ims = [draw(k, *S[k][:3]) for k in range(FRAMES + 1)]
    gif(ims, OUT, [1200] + [90] * (FRAMES - 1) + [4500], colors=96, palette=palette(ims[-1], 96))
    print(len(ims), "frames", ims[0].size, os.path.getsize(OUT) // 1024, "KB")
