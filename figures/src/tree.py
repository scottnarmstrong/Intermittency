"""Figure tree.gif: the images of the circle of slopes for two cells in the limit gamma -> 0 (d = 2): Brownian motion on SL(2) indexed by a tree with two marks, one sample."""
import os
import sys
import numpy as np
from PIL import Image
from style import plt, INK, SOFT, LINE, BLUE, ORANGE, bare, frame, gif

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tree.gif")
SPLIT, LEAF = 0.8, 1.6                               # heights of the branch point and of the two cells
FRAMES, SUB, SEED = 80, 10, 8                        # frames along the tree, steps of the product in each frame


def steps(rng, shape, dt):
    """exp(G) for independent Gaussian G with the covariance (2.12) of the paper times dt, d = 2; G is trace-free and so the determinant is one."""
    a, b, c = rng.normal(size=(3,) + shape) * dt ** 0.5
    g = np.stack([a / 2, b / 2 + c / 2 ** 0.5, b / 2 - c / 2 ** 0.5, -a / 2], -1).reshape(shape + (2, 2))
    s = np.sqrt((g[..., 0, 0] ** 2 + g[..., 0, 1] * g[..., 1, 0]).astype(complex))
    return np.cosh(s).real[..., None, None] * np.eye(2) + np.sinc(s * 1j / np.pi).real[..., None, None] * g


def sample(seed):
    """Matrices of the two cells at the heights k LEAF / FRAMES; the finer factors stand on the left."""
    rng, dt = np.random.default_rng(seed), LEAF / FRAMES / SUB
    M, out = [np.eye(2), np.eye(2)], []
    out.append(list(M))
    for k in range(FRAMES):
        for _ in range(SUB):
            X = steps(rng, (2,), dt)
            if (k + 0.5) / FRAMES * LEAF < SPLIT:    # the scales larger than the distance of the cells
                X[1] = X[0]
            M = [X[0] @ M[0], X[1] @ M[1]]
        out.append(list(M))
    return np.array(out)


W, H, R0 = 8.5, 6.45, 0.27                           # inches; R0 is the radius of the circle of slopes
XT, XL, TOP, UNIT = 3.12, (1.68, 4.56), 5.62, 2.55
COL = (BLUE, ORANGE)


def place(h, i):
    """Position of the cell i at the height h in the drawing of the tree."""
    t = np.clip((h - SPLIT) / (0.42 * (LEAF - SPLIT)), 0, 1)
    return XT + (XL[i] - XT) * t * t * (3 - 2 * t), TOP - UNIT * h


def ellipse(ax, x, y, M, colors, ghost):
    th = np.linspace(0, 2 * np.pi, 160)
    p = R0 * M @ np.array([np.cos(th), np.sin(th)])
    z = 3 if ghost else 6
    ax.fill(x + p[0], y + p[1], fc="white" if ghost else "#fdf3e4" if len(colors) == 2 else colors[0], alpha=1 if ghost or len(colors) == 2 else 0.25, lw=0, zorder=z)
    a = 0.6 if ghost else 1
    ax.plot(x + p[0], y + p[1], color=colors[0], lw=1.3 if ghost else 2.4, alpha=a, zorder=z)
    if len(colors) == 2:
        ax.plot(x + p[0], y + p[1], color=colors[1], lw=1.3 if ghost else 2.4, alpha=a, ls=(0, (3, 3)), zorder=z)
    q = R0 * M[:, 0]
    ax.plot([x, x + q[0]], [y, y + q[1]], color=INK, lw=1.2 if ghost else 2.6, alpha=a, solid_capstyle="round", zorder=z + 1)


def cube(ax, h):
    """The large cube, the two cells, and the cubes of the current scale around them (schematic)."""
    x0, y0, L = 0.22, 4.12, 1.72
    c = np.array([[0.36, 0.60], [0.66, 0.42]])       # centres of the cells, at the distance 0.3 of each other
    ax.add_patch(plt.Rectangle((x0, y0), L, L, fc="#f4f5f7", ec=INK, lw=1.2, zorder=2))
    if h < SPLIT:
        side = 0.42 ** (h / SPLIT)
        t = (1 - side) / 0.58
        boxes = [(0.5 + t * (c.mean(0) - 0.5), side, INK)]
    else:
        side = 0.3 * (0.07 / 0.3) ** ((h - SPLIT) / (LEAF - SPLIT))
        boxes = [(c[0], side, BLUE), (c[1], side, ORANGE)]
    for m, w, col in boxes:
        ax.add_patch(plt.Rectangle((x0 + L * (m[0] - w / 2), y0 + L * (m[1] - w / 2)), L * w, L * w, fc="none", ec=col, lw=2, zorder=4))
    for m, col in zip(c, COL):
        ax.add_patch(plt.Rectangle((x0 + L * (m[0] - 0.035), y0 + L * (m[1] - 0.035)), 0.07 * L, 0.07 * L, fc=col, lw=0, zorder=3))
    u, sides = (0.09, ("left", "right")) if h < SPLIT else (-0.31, ("right", "left"))    # the labels stay clear of the frames
    ax.text(x0 + L * c[0, 0] + u, y0 + L * c[0, 1] + 0.02, "$Q$", fontsize=13, ha=sides[0], va="center", zorder=5)
    ax.text(x0 + L * c[1, 0] - u, y0 + L * c[1, 1] - 0.02, "$Q'$", fontsize=13, ha=sides[1], va="center", zorder=5)
    ax.text(x0, y0 - 0.17, "frame: current scale", fontsize=12, va="center", color=INK)


def draw(M, k):
    fig = plt.figure(figsize=(W, H), dpi=120)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W), ax.set_ylim(0, H), ax.axis("off")
    hs, h = np.linspace(0, LEAF, FRAMES + 1), k * LEAF / FRAMES
    for i, sg in ((0, -1), (1, 1)):                  # two strands: one path while the cells have the same history
        P = np.array([place(u, i) for u in hs])
        P[:, 0] += 0.026 * sg
        ax.plot(P[:, 0], P[:, 1], color=LINE, lw=2, alpha=0.6, zorder=1, solid_capstyle="butt")
        ax.plot(P[:k + 1, 0], P[:k + 1, 1], color=COL[i], lw=3, zorder=2, solid_capstyle="butt")
    both = h < SPLIT + 1e-9
    for g in range(0, k, FRAMES // 4):
        if g * LEAF / FRAMES <= SPLIT + 1e-9:
            ellipse(ax, *place(g * LEAF / FRAMES, 0), M[g, 0], COL, True)
        else:
            for i in (0, 1):
                ellipse(ax, *place(g * LEAF / FRAMES, i), M[g, i], COL[i:i + 1], True)
    if both:
        ellipse(ax, *place(h, 0), M[k, 0], COL, False)
    else:
        for i in (0, 1):
            ellipse(ax, *place(h, i), M[k, i], COL[i:i + 1], False)
    cube(ax, h)
    ax.text(XT + 0.98, TOP - 0.5 * UNIT * SPLIT, "the same\nmatrices", fontsize=13, ha="left", va="center", linespacing=1.3, color=INK if both else SOFT)
    ax.text(XT, TOP - UNIT * (0.62 * LEAF + 0.38 * SPLIT) - 0.12, "independent\nmatrices", fontsize=13, ha="center", va="center", linespacing=1.3, color=SOFT if both else INK)
    for i in (0, 1):
        s = np.linalg.svd(M[k, i])[1][0]
        name = "$Q$" if i == 0 else "$Q'$"
        ax.text(XL[i], 0.67, f"{name}:  stretched $\\times\\,{s:.1f}$\narea $\\times\\,{np.linalg.det(M[k, i]):.2f}$", fontsize=13, ha="center", va="center", color=INK, linespacing=1.4)
    ax.text(0.22, 0.17, r"computed in the limit $\gamma\to0$ (Brownian motion on $\mathbf{SL}(d)$, $d=2$), one sample", fontsize=12, va="center", color=SOFT)
    bx = fig.add_axes([6.62 / W, (TOP - UNIT * LEAF) / H, 1.66 / W, UNIT * LEAF / H])
    L = np.log(np.linalg.norm(M[:, :, :, 0], axis=2))
    bx.plot(L[:k + 1, 0], hs[:k + 1], color=BLUE, lw=2.6)
    bx.plot(L[:k + 1, 1], hs[:k + 1], color=ORANGE, lw=2.6, ls=(0, (2.2, 2.2)) if both else "-", zorder=1 if not both else 3)
    if not both:
        m = hs[:k + 1] <= SPLIT + 1e-9
        bx.plot(L[:k + 1, 1][m], hs[:k + 1][m], color=ORANGE, lw=2.6, ls=(0, (2.2, 2.2)), zorder=3)
    for i in (1, 0):
        bx.plot(L[k, i], h, "o", color=COL[i], ms=8, mec="white", mew=1.2, zorder=5, clip_on=False)
    lo, hi = min(L.min(), 0) - 0.12, L.max() + 0.12
    bx.set_xlim(lo, hi), bx.set_ylim(LEAF, 0), bare(bx)
    bx.axhline(SPLIT, color=LINE, lw=1, ls=(0, (3, 3)), zorder=0)
    bx.set_yticks([0, SPLIT, LEAF], ["scale $3^m$", "distance\nof $Q$ and $Q'$", "size of\n$Q$ and $Q'$"], fontsize=12, linespacing=1.3)
    bx.tick_params(axis="y", labelcolor=INK), bx.tick_params(axis="x", labelsize=12)
    bx.set_xticks([v for v in np.arange(-4, 5) / 2 if lo + 0.25 < v < hi])
    bx.set_title("log length of the\nmarked radius", fontsize=12.5, pad=8, linespacing=1.3)
    return frame(fig)


def palette(im, colors):
    """The palette of an image, and an exact white."""
    p = np.array(im.quantize(colors - 1).getpalette()[: 3 * (colors - 1)], dtype=np.uint8).reshape(-1, 3)
    p = np.concatenate([p[p.min(axis=1) < 246], [[255, 255, 255]]]).astype(np.uint8)
    return Image.fromarray(np.repeat(p[None], 4, axis=0))


def check():
    rng, n, dt = np.random.default_rng(0), 200_000, LEAF / 160
    M = np.tile(np.eye(2), (n, 2, 1, 1))
    for k in range(160):
        X = steps(rng, (n, 2), dt)
        if k < 80:
            X[:, 1] = X[:, 0]
        M = X @ M
    L = np.log(np.linalg.norm(M[..., 0], axis=-1))
    print("determinants", np.linalg.det(M).min(), np.linalg.det(M).max())
    print("log|Me|: mean", L.mean(0), "var", L.var(0), "exact", LEAF / 4, " covariance", np.cov(L.T)[0, 1], "exact", SPLIT / 4)
    print("E|Me|^2", np.exp(2 * L).mean(0), "exact", np.exp(LEAF))
    s = np.linalg.svd(M[:, 0])[1][:, 0]
    print("quartiles of the stretching", np.quantile(s, [0.25, 0.5, 0.75]))
    for seed in range(12):
        P = sample(seed)[-1]
        print(seed, "stretching", np.linalg.svd(P)[1][:, 0].round(2), "log|Me|", np.log(np.linalg.norm(P[:, :, 0], axis=1)).round(2))


if __name__ == "__main__":
    if "--check" in sys.argv:
        check()
    M = sample(SEED)
    ims = [draw(M, k) for k in range(FRAMES + 1)]
    gif(ims, OUT, [900] + [80] * (FRAMES - 1) + [4000], colors=96, palette=palette(ims[-1], 96))
    print(len(ims), "frames", ims[0].size, os.path.getsize(OUT) // 1024, "KB")
