"""observe.gif: the averaged gradient (grad u)_r over cells of side r, for r = 1/3, ..., 1/243, in one realization of the flow (computed, d = 2)."""
import os

import numpy as np
from PIL import Image

from stirred import Solver, blocks, cached, energy, flatness, grad, stream, top
from style import FIELD, HEAT, INK, LINE, ORANGE, BLUE, SOFT, bare, empty, frame, gif, plt

GAMMA, SHELLS, N = 1 / 3, 5, 2187            # shells of length 1, 1/3, ..., 3^(-SHELLS)
NU = GAMMA ** -0.5 * 3.0 ** (-GAMMA * (SHELLS + 1))   # to leading order, the effective diffusivity of all the smaller scales
SIDES = [3, 9, 27, 81, 243]
PANEL = 372                                  # pixels


def velocity(psi):
    return np.stack([np.gradient(psi, axis=1), -np.gradient(psi, axis=0)]) * psi.shape[0]


def ensemble():
    """The flatness at each r for 40 realizations on a coarser grid; the one which is closest to the median is drawn."""
    out = []
    for seed in range(1, 41):
        psi = stream(729, 4, GAMMA, seed)
        nu = GAMMA ** -0.5 * 3.0 ** (-GAMMA * 5)
        G = grad(Solver(psi).solve(nu, tol=1e-4))
        out.append([flatness((blocks(G, n) ** 2).sum(0)) for n in SIDES[:4]])
    return {"flat": np.array(out)}


def realization(seed):
    psi = stream(N, SHELLS, GAMMA, seed)
    s = Solver(psi)
    u = s.solve(NU, tol=1e-5, verbose=True)
    G, V = grad(u), velocity(psi)
    print("energy balance:", NU * energy(u).sum(), NU - (s.psi * G[1]).mean())
    out = {f"g{n}": (blocks(G, n) ** 2).sum(0) for n in SIDES}
    out.update({f"v{n}": (blocks(V, n) ** 2).sum(0) for n in SIDES}, u=u[1::3, 1::3].astype(np.float32))
    return out


def stripes(u, width, height, bands=16):
    """The values of u in color, in bands of two tones: u crosses one band when it changes by 1/bands. An image with the first index along x_1."""
    big = np.asarray(Image.fromarray(np.asarray(u, np.float32)).resize((height * 6, width * 6), Image.BILINEAR))
    rgb = FIELD(np.clip(big, 0, 1))[..., :3]
    dark = np.floor(big * bands) % 2 == 1
    rgb = np.where(dark[..., None], rgb * 0.62, 1 - (1 - rgb) * 0.8)
    im = Image.fromarray((rgb * 255).astype(np.uint8).transpose(1, 0, 2)[::-1])
    return np.asarray(im.resize((width, height), Image.BOX), float) / 255


def cells(e):
    """The map of e / mean, with a fixed color scale: 0 dark, 1 (the mean) blue, 8 and more orange."""
    v = np.sqrt(np.clip(e / e.mean() / 8, 0, 1))
    im = Image.fromarray((HEAT(v)[..., :3] * 255).astype(np.uint8).transpose(1, 0, 2)[::-1])
    return np.asarray(im.resize((PANEL, PANEL), Image.NEAREST if e.shape[0] <= 81 else Image.BOX), float) / 255


def picture(j, t, data, left, strip, maps):
    """The frame between level j and level j + 1, at the fraction t of the transition."""
    W, H = 1180, 566
    fig = plt.figure(figsize=(W / 100, H / 100), dpi=100)
    place = lambda x, y, w, h: fig.add_axes([x / W, 1 - (y + h) / H, w / W, h / H])
    x1, x2, y0 = 16, 16 + PANEL + 26, 94
    n = SIDES[j]
    name = rf"$r=1/{n}$"
    ax = place(x1, y0 - 19, PANEL, 13)
    ax.imshow(strip, aspect="auto", interpolation="nearest")
    empty(ax)
    ax = place(x1, y0, PANEL, PANEL)
    ax.imshow(left, extent=(0, 1, 0, 1), interpolation="antialiased")
    empty(ax)
    if n <= 27:
        for c in np.arange(1, n) / n:
            ax.axhline(c, color="white", lw=1.1 if n < 27 else 0.6, alpha=0.75 * (1 - t))
            ax.axvline(c, color="white", lw=1.1 if n < 27 else 0.6, alpha=0.75 * (1 - t))
    ax = place(x2, y0, PANEL, PANEL)
    ax.imshow(maps[j] if t == 0 else (1 - t) * maps[j] + t * maps[j + 1], extent=(0, 1, 0, 1), interpolation="nearest")
    empty(ax)
    put = lambda x, y, s, **k: fig.text(x / W, 1 - y / H, s, **{"va": "center", "fontsize": 14, **k})
    put(x1, 28, "The scalar $u$, stirred by the flow", fontsize=15, weight="bold")
    put(x1, 55, r"strip: without the flow, $u=e\cdot x$", color=SOFT)
    put(x2, 28, "Its gradient, averaged over cells", fontsize=15, weight="bold")
    put(x2, 55, r"$|(\nabla u)_r|^2$ / mean,   cells of side " + name, color=INK)
    # color scale
    ax = place(x2 + 40, y0 + PANEL + 12, 200, 13)
    ax.imshow(np.linspace(0, 1, 200)[None], cmap=HEAT, aspect="auto", extent=(0, 1, 0, 1))
    ax.set_yticks([]), ax.set_xticks(np.sqrt(np.array([0, 1, 4, 8]) / 8), ["0", "1 (mean)", "4", "≥ 8"], fontsize=12.5)
    ax.tick_params(length=3, pad=2)
    for s in ax.spines.values():
        s.set_visible(False)
    # numbers
    x3 = x2 + PANEL + 36
    share = [top(data[f"g{k}"]) for k in SIDES]
    put(x3, 28, "More and more uneven", fontsize=15, weight="bold")
    put(x3, 84, f"{100 * share[j]:.0f} %", fontsize=34, color=ORANGE, weight="bold")
    put(x3, 128, r"of $\sum\,|(\nabla u)_r|^2$ is in 10 % of the cells")
    put(x3, 176, r"flatness  $\langle|\cdot|^4\rangle\,/\,\langle|\cdot|^2\rangle^2$", color=SOFT)
    ax = place(x3 + 26, 198, 304, y0 + PANEL - 198)
    k = np.arange(len(SIDES))
    F = [flatness(data[f"g{i}"]) for i in SIDES]
    V = [flatness(data[f"v{i}"]) for i in SIDES]
    ax.plot(k[:j + 1], F[:j + 1], "o-", color=ORANGE, ms=7, lw=2.5, clip_on=False)
    ax.plot(k[:j + 1], V[:j + 1], "s-", color=BLUE, ms=6, lw=2.5, clip_on=False)
    ax.set_xlim(-0.25, 4.25), ax.set_ylim(0, 1.08 * max(F))
    ax.set_xticks(k, [f"1/{i}" for i in SIDES], fontsize=13)
    ax.set_yticks([0, 2, 4, 6, 8], ["0", "2", "4", "6", "8"], fontsize=13)
    ax.set_xlabel("side $r$ of the cells", fontsize=13.5, labelpad=3)
    bare(ax)
    ax.text(2.45, 0.60 * max(F), "gradient of $u$", color=ORANGE, fontsize=14.5, ha="right")
    ax.text(4.25, 0.45, "velocity of the flow", color=BLUE, fontsize=14.5, ha="right")
    put(x1, H - 18, r"One simulated flow, $d=2$, $\gamma=1/3$: independent eddies of sizes $1,\ 1/3,\ \ldots,\ 1/243$, "
        "with the same law up to scaling.", fontsize=13.5, color=SOFT)
    return frame(fig)


if __name__ == "__main__":
    flat = cached("observe-ensemble", ensemble)["flat"]
    seed = 1 + int(np.argmin(np.sum((np.log(flat) - np.log(np.median(flat, 0))) ** 2, axis=1)))
    print("medians of the flatness", np.round(np.median(flat, 0), 2), "seed", seed, np.round(flat[seed - 1], 2))
    data = cached(f"observe-{seed}", lambda: realization(seed))
    for n in SIDES:
        g, v = data[f"g{n}"], data[f"v{n}"]
        print(f"r=1/{n}: mean {g.mean():.3f}, flatness {flatness(g):.2f}, top 10% {top(g):.3f}, flow {flatness(v):.2f}")
    left = stripes(data["u"], PANEL, PANEL)
    strip = stripes(np.linspace(0, 1, 2 * PANEL)[:, None] * np.ones(26), PANEL, 13)
    maps = [cells(data[f"g{n}"]) for n in SIDES]
    seq, ms = [], []
    for j in range(len(SIDES)):
        seq.append((j, 0.0)), ms.append(1500)
        if j < len(SIDES) - 1:
            for t in np.arange(1, 11) / 11:
                seq.append((j, t)), ms.append(70)
    ims = [picture(j, t, data, left, strip, maps) for j, t in seq]
    ms[-1] = 3500
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "observe.gif")
    gif(ims, out, ms, colors=200)
    print(len(ims), "frames", os.path.getsize(out) / 1e6, "MB")
