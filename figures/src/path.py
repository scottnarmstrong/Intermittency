"""path.gif: one diffusing particle in the flow, the scalar u along its path, and the dissipation it has met (computed, d = 2)."""
import os

import numpy as np
from PIL import Image
from scipy.ndimage import map_coordinates, spline_filter

from stirred import Solver, cached, energy, grad, stream, top
from style import BLUE, INK, ORANGE, SOFT, bare, empty, frame, gif, plt

GAMMA, SHELLS, N, SEED = 1 / 2, 4, 729, 14                          # the flow of inviscid.py, with the eddies of sizes 1, 1/3, ..., 1/81
NU = GAMMA ** -0.5 * 3.0 ** (-GAMMA * (SHELLS + 1))
DT, KEEP, PARTICLES, ONE = 2e-6, 10, 200, 57                        # time step, steps between two records, particles, the particle which is drawn
PIECES, PANEL, BANDS = 100, 436, 16


def simulate():
    """Euler steps for dX = b dt + (2 nu)^(1/2) dW, b = (d_2 psi, -d_1 psi), from uniform points of the central square of side 1/9."""
    psi = stream(N, SHELLS, GAMMA, SEED)
    u = Solver(psi).solve(NU, tol=1e-6, verbose=True)
    print("mean dissipation", NU * energy(u).sum())
    G = grad(u)
    fields = [np.gradient(psi, axis=1) * N, -np.gradient(psi, axis=0) * N, (G ** 2).sum(0)]
    rng = np.random.default_rng(5)
    X, A, alive, out = rng.uniform(4 / 9, 5 / 9, (2, PARTICLES)), np.zeros(PARTICLES), np.ones(PARTICLES, bool), []
    for i in range(1_000_000):
        if i % KEEP == 0:
            out.append(np.concatenate([X, A[None], alive[None]]))
        b1, b2, e = [map_coordinates(f, X * N - 0.5, order=1, mode="nearest") for f in fields]
        A = A + 2 * NU * e * DT * alive
        X = np.where(alive, X + np.stack([b1, b2]) * DT + np.sqrt(2 * NU * DT) * rng.standard_normal(X.shape), X)
        alive = alive & ((X > 0) & (X < 1)).all(0)
        if not alive.any():
            break
    out.append(np.concatenate([X, A[None], alive[None]]))
    return {"u": u, "paths": np.array(out)}


def gray(u):
    """The values of u in gray (0 light, 1 dark), in bands of two tones."""
    return 0.99 - 0.34 * u - 0.13 * (np.floor(u * BANDS) % 2)


def picture(j, d):
    """The first j of the PIECES equal pieces of the time interval."""
    W, H = 1180, 620
    fig = plt.figure(figsize=(W / 100, H / 100), dpi=100)
    place = lambda x, y, w, h: fig.add_axes([x / W, 1 - (y + h) / H, w / W, h / H])
    put = lambda x, y, s, **k: fig.text(x / W, 1 - y / H, s, **{"va": "center", "fontsize": 14, **k})
    x1, x2, y0 = 16, PANEL + 82, 76
    n = d["cut"][j]
    ax = place(x1, y0, PANEL, PANEL)
    ax.imshow(d["map"], extent=(0, 1, 0, 1), interpolation="nearest", cmap="gray", vmin=0, vmax=1)
    empty(ax)
    bx = place(x2, y0, W - x2 - 24, 214)
    level = np.linspace(0, 1, 640)[:, None]
    bx.imshow(gray(level), extent=(0, d["t"][-1], 0, 1), origin="lower", aspect="auto", cmap="gray", vmin=0, vmax=1, interpolation="nearest")
    cx = place(x2, y0 + 214 + 58, W - x2 - 24, PANEL - 214 - 58)
    for i in range(j):
        s = slice(d["cut"][i], d["cut"][i + 1] + 1)
        c, z = (ORANGE, 4) if d["fast"][i] else (BLUE, 3)
        ax.plot(d["x"][0, s], d["x"][1, s], color=c, lw=1.7 if d["fast"][i] else 1.1, zorder=z, solid_capstyle="round")
        bx.plot(d["t"][s], d["v"][s], color=c, lw=1.7, zorder=z)
        cx.plot(d["t"][s], d["A"][s], color=c, lw=3.2, zorder=z, solid_capstyle="round")
    for a, x, y in ((ax, *d["x"][:, n]), (bx, d["t"][n], d["v"][n]), (cx, d["t"][n], d["A"][n])):
        a.plot(x, y, "o", ms=10, color=INK, mec="white", mew=1.6, zorder=9, clip_on=False)
    ax.set_xlim(0, 1), ax.set_ylim(0, 1)
    for a in (bx, cx):
        a.set_xlim(0, d["t"][-1]), bare(a)
        a.set_xticks([0, 0.05, 0.1, 0.15], [] if a is bx else ["0", "0.05", "0.1", "0.15"], fontsize=13)
    bx.set_ylim(0, 1), bx.set_yticks([0, 0.5, 1], ["0", "0.5", "1"], fontsize=13)
    cx.set_ylim(0, 1.06 * d["A"][-1]), cx.set_yticks([0, 0.1], ["0", "0.1"], fontsize=13)
    put(x1, 28, "A diffusing particle in the flow", fontsize=15, weight="bold")
    put(x1, 55, "gray bands: the values of the scalar $u$", color=SOFT)
    put(x2, 28, "The scalar along the path", fontsize=15, weight="bold")
    put(x2, 55, "$u(X_t)$, on the same gray bands", color=SOFT)
    put(x2, y0 + 214 + 32, "Its clock: the dissipation it has met", fontsize=15, weight="bold")
    cx.text(0.02, 0.93, r"$A_t=\int_0^t2\nu\,|\nabla u(X_s)|^2\,ds$", transform=cx.transAxes, fontsize=16, va="top")
    cx.text(0.02, 0.53, f"orange: the fastest {100 * np.mean(d['fast']):.0f} % of the time,\n{100 * d['share']:.0f} % of the clock", transform=cx.transAxes, fontsize=13.5,
            va="top", color="#c4531a", linespacing=1.35)
    cx.set_xlabel("time $t$", fontsize=13.5, labelpad=1)
    put(x1, H - 46, "Where the bands are narrow, the gradient of $u$ is large: there the clock runs fast, and the scalar changes quickly.", fontsize=14.5)
    put(x1, H - 18, r"One simulated path, $d=2$, $\gamma=1/2$, eddies of sizes $1,\ 1/3,\ \ldots,\ 1/81$.", fontsize=13, color=SOFT)
    return frame(fig)


def share(A):
    """The part of A gained in the tenth of the PIECES in which it grows fastest."""
    return top(np.diff(np.interp(np.linspace(0, len(A) - 1, PIECES + 1), np.arange(len(A)), A)))


if __name__ == "__main__":
    z = cached("path", simulate)
    u, p = z["u"], z["paths"]
    values = spline_filter(u, 3)
    U = lambda x: map_coordinates(values, x * N, order=3, prefilter=False, mode="nearest")
    end = [int(p[:, 3, i].sum()) for i in range(PARTICLES)]
    M = np.array([U(p[end[i], :2, i:i + 1])[0] - U(p[0, :2, i:i + 1])[0] for i in range(PARTICLES)])
    A = p[-1, 2]
    s = np.array([share(p[:end[i] + 1, 2, i]) for i in range(PARTICLES)])
    print(f"at the exit: mean M {M.mean():.3f} +- {M.std() / PARTICLES ** 0.5:.3f}, mean M^2 {np.mean(M ** 2):.4f} +- {np.std(M ** 2) / PARTICLES ** 0.5:.4f}, "
          f"mean A {A.mean():.4f} +- {A.std() / PARTICLES ** 0.5:.4f}")
    print(f"share of A in a tenth of the time: quartiles {np.quantile(s, [0.25, 0.5, 0.75]).round(3)}, the drawn particle {s[ONE]:.3f}")
    n = end[ONE] + 1
    x = np.clip(p[:n, :2, ONE].T, 0, 1)
    cut = np.linspace(0, n - 1, PIECES + 1).round().astype(int)
    gain = np.diff(p[cut, 2, ONE])
    side = (np.arange(6 * PANEL) + 0.5) / (6 * PANEL)
    fine = map_coordinates(u, np.stack(np.meshgrid(side, side, indexing="ij")) * N, order=1)
    img = Image.fromarray(gray(fine).T[::-1].astype(np.float32)).resize((PANEL, PANEL), Image.BOX)
    d = {"x": x, "t": np.arange(n) * DT * KEEP, "v": U(x), "A": p[:n, 2, ONE], "cut": cut, "fast": gain >= np.sort(gain)[-PIECES // 10],
         "share": s[ONE], "map": np.asarray(img)}
    print("exit time", d["t"][-1], "A", d["A"][-1], "u from", d["v"][0], "to", d["v"][-1])
    ims = [picture(j, d) for j in range(1, PIECES + 1)]
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "path.gif")
    pal = ims[-1].copy()                                             # give the thin colored lines their share of the palette
    for i, c in enumerate((ORANGE, BLUE, "#c4531a", INK)):
        pal.paste(c, (i * 150, 0, i * 150 + 150, 150))
    gif(ims, out, 110, last=4000, colors=128, palette=pal)
    print(len(ims), "frames", os.path.getsize(out) / 1e6, "MB")
