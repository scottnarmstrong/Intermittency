"""inviscid.gif: one fixed flow, and the scalar u and its dissipation nu |grad u|^2 as the molecular diffusivity nu decreases (computed, d = 2)."""
import os

import numpy as np
from PIL import Image

from observe import stripes
from stirred import Solver, blocks, cached, energy, grad, stream, top
from style import BLUE, HEAT, INK, ORANGE, SOFT, bare, empty, frame, gif, plt

GAMMA, SHELLS, N, SEED = 1 / 2, 5, 2187, 14      # shells of length 1, 1/3, ..., 1/243; flow 14 is close to the mean of 16 flows
NU0, NU1 = 8.0, GAMMA ** -0.5 * 3.0 ** (-GAMMA * (SHELLS + 1))      # NU1: to leading order, the effective diffusivity of the scales below 1/243
NUS = np.geomspace(NU0, NU1, 40)
PANEL = 372


def solutions(shells, n, nus, name):
    """For each nu: u on a coarse grid, the mean of nu |grad u|^2 on cells of side 1/81 and in the central square [1/9, 8/9]^2."""
    solver, w, out = [], None, []
    for i, nu in enumerate(nus):
        def one():
            if not solver:
                solver.append(Solver(stream(n, shells, GAMMA, SEED)))
            s = solver[0]
            u = s.solve(nu, w, tol=1e-4, verbose=True)
            D = nu * energy(u) * n ** 2
            return {"u": u[::n // 729, ::n // 729].astype(np.float32), "cells": blocks(D, 81), "nine": blocks(D, 9), "w": (u - s.g).astype(np.float32),
                    "balance": np.array([D.mean(), nu - (s.psi * grad(u)[1]).mean()])}
        r = cached(f"{name}-{i}", one)
        w = r.pop("w", None)                 # the starting guess for the next value of nu
        out.append(r)
    return out


def picture(i, rough, inner, smooth):
    W, H = 1180, 566
    fig = plt.figure(figsize=(W / 100, H / 100), dpi=100)
    place = lambda x, y, w, h: fig.add_axes([x / W, 1 - (y + h) / H, w / W, h / H])
    put = lambda x, y, s, **k: fig.text(x / W, 1 - y / H, s, **{"va": "center", "fontsize": 14, **k})
    x1, x2, y0 = 16, 16 + PANEL + 26, 76
    x3 = x2 + PANEL + 36
    r = rough[i]
    ax = place(x1, y0, PANEL, PANEL)
    ax.imshow(stripes(r["u"], PANEL, PANEL), interpolation="nearest")
    empty(ax)
    ax = place(x2, y0, PANEL, PANEL)
    v = np.sqrt(np.clip(r["cells"] / r["cells"].mean() / 8, 0, 1))
    ax.imshow(v.T, origin="lower", cmap=HEAT, vmin=0, vmax=1, interpolation="nearest", extent=(0, 1, 0, 1))
    ax.plot([1 / 9, 8 / 9, 8 / 9, 1 / 9, 1 / 9], [1 / 9, 1 / 9, 8 / 9, 8 / 9, 1 / 9], color="white", lw=1.3, ls=(0, (5, 4)))
    ax.set_xlim(0, 1), ax.set_ylim(0, 1)
    empty(ax)
    put(x1, 28, "The scalar $u$", fontsize=15, weight="bold")
    put(x1, 55, rf"the flow is fixed,  $\nu={NUS[i]:.{1 if NUS[i] >= 0.995 else 2 if NUS[i] >= 0.0995 else 3}f}$", fontsize=15)
    put(x2, 28, "Where it is dissipated", fontsize=15, weight="bold")
    put(x2, 55, r"$\nu|\nabla u|^2$ / mean,  on cells of side $1/81$")
    ax = place(x2 + 40, y0 + PANEL + 12, 200, 13)
    ax.imshow(np.linspace(0, 1, 200)[None], cmap=HEAT, aspect="auto", extent=(0, 1, 0, 1))
    ax.set_yticks([]), ax.set_xticks(np.sqrt(np.array([0, 1, 4, 8]) / 8), ["0", "1 (mean)", "4", "≥ 8"], fontsize=12.5)
    ax.tick_params(length=3, pad=2)
    for s in ax.spines.values():
        s.set_visible(False)
    put(x3, 28, "The dissipation persists", fontsize=15, weight="bold")
    put(x3, 55, r"mean of $\nu|\nabla u|^2$ in the dashed box", color=SOFT)
    ax = place(x3 + 34, 84, 300, y0 + PANEL - 84)
    ax.plot(NUS, NUS, color="#9aa0aa", lw=2, ls=(0, (4, 3)))
    ax.plot(smooth[0], smooth[1], color=BLUE, lw=2.2)
    ax.plot(NUS, inner, color=ORANGE, lw=1.4, alpha=0.35)
    ax.plot(NUS[:i + 1], inner[:i + 1], color=ORANGE, lw=3)
    ax.plot(NUS[i], inner[i], "o", color=ORANGE, ms=10, clip_on=False, zorder=9)
    ax.set_xscale("log"), ax.set_yscale("log")
    ax.set_xlim(NU0 * 1.12, NU1 * 0.93), ax.set_ylim(0.09, 10)
    ax.set_xticks([8, 2, 0.5, 0.1], ["8", "2", "0.5", "0.1"], fontsize=13)
    ax.set_yticks([0.1, 1, 8], ["0.1", "1", "8"], fontsize=13)
    ax.minorticks_off()
    ax.set_xlabel(r"molecular diffusivity $\nu$", fontsize=13.5, labelpad=3)
    bare(ax)
    for y, c, text, style in ((0.30, ORANGE, "all the eddies", "-"), (0.195, BLUE, "only the largest", "-"), (0.127, "#9aa0aa", "no flow", (0, (3, 2)))):
        ax.plot([6.9, 4.6], [y, y], color=c, lw=3, ls=style)
        ax.text(4.0, y, text, fontsize=13.5, va="center", color=INK)
    put(x1, H - 18, r"One simulated flow, $d=2$, $\gamma=1/2$: independent eddies of sizes $1,\ 1/3,\ \ldots,\ 1/243$, with the same law up to scaling.",
        fontsize=13.5, color=SOFT)
    return frame(fig)


if __name__ == "__main__":
    rough = solutions(SHELLS, N, NUS, "inviscid-rough")
    smooth = solutions(0, 729, NUS[::3], "inviscid-smooth")
    centre = lambda r: r["nine"][1:-1, 1:-1].mean()
    inner = np.array([centre(r) for r in rough])
    print("total ", np.round([r["cells"].mean() for r in rough[::3]], 3))
    print("centre", np.round(inner[::3], 3))
    print("largest eddies only, centre", np.round([centre(r) for r in smooth], 3))
    print("energy balance, largest relative error", max(abs(r["balance"][0] / r["balance"][1] - 1) for r in rough + smooth))
    last = rough[-1]
    for i in (0, 10, 20, 30, 36):
        print(f"nu={NUS[i]:.3f}: |u-u_last| max {abs(rough[i]['u'] - last['u']).max():.3f}, "
              f"correlation of the cell dissipations with the last {np.corrcoef(rough[i]['cells'].ravel(), last['cells'].ravel())[0, 1]:.3f}, "
              f"top 10% {top(rough[i]['cells']):.3f}")
    ims = [picture(i, rough, inner, (NUS[::3], [centre(r) for r in smooth])) for i in range(len(NUS))]
    ims = [ims[0]] + ims
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "inviscid.gif")
    gif(ims, out, [900] + [170] * (len(ims) - 2) + [3500], colors=200)
    print(len(ims), "frames", os.path.getsize(out) / 1e6, "MB")
