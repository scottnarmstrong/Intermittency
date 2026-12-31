"""Figure spectrum.svg: the lognormal parabola d - (d + a - t)^2 / (4a), a = 2 gamma/(d+2), in units of a, with its tangents of slope q = 0, 1, 2 (exact formula)."""
import os
import sys
import numpy as np
from style import plt, INK, SOFT, LINE, BLUE, ORANGE, bare, save

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spectrum.svg")


def F(s):
    """(F_0(t) - d) / a at the level t = d + s a."""
    return -(1 - s) ** 2 / 4


def T(q):
    """T_0(q) = d(q-1) - a q(q-1); the tangent t -> qt - T_0(q) is d + a (q s + q(q-1)) at t = d + s a."""
    return q * (q - 1)


if __name__ == "__main__":
    if "--check" in sys.argv:
        for d, g in ((2, 0.1), (3, 0.05)):
            a = 2 * g / (d + 2)
            t = np.linspace(d - 5 * a, d + 3 * a, 9)
            q = np.linspace(-6, 6, 2400001)
            T0 = d * (q - 1) - a * q * (q - 1)
            leg = np.array([(q * x - T0).min() for x in t])
            print(d, g, "largest difference to the numerical Legendre transform of T_0:", np.abs(leg - d + (d + a - t) ** 2 / (4 * a)).max(),
                  " and to the units of the figure:", np.abs(d + a * F((t - d) / a) - leg).max())
        for q in (0, 1, 2):
            s = 1 - 2 * q
            print("q", q, "touches at s =", s, " F =", F(s), " tangent there =", q * s + T(q), " slope of F =", (1 - s) / 2)
    fig = plt.figure(figsize=(8.5, 5.75))
    ax = fig.add_axes([0.1, 0.12, 0.885, 0.79])
    x0, x1, y0 = -4.6, 5.55, -5.15
    y1 = y0 + (x1 - x0) * (5.75 * 0.79) / (8.5 * 0.885)            # equal units on the two axes, so that slopes are true
    ends = {0: (-1.1, 2.2), 1: (-3.3, 0.62), 2: (-3.55, -0.72)}
    for q, (u0, u1) in ends.items():
        ax.plot([u0, u1], [q * u0 + T(q), q * u1 + T(q)], color=ORANGE if q == 1 else SOFT, lw=1.5, zorder=2)
    s, r = np.linspace(1 - 2 * (-0.1 - y0) ** 0.5, 0, 200), np.linspace(0, 1, 60)
    ax.plot(s, F(s), color=BLUE, lw=3.6, zorder=3)
    ax.plot(r, F(r), color=BLUE, lw=3.6, ls=(0, (1.5, 1.0)), zorder=3)
    for q in (0, 1, 2):
        t = 1 - 2 * q
        ax.plot([t, t], [y0, F(t)], color=LINE, lw=1, ls=(0, (3, 3)), zorder=1)
        ax.plot([x0, t], [F(t), F(t)], color=LINE, lw=1, ls=(0, (3, 3)), zorder=1)
        ax.plot([t], [F(t)], "o", ms=10, color=ORANGE if q == 1 else INK, mec="white", mew=1.3, zorder=5)
    ax.plot([0, 0], [y0, F(0)], color=LINE, lw=1.2, zorder=1)
    ax.text(2.3, 0, "$q=0$", fontsize=15, va="center")
    ax.text(0.7, 0.66, "$q=1$", fontsize=15, va="center", color=INK)
    ax.text(-0.78, 0.66, "$q=2$", fontsize=15, ha="center", va="center")
    ax.text(-0.72, -1.3, "the dissipation is here", fontsize=12.5, va="center", bbox=dict(fc="white", ec="none", pad=1.5))
    ax.text(-2.72, -4.1, "the second moment is here", fontsize=12.5, va="center", bbox=dict(fc="white", ec="none", pad=1.5))
    ax.text(1.18, -0.36, "the quiet regions", fontsize=12.5, va="center")
    x, y = 1.25, -1.75
    ax.plot([x, x + 0.5], [y, y], color=BLUE, lw=3.6)
    ax.text(x + 0.68, y, "$t<d$: theorem at fixed small $\\gamma$,\nwith an error $O(\\gamma/|\\log\\gamma|)$", fontsize=12.5, va="center", linespacing=1.35)
    ax.plot([x, x + 0.5], [y - 1.0, y - 1.0], color=BLUE, lw=3.6, ls=(0, (1.5, 1.0)))
    ax.text(x + 0.68, y - 1.0, "$d\\leq t\\leq d+a$: only to leading\norder as $\\gamma\\to0$", fontsize=12.5, va="center", linespacing=1.35)
    ax.plot([x, x + 0.5], [y - 2.0, y - 2.0], color=SOFT, lw=1.5)
    ax.text(x + 0.68, y - 2.0, "tangent of slope $q$,\nthe order of the moment", fontsize=12.5, va="center", linespacing=1.35)
    ax.text(x + 0.68, y - 2.9, r"$a=\frac{2\gamma}{d+2}$", fontsize=17, va="center")
    ax.set_xlim(x0, x1), ax.set_ylim(y0, y1), bare(ax)
    ax.set_xticks([-3, -1, 0, 1], ["$d-3a$", "$d-a$", "$d$", "$d+a$"], fontsize=14)
    ax.set_yticks([0, -1, -4], ["$d$", "$d-a$", "$d-4a$"], fontsize=14)
    ax.tick_params(length=0, labelcolor=INK)
    ax.set_xlabel("local dimension $t$ of the dissipation", fontsize=13, loc="right", labelpad=4)
    fig.text(0.02, 0.965, "dimension of the set of points where the local dimension is $t$", fontsize=13, va="center")
    save(fig, OUT)
    print(os.path.getsize(OUT) // 1024, "KB")
