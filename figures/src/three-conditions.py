"""Figure three-conditions.svg: the quadratic polynomials with Lambda(0) = 0 and Lambda(2) = gamma, and the one selected by Lambda(-d) = 0 (Section 1.3, d = 3)."""
import os
import numpy as np
from style import plt, INK, SOFT, LINE, BLUE, ORANGE, empty, save

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "three-conditions.svg")
D = 3


def family(p, mu):
    """Quadratic through (0,0) and (2,1), in units of gamma; mu is the intermittency coefficient in units of gamma."""
    return p / 2 + mu * p * (p - 2) / 8


def A(p):
    return p * (p + D) / (2 * (D + 2))


p, star = np.linspace(-D - 1, 5, 181), 4 / (D + 2)
assert np.allclose(family(p, star), A(p)) and abs(family(-D, star)) < 1e-12
q = np.linspace(0, 3, 7)                                    # the normalized moments give mu: Lambda(2q) - q Lambda(2) = mu q(q-1)/2
assert all(np.allclose(family(2 * q, m) - q * family(2, m), m * q * (q - 1) / 2) for m in (0, 0.5, star, 1.4))

fig = plt.figure(figsize=(8.85, 5.3))
ax = fig.add_axes([0.01, 0.01, 0.98, 0.98])
ax.set_xlim(-4.45, 7.75), ax.set_ylim(-3.0, 5.95), empty(ax)
ax.annotate("", (5.75, 0), (-4.35, 0), arrowprops=dict(arrowstyle="-|>", color=SOFT, lw=1, shrinkA=0, shrinkB=0), zorder=0)
ax.annotate("", (0, 5.75), (0, -1.55), arrowprops=dict(arrowstyle="-|>", color=SOFT, lw=1, shrinkA=0, shrinkB=0), zorder=0)
ax.text(5.85, 0, "$p$", fontsize=15, va="center"), ax.text(0.13, 5.6, r"$\Lambda(p)$", fontsize=15, va="center")
for mu in np.arange(0, 1.75, 0.2):
    if abs(mu - star) > 1e-9:
        ax.plot(p, family(p, mu), color=LINE, lw=1.3, zorder=1)
ax.plot(p, A(p), color=BLUE, lw=3.4, zorder=3)
ax.plot([-D, -D], [0, -1.98], color=ORANGE, lw=1.4, zorder=2)
for x, y, c in ((0, 0, INK), (2, 1, INK), (-D, 0, ORANGE)):
    ax.plot([x], [y], "o", color=c, ms=12, mec="white", mew=1.8, zorder=5)
for x, y, name, eq in ((0.15, -0.42, "trivial", r"$\Lambda(0)=0$"), (2.22, 0.80, "balance of energy", r"$\Lambda(2)=\gamma$"),
                       (-4.2, -2.25, "incompressibility", r"$\Lambda(-d)=0$")):
    ax.text(x, y, name, fontsize=13.5, va="center", weight="bold")
    ax.text(x, y - 0.42, eq, fontsize=14, va="center")
ax.text(-4.2, 4.75, "two conditions leave one free\nparameter $\\mu$; the third fixes it", fontsize=13, va="center", linespacing=1.45, color=INK)
ax.text(5.12, family(5, 0) - 0.03, r"$\mu=0$", fontsize=13, va="center", color=SOFT)
ax.text(5.12, family(5, 1.6) + 0.03, r"$\mu=1.6\,\gamma$", fontsize=13, va="center", color=SOFT)
ax.text(5.12, A(5) + 0.05, r"$\mu=\dfrac{4\gamma}{d+2}$", fontsize=15, va="center")
ax.plot([2.55, 3.05], [-1.42, -1.42], color=BLUE, lw=3.4)
ax.text(3.2, -1.42, r"$\Lambda(p)=\gamma A_d(p)=\dfrac{\gamma\,p(p+d)}{2(d+2)}$", fontsize=16, va="center")
ax.text(7.65, -2.67, "drawn for $d=3$, to leading order in $\\gamma$", fontsize=12, va="center", ha="right", color=SOFT)
save(fig, OUT)
if "PREVIEW" in os.environ:
    save(fig, os.path.join(os.environ["PREVIEW"], "three-conditions.png"))
