"""Figure exponents.svg: the exponents of the increments, formula (1.4) of the paper, for gamma = 0.1 and d = 2, 3, and their anomalous part in units of gamma."""
import os
import numpy as np
from style import plt, INK, SOFT, BLUE, ORANGE, bare, save

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "exponents.svg")
GAMMA, PMAX = 0.1, 12
DASH = {2: "-", 3: (0, (5, 2))}


def A(p, d):
    return p * (p + d) / (2 * (d + 2))


def line(p):
    return p * (1 - GAMMA / 2)


def zeta(p, d):
    return p - GAMMA * A(p, d)


def anomaly(p, d):
    """The gap between line and curve, divided by gamma."""
    return p * (p - 2) / (2 * (d + 2))


p, low = np.linspace(2, PMAX, 201), np.linspace(0, 2, 11)
for d in DASH:
    assert np.allclose(line(p) - zeta(p, d), GAMMA * anomaly(p, d))

fig = plt.figure(figsize=(8.85, 5.1))
ax, bx = fig.add_axes([0.05, 0.27, 0.52, 0.65]), fig.add_axes([0.68, 0.27, 0.30, 0.65])

ax.fill_between(p, zeta(p, 2), line(p), color=ORANGE, alpha=0.18, lw=0)
ax.plot(low, line(low), color=SOFT, lw=1.6, ls=(0, (1.5, 2)))
ax.plot(p, line(p), color=SOFT, lw=2)
for d, ls in DASH.items():
    ax.plot(p, zeta(p, d), color=BLUE, lw=2.4, ls=ls, label=rf"$\zeta_p$ for $d={d}$")
    bx.plot(p, anomaly(p, d), color=ORANGE, lw=2.4, ls=ls)
ax.plot([2], [line(2)], "o", color=INK, ms=7.5, mec="white", mew=1.2, zorder=5)
ax.annotate("$p=2$: they touch\n(balance of energy)", (2, line(2)), (3.2, 0.95), fontsize=12, va="center", linespacing=1.35,
            arrowprops=dict(arrowstyle="-", color=SOFT, lw=1, shrinkA=2, shrinkB=5))
ax.text(6.0, 7.55, "Obukhov and Corrsin:\n" + r"$p\,(1-\gamma/2)$", ha="right", va="center", fontsize=12.5, linespacing=1.4)
ax.annotate("", (11.5, zeta(11.5, 2) - 0.05), (11.5, line(11.5) + 0.05), arrowprops=dict(arrowstyle="<->", color=ORANGE, lw=2, shrinkA=0, shrinkB=0))
ax.annotate("the anomaly", (11.42, 10.55), (9.0, 11.35), ha="right", va="center", fontsize=13, weight="bold",
            arrowprops=dict(arrowstyle="-", color=SOFT, lw=1, shrinkA=3, shrinkB=2))
ax.legend(loc="lower right", bbox_to_anchor=(1.01, 0.27), frameon=False, fontsize=12.5, handlelength=2.4, labelspacing=0.35)
ax.set_xlim(0, 12.1), ax.set_ylim(0, 12), bare(ax)
ax.set_xticks(range(0, 13, 2)), ax.set_yticks(range(0, 13, 4))
ax.set_title(r"exponents $\zeta_p$ of the increments, at $\gamma=0.1$", loc="left", fontsize=13)

bx.set_xlim(2, 12.1), bx.set_ylim(0, 15.6), bare(bx)
bx.set_xticks(range(2, 13, 2)), bx.set_yticks(range(0, 16, 5))
bx.set_title(r"the anomaly, divided by $\gamma$", loc="left", fontsize=13)
bx.text(8.7, anomaly(9, 2) + 0.55, "$d=2$", ha="right", fontsize=12.5)
bx.text(10.1, anomaly(10, 3) - 1.3, "$d=3$", ha="left", fontsize=12.5)
bx.text(2.5, 13.2, r"$\frac{p(p-2)}{2(d+2)}$", fontsize=18, va="center")
for a in (ax, bx):
    a.set_xlabel("order $p$ of the moment", fontsize=12.5)
fig.text(0.05, 0.06, "Leading order as $\\gamma\\to0$. The theorems hold for small $\\gamma$ and for $p$ from 2 to nearly $\\gamma^{-1/2}$;\n"
         "the picture, at $\\gamma=0.1$, goes far beyond this range to make the gap visible.", fontsize=12, color=SOFT, va="center", linespacing=1.45)

save(fig, OUT)
if "PREVIEW" in os.environ:
    save(fig, os.path.join(os.environ["PREVIEW"], "exponents.png"))
