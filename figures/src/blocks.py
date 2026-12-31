"""Figure blocks.svg: the proof (Section 1.4), a schematic picture: gains and errors of log S_p in blocks of h scales; the values of b_j are generated."""
import os
import numpy as np
from style import plt, INK, SOFT, LINE, BLUE, ORANGE, empty, save

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "blocks.svg")
BLOCKS, BAND, SECOND = 7, 1.25, 0.09                       # heights in units of the gain of one block; schematic
LOW, BASE, SUM = 1.25, 4.35, 7.75                          # middle of the band, foot of the staircase, column of the sums


def sequence():
    """A bounded random sequence p b_j; drawn again until every difference can be seen as an arrow."""
    rng = np.random.default_rng(5)
    while True:
        b = BAND * rng.uniform(-0.9, 0.9, BLOCKS + 1)
        if np.abs(np.diff(b)).min() > 0.45 and 0.6 < abs(b[-1] - b[0]) < 1.1:
            return b


b = sequence()
assert np.isclose(np.diff(b).sum(), b[-1] - b[0])

fig = plt.figure(figsize=(8.85, 6.9))
ax = fig.add_axes([0.01, 0.01, 0.98, 0.98])
ax.set_xlim(-0.25, 11.75), ax.set_ylim(-1.75, 12.45), empty(ax)


def box(x, y, w, h, **kw):
    ax.add_patch(plt.Rectangle((x, y), w, h, lw=0, **kw))


def arrow(x, y0, y1, color, lw=3.2, size=15):
    ax.annotate("", (x, y1), (x, y0), arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=size))


for j in range(BLOCKS + 1):
    ax.plot([j, j], [-0.28, BASE + min(j, BLOCKS)], color=LINE, lw=0.9, ls=(0, (2, 3)), zorder=0)

# above: the gains add up, and so do the errors of second order
for j in range(BLOCKS):
    box(j + 0.05, BASE, 0.9, j, color=BLUE, alpha=0.13)
    box(j + 0.05, BASE + j, 0.9, 1, color=BLUE, alpha=0.88)
    box(j + 0.05, BASE + j + 1 - SECOND, 0.9, 2 * SECOND, color=INK, zorder=3)
box(SUM, BASE, 0.9, BLOCKS, color=BLUE, alpha=0.88)
box(SUM, BASE + BLOCKS * (1 - SECOND), 0.9, 2 * SECOND * BLOCKS, color=INK, zorder=3)

# below: the errors of first order are the differences of a bounded sequence
box(0, LOW - BAND, BLOCKS, 2 * BAND, color=ORANGE, alpha=0.13)
box(SUM - 0.1, LOW - BAND, 1.1, 2 * BAND, color=ORANGE, alpha=0.13)
for j in range(BLOCKS):
    arrow(j + 0.5, LOW + b[j], LOW + b[j + 1], ORANGE)
for j in range(BLOCKS + 1):
    ax.plot([max(j - 0.5, 0), min(j + 0.5, BLOCKS)], [LOW + b[j]] * 2, color=SOFT, lw=1.2, zorder=1)
    ax.plot([j], [LOW + b[j]], "o", color=INK, ms=5, zorder=4)
for k in (0, -1):
    ax.plot([SUM + 0.1, SUM + 0.8], [LOW + b[k]] * 2, color=SOFT, lw=1.2, zorder=1)
arrow(SUM + 0.45, LOW + b[0], LOW + b[-1], ORANGE)

# words
box(-0.05, 11.62, 0.36, 0.36, color=BLUE, alpha=0.88)
ax.text(0.5, 11.8, r"gain of $\log\mathscr{S}_p$ in one block:  $(\log 3)\,A_d(p)\,\gamma h$", fontsize=13, va="center")
box(-0.05, 10.56, 0.36, 2 * SECOND, color=INK)
ax.text(0.5, 10.9, "errors of second order:  $O(p^2\\gamma)$,\na fraction $1/h$ of the gain", fontsize=13, va="top", linespacing=1.4)
ax.text(0, 3.2, r"errors of first order,  $p\,(b_m-b_{m-h})$:  larger, but they telescope", fontsize=13, va="center", bbox=dict(fc="white", ec="none", pad=2), zorder=2)
ax.text(SUM + 0.45, 3.2, "sum", fontsize=13, va="center", ha="center", weight="bold")
ax.text(SUM + 1.15, BASE + 3.4, "$(\\log 3)\\,A_d(p)\\,\\gamma\\,(m-n)$,\nup to a relative\nerror $O(1/h)$", fontsize=13, va="center", linespacing=1.5)
ax.text(SUM + 1.2, LOW, "only the two\nends remain:\n$O(p\\sqrt{\\gamma})$", fontsize=13, va="center", linespacing=1.5)
ax.annotate("", (3.02, -0.5), (3.98, -0.5), arrowprops=dict(arrowstyle="<->", color=SOFT, lw=1.2, shrinkA=0, shrinkB=0))
ax.text(3.5, -0.95, "one block: $h$ scales", fontsize=12.5, ha="center", va="center")
ax.text(0, -0.95, "cells $3^n$", fontsize=12.5, ha="left", va="center")
ax.text(BLOCKS, -0.95, "cube $3^m$", fontsize=12.5, ha="right", va="center")
ax.text(11.7, -1.45, "schematic, not to scale", fontsize=12, ha="right", va="center", color=SOFT)

save(fig, OUT)
if "PREVIEW" in os.environ:
    save(fig, os.path.join(os.environ["PREVIEW"], "blocks.png"))
