"""Common style of the figures of this repository."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap

INK, SOFT, LINE, BLUE, ORANGE, AQUA = "#191919", "#666666", "#b9bec7", "#257de0", "#f47230", "#00b894"
FIELD = LinearSegmentedColormap.from_list("field", ["#123a7a", "#257de0", "#a9cdf3", "#f6f6f4", "#fbc7a6", "#f47230", "#9a3a0c"])
HEAT = LinearSegmentedColormap.from_list("heat", ["#0b1026", "#16307a", "#257de0", "#7cc4f5", "#ffe9c9", "#f47230"])
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 12, "svg.fonttype": "path", "svg.hashsalt": "intermittency", "mathtext.fontset": "cm",
                     "axes.edgecolor": LINE, "xtick.color": SOFT, "ytick.color": SOFT, "axes.labelcolor": INK, "text.color": INK,
                     "lines.linewidth": 2, "axes.titlesize": 12.5})


def bare(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)


def empty(ax):
    ax.set_xticks([]), ax.set_yticks([])
    for s in ax.spines.values():
        s.set_visible(False)


def save(fig, name):
    fig.savefig(name, dpi=120, facecolor="white", metadata={"Date": None} if name.endswith("svg") else None)


def frame(fig):
    from PIL import Image
    fig.canvas.draw()
    im = Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3].copy())
    plt.close(fig)
    return im


def gif(ims, name, ms, last=2400, colors=128, ref=-1, palette=None):
    pal = (palette or ims[ref]).quantize(colors)
    q = [i.quantize(colors, palette=pal, dither=0) for i in ims]
    d = ms if isinstance(ms, list) else [ms] * (len(ims) - 1) + [last]
    q[0].save(name, save_all=True, append_images=q[1:], duration=d, loop=0, optimize=True)
