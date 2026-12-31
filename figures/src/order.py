"""Figure order.svg: a disk under exp(bX1)exp(bX0), exp(bX0)exp(bX1) and exp(b(X0+X1)), b = 0.7, for two symmetric trace-free matrices (exact)."""
import os
import sys
import numpy as np
from scipy.linalg import expm, polar
from style import plt, INK, SOFT, LINE, BLUE, ORANGE, save

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "order.svg")
BETA = 0.7
X0, X1 = np.array([[1.0, 0.0], [0.0, -1.0]]), np.array([[0.0, 1.0], [1.0, 0.0]])
E0, E1, E01 = expm(BETA * X0), expm(BETA * X1), expm(BETA * (X0 + X1))
R = 0.33                                             # radius of the disks, in inches
W, H = 8.5, 6.4


def rotation(M):
    """Angle (degrees) of the rotation U in the polar decomposition M = U P, with P symmetric and positive."""
    U = polar(M)[0]
    return np.degrees(np.arctan2(U[1, 0], U[0, 0]))


def longest(M):
    """The unit vector which M sends to the long half-axis of the ellipse, pointing to the right."""
    v = np.linalg.eigh(M.T @ M)[1][:, 1]
    return v if v[0] > 0 else -v


def ellipse(ax, x, y, M, v, color, alpha):
    th = np.linspace(0, 2 * np.pi, 200)
    p = R * M @ np.array([np.cos(th), np.sin(th)])
    ax.fill(x + p[0], y + p[1], fc=color, alpha=alpha, lw=0)
    ax.plot(x + p[0], y + p[1], color=color, lw=1.8)
    q = R * M @ v
    ax.plot([x, x + q[0]], [y, y + q[1]], color=ORANGE, lw=3, solid_capstyle="round")
    ax.plot([x], [y], "o", color=ORANGE, ms=4)


def arrow(ax, x, y0, y1, text):
    ax.annotate("", (x, y1), (x, y0), arrowprops=dict(arrowstyle="-|>", color=SOFT, lw=1.5, shrinkA=0, shrinkB=0))
    ax.text(x + 0.13, (y0 + y1) / 2 + 0.02, text, va="center", fontsize=14, color=INK)


def column(ax, x, steps, M, title, verdict):
    v, a = longest(M), rotation(M)
    ellipse(ax, x, 5.05, np.eye(2), v, BLUE, 0.13)
    if len(steps) == 2:
        arrow(ax, x, 4.62, 4.14, steps[0][1])
        ellipse(ax, x, 3.72, steps[0][0], v, BLUE, 0.13)
        arrow(ax, x, 3.40, 2.84, steps[1][1])
    else:
        arrow(ax, x, 4.62, 2.84, steps[0][1])
    y = 1.92
    ellipse(ax, x, y, M, v, BLUE, 0.22)
    L = 1.16
    ax.plot([x, x + L * v[0]], [y, y + L * v[1]], color=INK, lw=1.3, ls=(0, (3, 2.2)))
    if abs(a) > 1e-6:
        t0 = np.arctan2(v[1], v[0])
        t = np.linspace(t0, t0 + np.radians(a), 30)
        ax.plot(x + L * np.cos(t), y + L * np.sin(t), color=INK, lw=1.3)
        ax.annotate("", (x + L * np.cos(t[-1]), y + L * np.sin(t[-1])), (x + L * np.cos(t[-6]), y + L * np.sin(t[-6])),
                    arrowprops=dict(arrowstyle="-|>", color=INK, lw=1.3, shrinkA=0, shrinkB=0))
    ax.text(x, 6.0, title, ha="center", va="center", fontsize=17)
    ax.text(x, 0.98, verdict, ha="center", va="center", fontsize=13.5, weight="bold")


if __name__ == "__main__":
    A, B = E1 @ E0, E0 @ E1
    if "--check" in sys.argv:
        print("rotation angles", rotation(A), rotation(B), rotation(E01), " exact atan(tanh(b)^2) =", np.degrees(np.arctan(np.tanh(BETA) ** 2)))
        print("determinants", np.linalg.det(A), np.linalg.det(B), np.linalg.det(E01))
        print("half-axes", np.linalg.svd(A)[1], np.linalg.svd(B)[1], np.linalg.svd(E01)[1], " exact", np.exp(np.arccosh(np.cosh(2 * BETA) ** 2) / 2), np.exp(BETA * 2 ** 0.5))
        for b in (0.1, 0.05):                        # Proposition 5.2: the difference is (b^2/2)[X1, X0] + O(b^3)
            D = expm(b * X1) @ expm(b * X0) - expm(b * (X0 + X1)) - b ** 2 / 2 * (X1 @ X0 - X0 @ X1)
            print("beta", b, " remainder / beta^3 =", np.linalg.norm(D) / b ** 3)
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W), ax.set_ylim(0, H), ax.axis("off")
    d = round(rotation(A))
    column(ax, 1.42, [(E0, r"stretch $e^{\beta X_0}$"), (E1, r"stretch $e^{\beta X_1}$")], A, r"$e^{\beta X_1}\,e^{\beta X_0}$", f"rotation by +{d}°")
    column(ax, 4.25, [(E1, r"stretch $e^{\beta X_1}$"), (E0, r"stretch $e^{\beta X_0}$")], B, r"$e^{\beta X_0}\,e^{\beta X_1}$", f"rotation by −{d}°")
    column(ax, 7.08, [(E01, "both\nat once")], E01, r"$e^{\beta(X_0+X_1)}$", "no rotation")
    for x in (2.835, 5.665):
        ax.plot([x, x], [0.9, 6.25], color=LINE, lw=0.8)
    ax.plot([0.3, 0.62], [0.52, 0.52], color=ORANGE, lw=3, solid_capstyle="round")
    ax.text(0.75, 0.52, "the radius which becomes the longest one;  dashed: its original direction", va="center", fontsize=12)
    ax.text(0.3, 0.2, r"$X_0$ stretches horizontally, $X_1$ diagonally; both are symmetric with trace zero.  $\beta=0.7$", va="center", fontsize=12)
    save(fig, OUT)
    print(os.path.getsize(OUT) // 1024, "KB")
