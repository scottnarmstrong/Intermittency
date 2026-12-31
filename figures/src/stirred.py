"""Solver shared by observe.py, inviscid.py and path.py (no figure): the scalar u in a self-similar random flow in dimension two.

Equation: -div (nu I + k) grad u = 0 in the unit square, u = x_1 on the boundary, k = [[0, -psi], [psi, 0]].
Flow:     psi = sum of shells psi_k, k = 0, -1, ..., -K, where psi_k(x) = 3^(gamma k) psi_0^(k)(3^(-k) x) and the psi_0^(k) are independent
          Gaussian fields: white noise (on a lattice of step 1/9) convolved with (1 - 2|x|^2)_+^3. The range of dependence is sqrt(2), as in the paper.
          The normalization is c_* = 1, that is, var psi_0 = 2 log 3 (for an isotropic psi_0, E|grad w|^2 = var(psi_0)/2).
Method:   bilinear finite elements on N x N square cells, psi constant on each cell. The matrix is nu P + S with P the discrete Laplacian and S skew, so
          (nu P)^(-1) S is skew in the energy inner product, and conjugate gradients for the least-squares problem, with P inverted by sine transforms,
          converge without any factorization. Fields are stored as arrays with the first index along x_1.
Cache:    the results are kept in $FIG_CACHE (default ~/.cache/intermittency-figures); delete the folder to compute them again.
"""
import os
import time

import numpy as np
from scipy.fft import dstn, idstn, irfft2, next_fast_len, rfft2

STRIP = 32
THREADS = int(os.environ.get("OMP_NUM_THREADS", "3"))
CACHE = os.environ.get("FIG_CACHE", os.path.join(os.path.expanduser("~"), ".cache", "intermittency-figures"))


def cached(name, compute):
    """Load the dictionary of arrays `name` from the cache, or compute and store it."""
    os.makedirs(CACHE, exist_ok=True)
    f = os.path.join(CACHE, name + ".npz")
    if not os.path.exists(f):
        np.savez(f[:-4] + ".tmp.npz", **compute())
        os.replace(f[:-4] + ".tmp.npz", f)
    with np.load(f) as z:
        return {k: z[k] for k in z.files}


def shell(N, k, seed, per=9):
    """psi_0^(k)(3^(-k) x) at the centres of the N x N cells of the unit square, for k <= 0; variance 2 log 3."""
    ell = 3.0 ** k * N                       # the length 3^k in cells
    step = ell / per                         # the lattice of the noise
    if step < 1 or abs(step - round(step)) > 1e-9:
        raise ValueError("the noise lattice must be a union of cells")      # so N = 3^j, with 3^k N >= 9
    step, R = int(round(step)), ell / np.sqrt(2)
    n = N + 2 * int(np.ceil(R / step)) * step
    m = n // step
    noise = np.random.default_rng([seed, -k]).standard_normal((m, m))
    g = np.zeros((n, n))
    g[step // 2::step, step // 2::step] = noise
    c = np.arange(-int(R) - 1, int(R) + 2)
    phi = np.clip(1 - (c[:, None] ** 2 + c[None, :] ** 2) / R ** 2, 0, None) ** 3
    phi *= np.sqrt(2 * np.log(3) / (np.sum(phi ** 2) / step ** 2))
    L = next_fast_len(n + len(c), real=True)
    out = irfft2(rfft2(g, (L, L), workers=THREADS) * rfft2(phi, (L, L), workers=THREADS), (L, L), workers=THREADS)
    o = (n - N) // 2 + len(c) // 2
    return out[o:o + N, o:o + N]


def stream(N, K, gamma, seed):
    """The stream function with the shells 0, -1, ..., -K."""
    return sum(3.0 ** (-gamma * j) * shell(N, -j, seed) for j in range(K + 1))


def axpy(y, a, x):
    """y += a x, by strips."""
    for i in range(0, len(y), STRIP):
        y[i:i + STRIP] += a * x[i:i + STRIP]


class Solver:
    def __init__(self, psi):
        self.N = N = psi.shape[0]
        self.psi = psi - 0.5 * (psi.max() + psi.min())       # a constant stream function does not change the equation
        t = np.pi * np.arange(1, N) / N
        k, m = 2 - 2 * np.cos(t), (4 + 2 * np.cos(t)) / 6
        self.eig = k[:, None] * m[None, :] + m[:, None] * k[None, :]
        self.x = np.linspace(0, 1, N + 1)
        self.g = np.repeat(self.x[:, None], N + 1, axis=1)

    def skew(self, w):
        """Interior rows of S w, for nodal values w on the closed square. (Strips of rows, to stay in the cache of the processor.)"""
        N, out = self.N, np.empty((self.N - 1, self.N - 1))
        for i in range(0, N - 1, STRIP):
            j = min(i + STRIP, N - 1)
            v, psi = w[i:j + 2], self.psi[i:j + 1]
            D1 = 0.5 * psi * (v[:-1, 1:] - v[1:, :-1])
            D2 = 0.5 * psi * (v[:-1, :-1] - v[1:, 1:])
            out[i:j] = D1[1:, 1:] - D1[:-1, :-1] + D2[:-1, 1:] - D2[1:, :-1]
        return out

    def inv(self, f):
        """P^(-1) f, with zero boundary values."""
        out = np.zeros((self.N + 1, self.N + 1))
        out[1:-1, 1:-1] = idstn(dstn(f, type=1, workers=THREADS, overwrite_x=True) / self.eig, type=1, workers=THREADS, overwrite_x=True)
        return out

    def solve(self, nu, w=None, tol=1e-5, maxit=3000, verbose=False):
        """The solution u; w is a starting guess for u - x_1; tol is relative, in the energy norm of the preconditioned residual."""
        K = lambda v: self.inv(self.skew(v)) / nu
        e = lambda v: np.sqrt(sum(np.sum(energy(v[i:i + STRIP + 1])) for i in range(0, self.N, STRIP)))
        t0, b = time.time(), -K(self.g)
        w = np.zeros_like(b) if w is None else w.astype(float)
        r = b - w - K(w)
        if e(r) <= 1e-13:
            return self.g + w
        s = r - K(r)
        p, gs, nb = s.copy(), e(s) ** 2, e(b)
        for it in range(maxit):
            q = K(p)
            q += p
            a = gs / e(q) ** 2
            axpy(w, a, p)
            axpy(r, -a, q)
            if e(r) <= tol * nb:
                break
            s = r - K(r)
            gn = e(s) ** 2
            p *= gn / gs
            p += s
            gs = gn
        if verbose:
            print(f"   nu={nu:.4f}: {it + 1} iterations, residual {e(r) / nb:.1e}, {time.time() - t0:.0f} s", flush=True)
        return self.g + w


def grad(u):
    """The mean of grad u over each cell of the grid."""
    N = u.shape[0] - 1
    a, b, c, d = u[:-1, :-1], u[1:, :-1], u[1:, 1:], u[:-1, 1:]
    return np.stack([(b - a + c - d), (d - a + c - b)]) * (N / 2)


def energy(u):
    """The integral of |grad u|^2 over each cell of the grid, exact for bilinear functions."""
    p, q = u[1:, :-1] - u[:-1, :-1], u[1:, 1:] - u[:-1, 1:]
    r, s = u[:-1, 1:] - u[:-1, :-1], u[1:, 1:] - u[1:, :-1]
    return (p * p + p * q + q * q + r * r + r * s + s * s) / 3


def blocks(f, n):
    """The means of f (last two axes) over n x n equal square cells."""
    s = f.shape[-1] // n
    return f.reshape(*f.shape[:-2], n, s, n, s).mean(axis=(-1, -3))


def flatness(e):
    """<e^2>/<e>^2, for the squares e of a field."""
    return float(np.mean(e ** 2) / np.mean(e) ** 2)


def top(e, share=0.1):
    """The part of the sum of e which is carried by the largest `share` of the cells (linear interpolation)."""
    s = np.sort(e.ravel())[::-1]
    return float(np.interp(share * len(s), np.arange(len(s) + 1), np.concatenate([[0], np.cumsum(s)])) / s.sum())
