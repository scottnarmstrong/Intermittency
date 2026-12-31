# Quenched intermittency

[Paper (PDF, 139 pages)](quenched-intermittency.pdf) · [LaTeX source](source) · [Statements in Lean](../../lean/docs/quenched-intermittency.md) · [Front page](../../README.md)

*This paper was developed by AI agents. See the [front page](../../README.md#use-of-ai).*

The [main paper](../anomalous-scaling/README.md) is about averages over all realizations of the flow, and its estimates are uniform in the molecular diffusivity $\nu$. This leads to two questions. What is left of the scalar in the limit $\nu\to 0$? And if we are given one realization of the flow, do we see the same exponents in it?

## Zero viscosity

![As the molecular diffusivity decreases in a fixed flow, the scalar becomes rough, and its dissipation concentrates on an uneven pattern and does not vanish.](../../figures/inviscid.gif)

*One simulated flow, and the solutions as the molecular diffusivity decreases. When the eddies of all sizes are present, the dissipation in the dashed box levels off. With only the largest eddies, it keeps decreasing. The Hurst exponent is 1/2 in this simulation, and the theorems are for small exponents.*

> **Theorem 3.1 (The inviscid field), in words.** Fix a small $\gamma$. Almost surely, as $\nu\to 0$, the solution in the cube converges uniformly to a Hölder continuous function $u$. The limit is self-similar: the field in a cube which is $3^k$ times larger is the rescaled field of another realization of the flow with the same law. The dissipation $\nu|\nabla u|^2$, divided by the effective diffusivity, converges to a random measure which is not zero.

The limiting measure is called the *energy measure*. The gradient itself does not converge to a function, but only as a distribution. This is anomalous dissipation: the scalar is dissipated at a rate which does not depend on the molecular diffusivity, when the latter is small. The convergence of the solutions follows the argument of [Armstrong, Bou-Rabee and Kuusi](https://github.com/scottnarmstrong/SpontaneousStochasticity), who prove it for the diffusion in the whole space.

At zero viscosity there is no smallest scale, and the exponents can be defined as limits. This is not known for positive viscosity.

> **Theorem 3.4 (Exponents of the inviscid field), in words.** For small $\gamma$ and $2\leq p\leq c(\gamma|\log\gamma|)^{-1/2}$, the moment of order $p$ of the averaged gradient in cells of side $3^{-N}$ is $3^{(\xi_p+o(1))N}$ as $N\to\infty$. The exponent $\xi_p$ is a convex function of $p$. It is equal to $\gamma A_d(p)$ up to a relative error of order $|\log\gamma|^{-1}$, and $\xi_2=\gamma$ exactly.

The exact value at $p=2$ comes from the balance of energy. The increments of $u$ have the exponents $p-\xi_p$ (Theorem 3.5).

## One realization of the flow

The averages over space in one realization cannot grow faster than the averages over all realizations. This is a short argument, and it is in the main paper. The converse is the difficult part. Could it be that the moments grow because of a few exceptional flows?

> **Theorem 4.3 (Exponents of one realization), in words.** Let $\nu=0$ and let $\gamma$ be small. Almost surely, for all $p$ from $2$ to $c(\gamma|\log\gamma|)^{-1/2}$ and for all slopes at once, provided that the energy in the central part of the cube is positive, the averages over the cells of one realization grow with the same exponent $\xi_p$.

Can the energy in the central part be zero? This would mean that the scalar is constant there for some slope, although it is not constant on the boundary. For Gaussian shells this does not happen, almost surely, and so the theorem holds for every slope (Corollary 4.8). For general shells it is very unlikely (Proposition 4.4). At positive viscosity, there is a lower bound with probability close to one (Theorem 4.1 and Corollary 4.2).

## Beyond a certain order the two averages separate

![Two exponents agree up to a critical order. Beyond it, the exponent for one flow follows the tangent line and lies below the parabola.](../../figures/one-flow.svg)

*The growth exponents for the average over all flows and for one flow. They agree up to a critical order and then separate. The picture is computed for the cascade model and not for the equation. For the equation with Gaussian shells, the critical order is the same to leading order as the Hurst exponent tends to zero.*

One realization contains about $3^{dN}$ cells of side $3^{-N}$. The moment of order $p$ comes from cells in which the gradient is unusually large, and these are rarer when $p$ is larger. If the fraction of such cells is much smaller than $3^{-dN}$, then a typical realization contains none of them. They still contribute to the average over all realizations, because they are present in some rare flows. With the exponent $\gamma A_d(p)$, this fraction is about

$$
3^{-\frac{\gamma p^2}{2(d+2)}N} ,
$$

and it is equal to $3^{-dN}$ when $p=(2d(d+2)/\gamma)^{1/2}$.

> **Theorem 4.19 and Corollary 4.20 (The order of separation), in words.** Let the shells be Gaussian, let $\nu=0$, let $\varepsilon\gt 0$, and let $\gamma$ be small, depending on $\varepsilon$. Almost surely, for every slope, the exponents in one realization agree with $\xi_p$ for
>
> $$
> 2\leq p\leq(1-\varepsilon)\left(\frac{2d(d+2)}{\gamma}\right)^{1/2} ,
> $$
>
> and they are strictly smaller for every $p$ larger than $(1+\varepsilon)$ times the same number.

This is the order at which the lognormal law predicts sets of dimension zero. Beyond it one would speak of sets of negative dimension, in the language of [Mandelbrot](https://doi.org/10.1016/0378-4371(90)90339-T): the moments are dominated by events which are not seen in a typical realization.

A similar statement holds for shells which are not Gaussian, with another constant. At orders of size $\gamma^{-1/2}$ the exponents depend on the entire law of the shell. For instance, if the shells are bounded, then the quadratic growth of the exponent does not persist (Theorem 4.11).

## Why one flow is enough

Compare the square of the average over cells with its expectation. Most pairs of cells share only a few large shells, so the second moment is at most $C^p$ times the square of the mean. This gives the lower bound, but only with a small probability, of order $c^p$. The hard step is to raise this probability to nearly one, and to do so for all slopes at once.

The idea is to use many windows. A window is a smaller cube inside the large one, and windows which are far apart see nearly independent flows at the small scales. So it is very unlikely that the average is too small in all of them. The argument is repeated along a chain of scales. Finally, the energy is additive, and the windows in which the averages are good carry a fixed part of it, for every slope.

To exclude flat zones for Gaussian shells, one follows a determinant which vanishes on a flat zone. It is an analytic function of the large shells, and it is not identically zero, so it vanishes with probability zero.

## What is not proved here

It is not known whether $\xi_p=\gamma A_d(p)$ for any $p\gt 2$ at a fixed $\gamma$, or which of the two is larger. The transition from agreement to separation is located up to factors $1\pm\varepsilon$, and only at zero viscosity. Whether there is one sharp order at which it occurs is open. Section 17 of the paper lists four open problems.

## What was known

The lognormal model is that of [Kolmogorov](https://doi.org/10.1017/S0022112062000518) and [Obukhov](https://doi.org/10.1017/S0022112062000506). The formula for the dissipation of a rough field in the energy balance, which is used here to identify the energy measure, is due to Duchon and Robert. The model and the regularity estimates come from [Armstrong, Bou-Rabee and Kuusi](https://arxiv.org/abs/2601.22142).
