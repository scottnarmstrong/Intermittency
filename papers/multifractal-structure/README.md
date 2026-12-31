# The multifractal structure of a scalar in a self-similar random incompressible flow

[Paper (PDF, 129 pages)](multifractal-structure.pdf) · [LaTeX source](source) · [Statements in Lean](../../lean/docs/multifractal-structure.md) · [Front page](../../README.md)

*This paper was developed by AI agents. See the [front page](../../README.md#use-of-ai).*

When the molecular diffusivity tends to zero, the dissipation of the scalar does not disappear. It converges to a random measure, the *energy measure*, which is constructed in [*Quenched intermittency*](../quenched-intermittency/README.md). This measure is spread very unevenly. This paper asks how large the set is on which it has a given strength.

![Two bundles of paths settle at two different levels, while the share of the volume which carries half of the dissipation decreases exponentially.](../../figures/walkers.gif)

*The local dimension at randomly chosen points, computed from more and more scales. Blue: points chosen uniformly in the volume. Orange: points chosen with a probability proportional to the dissipation. The two groups separate, and the share of the volume which carries half of the dissipation tends to zero. The picture is computed for the lognormal limit model.*

## Local dimensions

Let $\mu$ be the energy measure, and $B_r(x)$ the ball of radius $r$ around the point $x$. If

$$
\mu(B_r(x))\approx r^t\qquad\text{as }r\to 0 ,
$$

then $t$ is the *local dimension* of $\mu$ at $x$. If the dissipation were spread evenly, then we would have $t=d$ everywhere. A smaller $t$ means that the dissipation is more intense near $x$, and a larger $t$ means that it is weaker.

The *multifractal formalism* predicts the size of the set of points with a given local dimension from the exponents of the moments. Divide the cube into cells of side $3^{-N}$, and write

$$
\sum_Q\mu(Q)^q\approx 3^{-T(q)N} .
$$

If there are $3^{F(t)N}$ cells of mass $3^{-tN}$, then the sum is about the largest of the numbers $3^{(F(t)-qt)N}$. So $T(q)$ is the minimum of $qt-F(t)$ over $t$. If we can invert this relation, then $F(t)$ is the minimum of $qt-T(q)$ over $q$. This is a Legendre transform. The argument is only a count of cells at one scale. A point has a local dimension $t$ if the cells around it have the right mass at *all* scales, and this is much more than the count says.

> **Theorem 3.7 (The level sets), in words.** Let $\gamma$ be small. Almost surely, the points at which the energy measure has local dimension exactly $t$ form a set of Hausdorff dimension
>
> $$
> \inf_q\left(qt-T(q)\right) .
> $$
>
> This holds for all slopes at once, for levels $t$ which correspond to orders $q$ in a compact part of $(1/2,\infty)$. How small $\gamma$ must be depends on this part.

This is an exact statement at a fixed $\gamma$. The function $T$ is known to leading order:

$$
T(q)=d(q-1)-aq(q-1)+O(\gamma|\log\gamma|^{-1}) ,\qquad a=\frac{2\gamma}{d+2} .
$$

So to leading order the dimension of the level set is a parabola, as in the lognormal model of Kolmogorov and Obukhov.

![A parabola which is touched by lines of slope zero, one and two.](../../figures/spectrum.svg)

*The size of the set of points with a given local dimension, to leading order. The tangent of slope one touches the parabola at the set which carries the dissipation.*

| order | local dimension | dimension of the set | |
|---|---|---|---|
| $q=0$ | $d+a$ | $d$ | the quiet regions, which fill most of space |
| $q=1$ | $d-a$ | $d-a$ | the set which carries the dissipation |
| $q=2$ | $d-3a$ | $d-4a$ | the set which dominates the second moment |

The values in the table are the leading-order ones, and for $q=0$ only the dimension of the level set is proved.

## Where the dissipation is

> **Theorems 3.15, 3.22 and 3.23, in words.** There is a number $D_0$, which is not random, such that almost surely the local dimension is $D_0$ at almost every point with respect to the energy measure. All of the dissipation is carried by a set of dimension $D_0$, and no set of smaller dimension carries any of it. Moreover,
>
> $$
> D_0=d-\frac{2\gamma}{d+2}+O(\gamma|\log\gamma|^{-1/2}) .
> $$

The difference $d-D_0$ plays the role of the small fraction of rich players in the [game](../../README.md#a-game) on the front page. The number is the same for all slopes and in all parts of the cube.

## From the dissipation to the scalar

The formula of Parisi and Frisch, which is explained in the book of [Frisch](https://doi.org/10.1017/CBO9781139170666), is about the Hölder exponents of the field, and not about its dissipation. In this model, one determines the other at every point.

> **Theorem 3.9, in words.** Almost surely, at every point $x$ of the cube, the Hölder exponent of the scalar is
>
> $$
> 1-\frac\gamma2+\frac{t-d}{2} ,
> $$
>
> where $t$ is the local dimension of the energy measure at $x$.

The reason is the balance of energy in a small ball. The effective diffusivity at scale $r$ is of order $r^\gamma$, so the square of the oscillation of the scalar in a ball of radius $r$, multiplied by $r^\gamma r^{d-2}$, is comparable to the dissipation in the ball, which is $r^t$. This is refined similarity, at the level of exponents. Together with Theorem 3.7, it yields the formula of Parisi and Frisch: the set of points at which the Hölder exponent is $z$ has dimension

$$
\inf_p\left(d+pz-\zeta_p\right) ,
$$

where $\zeta_p$ are the exponents of the increments, and conversely the exponents are determined by these dimensions (Theorem 3.10). The theorem covers orders $p$ in a compact part of $(1,\infty)$, for $\gamma$ small depending on this part.

## Why it is true

The upper bound for the dimensions is the easy half. The moments bound the number of cells with a given mass, and so they bound the size of the level sets.

For the lower bound, one must construct points which see the right exponent at all scales. In a cascade of independent factors this is standard. Here every cell depends on all of the shells. The key step says that near every cell which carries some energy, there are many smaller cells with the right share of its mass, except on an event whose probability is so small that it can be summed over all cells at all scales. To prove it, surround the cell by many disjoint surfaces. The small shells near different surfaces are independent, so it is very unlikely that all of the surfaces fail at once. And by the maximum principle, a scalar which varies inside a surface also varies on it. So at least one good surface meets a small cube with enough energy. Repeating this step at smaller and smaller scales produces a Cantor set of points with the desired local dimension.

## Further results

The paper also has results about weak dissipation, that is, small and negative orders $q$, to leading order in $\gamma$ (Theorems 3.11 to 3.14); about the increments of the scalar in every direction in one realization (Theorem 3.18); about its exponents along the paths of particles at extremely small viscosity (Theorem 3.20); and about a stationary scalar with a source, in all of space (Theorem 3.21).

## What is not proved here

The exponents $T(q)$ and the dimension $D_0$ are known to leading order in $\gamma$, and not exactly. It is open whether $T$ is differentiable away from $q=1$, or strictly concave. For orders $q\leq 1/2$ the existence of $T(q)$ is not proved, and the levels $t\gt d+a$ are not covered. At a fixed $\gamma$, no limit law is identified: the parabola is that of the lognormal model, but the dissipation is not claimed to be lognormal.

## What was known

The multifractal description of the velocity of a turbulent fluid is due to Parisi and Frisch and is explained in Chapter 8 of the book of [Frisch](https://doi.org/10.1017/CBO9781139170666). For measures, it was developed by [Halsey, Jensen, Kadanoff, Procaccia and Shraiman](https://doi.org/10.1103/PhysRevA.33.1141). It was measured for the dissipation of passive scalars by [Prasad, Meneveau and Sreenivasan](https://doi.org/10.1103/PhysRevLett.61.74). It is a theorem for the cascades of [Mandelbrot](https://doi.org/10.1017/S0022112074000711), beginning with [Kahane and Peyrière](https://doi.org/10.1016/0001-8708(76)90151-1), and for Gaussian multiplicative chaos; see [Molchan](https://doi.org/10.1007/BF02100103) and [Rhodes and Vargas](https://doi.org/10.1214/13-PS218). In those models the masses are built from independent or Gaussian factors. Here they come from the solution of an equation.
