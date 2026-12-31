# Non-symmetric matrix multiplicative chaos and isotropic stochastic flows

[Paper (PDF, 53 pages)](matrix-chaos.pdf) · [LaTeX source](source) · [Statements in Lean](../../lean/docs/matrix-chaos.md) · [Front page](../../README.md)

*This paper was developed by AI agents. See the [front page](../../README.md#use-of-ai).*

In the [main paper](../anomalous-scaling/README.md), the gradient of the scalar behaves like a product of random matrices, one for each scale. This paper leaves the equation aside and studies such products for their own sake. It does not use the other papers, and it can be read independently of them.

![A square breaks into finer and finer cells of unequal energy, and the histogram of the logarithm of the energy follows a bell curve.](../../figures/cascade.gif)

*A cascade of random matrices in the plane, with one independent matrix for each new cell. The logarithm of the energy density is Gaussian. After six generations, half of the energy lies in seven percent of the area. This is the limiting model and not a solution of the equation.*

## From numbers to matrices

Multiply independent random numbers, one for each scale, at every point of space, in such a way that two points share the factors of the scales which are larger than their distance. In the limit of infinitely many scales one obtains a random measure which is concentrated on a small set. For Gaussian factors this is the theory of Gaussian multiplicative chaos, which goes back to Mandelbrot and Kahane; see the survey of [Rhodes and Vargas](https://doi.org/10.1214/13-PS218).

What happens if the numbers are replaced by matrices? The first new feature is that the order matters.

![Three columns. Two stretchings of a disk, in either order, rotate it by plus or minus 20 degrees. The exponential of their sum does not rotate it.](../../figures/order.svg)

*The same two stretchings of a disk, applied in one order, in the other order, and at once. If they are applied one after the other, then the disk is also rotated, and the direction of the rotation depends on the order.*

There are therefore several candidates for a multiplicative chaos of matrices. The paper studies two of them. In both, the finer scales stand on the left, and the intensity of the noise is a number $\gamma\gt 0$.

- The **composition chaos** comes from a random map of space. Compose random volume-preserving displacements of smaller and smaller size. The field is the derivative of the inverse of this map, transposed. It is a gradient field, like the gradient of the scalar, and the factors at a point are read along a moving position.
- The **separable chaos** has no displacement. At every point of space, the matrices of the successive scales are multiplied, and the noise at two points is correlated as long as the scale is larger than their distance.

At a single point, and for a given number of scales, both fields have the law of a Brownian motion on $\mathbf{SL}(d)$, if the noise has the covariance of the gradient of an isotropic incompressible field. The logarithm of the length of the image of a vector is then exactly Gaussian, and the moments of order $p$ grow with the exponent $\gamma A_d(p)$ for every real $p$. This fact is much older than the papers in this repository. It is due to [Le Jan](https://doi.org/10.1007/BF00531870) and [Baxendale and Harris](https://doi.org/10.1214/aop/1176992360), who studied isotropic stochastic flows.

In the rest of this page, the noise has this covariance, and in the separable chaos its spatial correlation is radial and has compact support. The paper is more general.

## The same limit for small intensity

> **Theorems 3.6 and 4.7, in words.** Let $\gamma\to 0$ and look at finitely many points, with a number of scales of order $\gamma^{-1}$. Then the matrices at these points converge jointly, with all of their moments, to a Brownian motion on $\mathbf{SL}(d)$ indexed by a tree, both for the composition chaos and for the separable chaos.

This is the same limit as for the solutions of the equation, in [*The intermittent field*](../intermittent-field/README.md).

## Where the energy is

For the separable chaos $E_t$, with all scales down to $e^{-t}$, the energy density in the direction of a unit vector $e$ is $e^{-\gamma t}|E_te|^2$, which has mean one.

> **Theorem 4.5, in words.** The energy converges almost surely to a random measure, whose values are nonnegative symmetric matrices. If $\gamma\lt d(d+2)/2$, the limit has mean one, and it is carried by a set of volume zero. If $\gamma\geq d(d+2)/2$, it is zero. At almost every point with respect to the energy, the limiting matrix has rank one.

The last statement says that only one direction of the slope matters at the points where the energy is. A small disk is stretched into a needle there.

How small is the set which carries the energy?

> **Theorems 4.11 to 4.13, in words.** For every $\gamma\lt d(d+2)/2$, the energy has dimension exactly
>
> $$
> d-\frac{2\gamma}{d+2} .
> $$
>
> For a fixed direction, the set of points at which the energy has the local dimension $d+\frac v2-vt$ has dimension $d-\frac v2t^2$, where $v=\frac{4\gamma}{d+2}$, for $t$ in an explicit interval. The spectrum of the total energy is also explicit.

The number $v$ is the intermittency coefficient $\mu$ of the main paper. For the solutions of the equation, the same dimension and the same parabola hold to leading order as $\gamma\to 0$; see [*The multifractal structure*](../multifractal-structure/README.md). Here they are exact, and $\gamma$ need not be small.

## The field itself

The energy is a square, and is never negative. The field $E_t$ itself has a sign, and its averages can cancel.

For the separable chaos with $\gamma\lt d$, the average of $E_t$ against a test function converges in mean square, and the limit is a random distribution. It is not a measure: its total variation is infinite on every open set (Theorem 4.4). For $d\leq\gamma\lt d(d+2)/2$ the averages do not converge. After division by a suitable growing factor, they converge in law to a white noise. The local intensity of this noise is random, and it is the energy measure of the previous section (Theorem 4.6). The field of the composition chaos, on the other hand, converges for every $\gamma$ when it is tested against smooth functions with compact support, because it is a gradient (Proposition 3.4).

## The versions are different

The two fields have the same law at each point and the same limit as $\gamma\to 0$. They are nevertheless different, at every positive number of scales (Theorem 5.1). The composition chaos is a gradient, and so its average against a divergence-free field is zero. For the separable chaos, it is not.

[Chevillard, Rhodes and Vargas](https://doi.org/10.1007/s10955-013-0697-9) constructed a chaos of symmetric matrices, by taking one exponential of the sum of the noise over all scales. Neither of the two ordered fields has the law of theirs (Theorem 5.4). The product of two symmetric matrices which do not commute is not symmetric, and in the limit both ordered fields have a non-zero skew-symmetric part with positive probability. These are different objects, and each of them is natural for a different question.

## What is not proved here

Nothing in this paper is about the solutions of the equation. The energy of the composition chaos is not studied. For $\gamma\geq d(d+2)/2$, no normalization is known for which the separable field has a non-zero limit. For a fixed direction and larger $\gamma$, a part of the multifractal spectrum is open.

## What was known

Besides the work on isotropic flows and on the chaos of symmetric matrices, the paper builds on the theory of cascades of [Kahane and Peyrière](https://doi.org/10.1016/0001-8708(76)90151-1), whose thresholds it adapts to matrices, and on the study of the complex and signed chaos by [Lacoin, Rhodes and Vargas](https://doi.org/10.1007/s00220-015-2362-4) and others, in which white-noise limits beyond the mean-square phase were found for numbers. For a non-commutative chaos on the circle see [Baverez](https://arxiv.org/abs/2607.18824).
