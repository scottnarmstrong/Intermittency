# Intermittency of a scalar in a self-similar random flow

[![Build](https://github.com/scottnarmstrong/Intermittency/actions/workflows/build.yml/badge.svg)](https://github.com/scottnarmstrong/Intermittency/actions/workflows/build.yml)
[![Comparator](https://github.com/scottnarmstrong/Intermittency/actions/workflows/comparator.yml/badge.svg)](https://github.com/scottnarmstrong/Intermittency/actions/workflows/comparator.yml)

**Scott Armstrong and Shayan Zahedi**

A passive scalar, such as the temperature of a fluid or the concentration of a dye, is stirred by a random incompressible flow. We measure its gradient, averaged over cells which we take smaller and smaller. The flow has the same statistics at every scale, but the gradient of the scalar does not: the smaller the cells, the more of it is concentrated in a few of them. This phenomenon is called *intermittency*.

In 1962, Kolmogorov and Obukhov proposed a law for the intermittency of a turbulent fluid. It rests on hypotheses about the solutions of the equations of motion, and it contains a coefficient which must be measured. The papers in this repository show that, in the simpler problem of a scalar in a random flow, the scaling law of Kolmogorov and Obukhov can be derived from the equation, and they compute the coefficient.

![A scalar stirred by a flow, and a map of its averaged gradient which becomes more and more uneven on smaller cells, while the flatness of the velocity stays the same.](figures/observe.gif)

*A solution of the equation in one simulated flow in the plane. Left: the scalar. Middle: the square of its gradient, averaged over smaller and smaller cells. Right: the flatness of the averaged gradient grows as the cells become smaller, and the flatness of the velocity does not. The Hurst exponent is 1/3 in this simulation, and the theorems below are for small exponents.*

The main paper is [*Anomalous scaling of structure functions in self-similar random incompressible flows*](https://arxiv.org/abs/2612.50939) (arXiv:2612.50939, 77 pages; a [PDF](papers/anomalous-scaling/anomalous-scaling.pdf) is also in this repository). It computes the exponents. Five companion papers follow the scalar further: along the path of a particle, into the limit of zero viscosity, in a single realization of the flow, and onto the set where the dissipation concentrates. The main paper is fully formalized in Lean 4, with its entire proof, and the theorems of the five companion papers are proved in Lean as well.

| | Paper | The question |
|---|---|---|
| 1 | [Anomalous scaling](papers/anomalous-scaling/README.md) | How do the moments of the gradient grow as the cells become smaller? |
| 2 | [The intermittent field](papers/intermittent-field/README.md) | What is the joint law of the gradient in several cells? |
| 3 | [Lagrangian intermittency](papers/lagrangian-intermittency/README.md) | What does a diffusing particle see along its path, and how is the dissipation distributed? |
| 4 | [Matrix chaos](papers/matrix-chaos/README.md) | What are the random fields obtained by multiplying matrices scale by scale? |
| 5 | [Quenched intermittency](papers/quenched-intermittency/README.md) | What remains at zero viscosity, and what can be seen in one realization of the flow? |
| 6 | [Multifractal structure](papers/multifractal-structure/README.md) | How large is the set on which the dissipation has a given strength? |

This page explains the main paper and gives a short summary of the others. Each paper has its own page, and a [later section](#the-proofs-in-lean) is about the formal proofs.

## The lognormal hypothesis

In 1941, [Kolmogorov](https://doi.org/10.1098/rspa.1991.0075) predicted that the increments of the velocity of a turbulent fluid across a distance $r$ have moments of order $p$ which scale like $r^{p/3}$. The exponent is linear in $p$ because the theory describes the statistics at each scale by a single number, the mean rate of energy dissipation. Landau objected that the dissipation fluctuates, in a way that depends on the large scales of the flow. Twenty years later, [Kolmogorov](https://doi.org/10.1017/S0022112062000518) and [Obukhov](https://doi.org/10.1017/S0022112062000506) revised the theory. They assumed that the dissipation $\varepsilon_r$, averaged over a ball of radius $r$, is lognormal, and that the variance of its logarithm grows with the number of scales between $r$ and the outer scale $L$ of the flow:

$$
\mathrm{var}[\log\varepsilon_r]\approx\mu\log\frac{L}{r} .
$$

The number $\mu\gt 0$ is called the *intermittency coefficient*. The idea behind the formula is a cascade. The fluctuations at successive scales multiply, and if they are nearly independent, then their logarithms add up like a random walk. The exponents are then no longer linear in $p$. They are quadratic, and this departure from a linear function is called *anomalous scaling*.

The theory has been very influential, but the independence of the scales is assumed and not derived from the equations of motion, and $\mu$ is a free parameter.

## A scalar in a random flow

We study the equation

$$
-\nabla\cdot(\nu I+\mathbf{k})\nabla u=0
$$

in dimension $d\geq 2$. The number $\nu\gt 0$ is the molecular diffusivity, and $\mathbf{k}$ is a random field whose values are skew-symmetric matrices. Because of the skew-symmetry, the equation is the same as $\nu\Delta u+(\nabla\cdot\mathbf{k})\cdot\nabla u=0$. So $\mathbf{k}$ is the stream matrix of an incompressible flow, and $u$ is a steady state of a scalar which is carried by this flow and diffuses in it.

The flow has structure on all scales. The field $\mathbf{k}$ is a sum of independent shells $\mathbf{j}_k$, one for each integer $k$. The shell $\mathbf{j}_k$ varies on the length scale $3^k$ and has size $3^{\gamma k}$, and all of them have the same law up to this change of scale. The Hurst exponent $\gamma\gt 0$ is a small parameter. The shells need not be Gaussian: besides independence and self-similarity, we assume a finite range of dependence, Gaussian tails, a law which does not change under a change of sign, a rotation or a reflection, and a normalization.

Flows of this kind were studied by physicists in the 1980s as a model of turbulent diffusion; see the survey of [Bouchaud and Georges](https://doi.org/10.1016/0370-1573(90)90099-N). A particle in such a flow is superdiffusive: at time $t$ it has moved a distance of order $t^{1/(2-\gamma)}$. This was predicted by [Honkonen and Karjalainen](https://doi.org/10.1088/0305-4470/21/22/023) and by Bouchaud and Georges, and proved for small $\gamma$ by [Armstrong, Bou-Rabee and Kuusi](https://arxiv.org/abs/2601.22142). Their proof shows that, at each scale $r$, the flow acts on the scalar like a diffusion, with an effective diffusivity which grows like $r^\gamma$. The approximation has a relative error of order $\sqrt\gamma$, up to logarithms, and this error does not decay with the scale. As we zoom out, we see the same picture with new randomness. These errors, one for each scale, are the source of the intermittency.

## The exponents

We impose a unit slope on the boundary of a large cube of side $3^m$, and let $(\nabla u)_r$ be the average of the gradient over a small cube of side $r$. The main result is that

$$
\mathbb{E}[|(\nabla u)_r|^p]\approx\left(\frac{3^m}{r}\right)^{\gamma A_d(p)},
\qquad\text{where}\quad A_d(p)=\frac{p(p+d)}{2(d+2)} ,
$$

for every real $p$ from $2$ up to nearly $\gamma^{-1/2}$. The relative error in the exponent is of order $|\log\gamma|^{-1}$, and the estimate is uniform in the number of scales and in the molecular diffusivity, as long as the latter is weak at the scale $r$. In a single realization of the flow, the upper bound also holds almost surely for averages over space.

The increments of $u$ satisfy the same law. Their moments of order $p$ scale like $r^{\zeta_p}$ with

$$
\zeta_p\approx p-\gamma A_d(p)=p\left(1-\frac{\gamma}{2}\right)-\frac{\gamma p(p-2)}{2(d+2)} .
$$

The first term is the prediction of dimensional analysis, which goes back to Obukhov and [Corrsin](https://doi.org/10.1063/1.1699986). The second term is the anomaly.

![The exponents of the increments lie below the straight line of Obukhov and Corrsin for orders larger than two and touch it at order two; the gap grows quadratically.](figures/exponents.svg)

*Left: the exponents of the increments and the straight line of dimensional analysis. They agree at order two, where the balance of energy fixes the exponent. Right: the distance between them, divided by the Hurst exponent. The orders in the picture are larger than those in the theorem, because otherwise the gap would be too small to see.*

This is the scaling law of Kolmogorov and Obukhov. If we let the square of the averaged gradient, divided by its mean, play the role of the dissipation, then its moments scale as they do in the lognormal theory, with the intermittency coefficient

$$
\mu=\frac{4\gamma}{d+2} .
$$

There is nothing intermittent about the flow. Its statistics are exactly self-similar, and the moments of its averages have exponents which are linear in $p$. The intermittency is created by the equation. Nor do we assume that the scales of the solution are independent. The shells of the flow are independent, but the solution depends on all of them at once, in a nonlinear way. The main point of the proof is that it nevertheless behaves like a product of nearly independent factors, one for each scale.

The precise statements, with all of their hypotheses, are on the [page of the main paper](papers/anomalous-scaling/README.md).

## A game

Why do we measure intermittency with moments? Suppose that we start with one dollar and repeatedly flip a fair coin. Each time it lands on heads, our money is multiplied by $1+\delta$, and each time it lands on tails, it is multiplied by $1-\delta$, where $\delta$ is small. The game is fair, so on average we always have one dollar. But about half of the flips are heads, and so after $N$ flips we typically have about

$$
(1-\delta^2)^{N/2}\approx e^{-N\delta^2/2}
$$

dollars, which is almost nothing if $N$ is much larger than $\delta^{-2}$. The mean is still equal to one because, very rarely, we have a lot of money.

![Animation of a fair coin game: the players drift toward zero, the money moves to a few rich players, and the mean stays one dollar. After 900 flips the richest one percent own 75 percent of the money.](figures/game.gif)

*Ten million players play this game, with ten percent of their money at stake in each flip. Blue: where the players are. Orange: where the money is. After 900 flips a typical player has about one cent, and the richest one percent own three quarters of the money.*

The mean does not detect this, but the higher moments do. If $X_N$ is the money after $N$ flips and $q\delta$ is small, then

$$
\mathbb{E}[X_N^q]\approx\exp\left(\frac{q(q-1)}{2}N\delta^2\right) .
$$

If the money were nearly constant, all of these moments would be close to one.

In our problem, the players are the points of space, the flips are the scales, and the money is the square of the averaged gradient, divided by its mean. The formula for the moments is the same, with one flip for each scale and $\delta^2=\mu\log 3$. The game also tells us where the money is: most of it belongs to a small fraction of the players, about $e^{-N\delta^2/2}$ of them. This suggests that, at zero viscosity, the dissipation is carried by a set whose dimension is slightly smaller than that of space, close to $d-\mu/2$. This is proved in the [last of the companion papers](papers/multifractal-structure/README.md).

## Why this exponent

The gradient is a vector, and at each scale it is multiplied by a random matrix rather than by a number. There is a short argument for the value of the exponent which uses only symmetries and conservation laws.

Suppose that, in passing from one scale to the next, the gradient is multiplied by a random matrix $M$ which is close to the identity and isotropic in law, and that the matrices at different scales are independent. Then the moment of order $p$ is multiplied at each scale by a factor $3^{\Lambda(p)}$, where $\Lambda$ is well-approximated by a quadratic polynomial. Three conditions determine this polynomial:

$$
\Lambda(0)=0,\qquad\Lambda(2)=\gamma,\qquad\Lambda(-d)=0 .
$$

The first is trivial. The second is the **balance of energy**: the energy dissipated in the large cube is the sum of the energies dissipated in the cells, and so the second moment of the gradient must grow like the effective diffusivity. The third is a consequence of **incompressibility**: to leading order the matrix $M$ has determinant one, and for a matrix of determinant one the average of $|M\theta|^{-d}$ over all directions $\theta$ is equal to one. The only quadratic polynomial which satisfies the three conditions is $\gamma A_d(p)$.

![Gray parabolas through two fixed points. A third point, given by incompressibility, selects the blue one.](figures/three-conditions.svg)

*The gray curves are the quadratic polynomials which satisfy the first two conditions, one for each value of the intermittency coefficient. Only the blue one also satisfies the third condition.*

In the theory of 1962, the exponent is also a quadratic polynomial which vanishes at zero, and an exact relation, the four-fifths law, fixes its value at $p=3$. This leaves one free parameter, which is $\mu$. For the scalar, the balance of energy plays the role of the four-fifths law, and the incompressibility of the flow supplies the missing condition.

## The proof

The proof is a renormalization group argument. We integrate out the shells in blocks of $h$ scales, where $h$ is of order $|\log\gamma|$, and follow the moments of the gradient, rather than only the effective diffusivity, from one block to the next.

Within one block, the computation is perturbative. The shells below the block have been integrated out, and are represented by the effective diffusivity. The new shells are small compared to it, by a factor of order $\sqrt\gamma$, no matter how small the molecular diffusivity is. To first order, they change a slope $e$ into $(I+\mathbf{T})e$, where the random matrix $\mathbf{T}$ is linear in the new shells, and a cell deep inside the cube sees $(I+\mathbf{T})e$ as its new slope. This is the matrix $M$ of the previous section, for several scales at once. Its covariance can be computed exactly, and gives $A_d(p)$ again.

The difficulty is that the solution is not a product of independent matrices, and the errors in this approximation are larger than the effect. The gain that we want to detect in one scale is of order $\gamma$. The error is of order $\sqrt\gamma$, at every scale. If we only bound it, we learn nothing. We must show that the errors of first order cancel.

![A staircase of equal gains with small errors. Below it, larger arrows up and down that cancel except for the two ends.](figures/blocks.svg)

*The gains in the blocks add up, and so do the errors of second order, but these are smaller by a factor of the length of the block. The errors of first order are larger than the gains. They telescope, and only the two ends remain.*

They cancel for two reasons. The part of the first-order error which is linear in the new shells has mean zero, and is independent of what happens at the smaller scales. The nonlinear part is correlated with the smaller scales only through averages over many cells, which fluctuate very little. What remains is a mean, and the means of successive blocks telescope: each of them is a difference $b_m-b_{m-h}$ of numbers of size $\sqrt\gamma$, and so their sum over all the blocks is still at most of order $\sqrt\gamma$. After this, the errors of second order cost only a relative error $1/h$ in the exponent, and this is where the $|\log\gamma|^{-1}$ in the theorem comes from.

There is one more trap. The errors must be bounded by the same moments that we are trying to estimate. The usual tool is Hölder's inequality, but it raises the order of the moment, and the ratio of two different moments grows with the number of scales: this is what intermittency means. The proof avoids it with an estimate for averages over space, in which distant cells are independent. The [page of the main paper](papers/anomalous-scaling/README.md#the-proof-in-more-detail) explains this step by step.

## The companion papers

The phenomenological theory of intermittency makes many other predictions, about the dissipation, the trajectories of particles, the limit of zero viscosity, the fluctuations in a single realization, and the geometry of the set where the dissipation concentrates. Much of this picture can be proved in the present model. When the companion papers cite numbered statements of the main paper, they refer to its [long version](papers/anomalous-scaling/long-version/anomalous-scaling-long-version.pdf).

### [The intermittent field](papers/intermittent-field/README.md): the cascade is the limit

In the heuristic picture, two cells have the same history down to the scale of their distance, and independent histories below it. This is a theorem in the limit of small $\gamma$. When $\gamma\to 0$ and the number of scales is of order $\gamma^{-1}$, the averages of the gradient over several randomly placed cells converge jointly, with all of their moments, to a Brownian motion on the group $\mathbf{SL}(d)$ of matrices of determinant one, indexed by a tree. It is only a limit: at the next order in $\gamma$, the joint effect of two shells is different from that of a composition of independent maps.

![One ellipse moves down a trunk, which splits into two branches. After the split, two ellipses are deformed independently. The area does not change.](figures/tree.gif)

*The limit for two cells. The ellipse shows how the matrix of a cell deforms the circle of slopes. Down to the scale of the distance between the cells, both are deformed by the same matrices. After that, the matrices are independent. On the right is the logarithm of the length of the marked radius, for both cells.*

### [Lagrangian intermittency](papers/lagrangian-intermittency/README.md): dissipation and particles

The moments of the dissipation in a cell have the exponents postulated by Kolmogorov and Obukhov, with the same coefficient $\mu=4\gamma/(d+2)$. The paper also follows the scalar along the path of a diffusing particle. Its increments along the path have the leading exponents $(p-\gamma A_d(p))/(2-\gamma)$ in time. As $\gamma\to 0$, an increment becomes the product of a Gaussian variable and an independent lognormal one, and once it is divided by the square root of the dissipation which the particle has met, only the Gaussian is left.

### [Matrix chaos](papers/matrix-chaos/README.md): multiplying matrices scale by scale

This paper leaves the equation aside. It studies random fields of matrices which are built, like the limit above, by multiplying the contributions of a Gaussian noise at the different scales in their order. For numbers, this is the theory of Gaussian multiplicative chaos. Matrices do not commute, and there are several inequivalent fields. In one of them the energy concentrates on a set of dimension exactly $d-\frac{2\gamma}{d+2}$, where $\gamma$ is now the intensity of the noise, and the full multifractal spectrum is explicit.

### [Quenched intermittency](papers/quenched-intermittency/README.md): zero viscosity, and one realization

As $\nu\to 0$, the solutions converge to a Hölder continuous field, and its dissipation does not vanish. The exponents $\xi_p\approx\gamma A_d(p)$ of the limit exist, and $\xi_2=\gamma$. The paper then asks whether one realization of the flow shows the same exponents as the average over all realizations. For Gaussian shells it does, almost surely, for $p$ up to about $(2d(d+2)/\gamma)^{1/2}$, and beyond this order it does not. There the moments are dominated by events which are not seen in a typical realization.

![Two exponents agree up to a critical order. Beyond it, the exponent for one flow follows the tangent line and lies below the parabola.](figures/one-flow.svg)

*The growth exponents for the average over all flows and for one flow. They agree up to a critical order and then separate. The picture is computed for the cascade model and not for the equation. For the equation with Gaussian shells, the critical order is the same to leading order as the Hurst exponent tends to zero.*

### [Multifractal structure](papers/multifractal-structure/README.md): where the dissipation is

At zero viscosity, the dissipation is a random measure which is spread very unevenly. How large is the set of points at which it has a given strength? The multifractal formalism of Parisi and Frisch, explained in Chapter 8 of the book of [Frisch](https://doi.org/10.1017/CBO9781139170666), answers this with a Legendre transform of the exponents. In this model, the formula is a theorem, in a range of orders and almost surely. To leading order in $\gamma$ the answer is a parabola, as in the lognormal model, and the dissipation is carried by a set of dimension $d-\frac{2\gamma}{d+2}$, up to a smaller error.

![A parabola which is touched by lines of slope zero, one and two.](figures/spectrum.svg)

*The size of the set of points with a given local dimension, to leading order. The tangent of slope one touches the parabola at the set which carries the dissipation.*

The limit of zero viscosity is studied from the point of view of the particles in [*Spontaneous stochasticity and anomalous dissipation in self-similar random incompressible flows*](https://github.com/scottnarmstrong/SpontaneousStochasticity), by Armstrong, Bou-Rabee and Kuusi.

## What this does not say

We do not claim that any of this explains intermittency in a real turbulent fluid. The equation is linear, the flow is prescribed and does not depend on time, and $\gamma$ is small, whereas the value which corresponds to Kolmogorov's theory is $\gamma=4/3$. The exponents are identified to leading order in $\gamma$, and for the orders $p$ in the ranges stated in the papers.

But it does show that the ideas of the phenomenological theory, namely independent multipliers, lognormality, refined similarity and multifractality, can be consequences of an equation, rather than hypotheses about its solutions.

## What was known

**In physics.** Most of what is known about the anomalous scaling of a passive scalar concerns the model of [Kraichnan](https://doi.org/10.1103/PhysRevLett.72.1016), in which the velocity is white in time and the equations for the correlation functions are closed. [Gawędzki and Kupiainen](https://doi.org/10.1103/PhysRevLett.75.3834), [Chertkov, Falkovich, Kolokolov and Lebedev](https://doi.org/10.1103/PhysRevE.52.4924) and [Bernard, Gawędzki and Kupiainen](https://doi.org/10.1103/PhysRevE.54.2564) computed the exponents from the homogeneous solutions of these equations; see the survey of [Falkovich, Gawędzki and Vergassola](https://doi.org/10.1103/RevModPhys.73.913). For flows which are frozen in time, like ours, the exponents were obtained by [Antonov](https://doi.org/10.1103/PhysRevE.60.6691) from a renormalization group computation, by the method of [Adzhemyan, Antonov and Vasil'ev](https://doi.org/10.1103/PhysRevE.58.1823). The theorems of the main paper confirm this prediction to first order.

**In mathematics.** For the Kraichnan model, anomalous regularization and dissipation were proved by [Galeati, Grotto and Maurelli](https://arxiv.org/abs/2407.16668), [Drivas, Galeati and Pappalettera](https://arxiv.org/abs/2509.10211) and [Rowan](https://arxiv.org/abs/2512.02853). The closest results to ours concern the critical case $\gamma=0$, in which the effective diffusivity grows like a power of a logarithm. There, the connection to Brownian motion on $\mathbf{SL}(d)$ was found by [Morfe, Otto and Wagner](https://arxiv.org/abs/2511.15473), after the work of [Otto and Wagner](https://arxiv.org/abs/2404.13641) on intermittency in two dimensions, and its moments were studied by [Kuzgun, Otto and Wagner](https://arxiv.org/abs/2602.07167). The exponent $A_d$ appears much earlier in the study of isotropic stochastic flows by [Le Jan](https://doi.org/10.1007/BF00531870) and [Baxendale and Harris](https://doi.org/10.1214/aop/1176992360).

The analysis of the main paper builds on that of [Armstrong, Bou-Rabee and Kuusi](https://arxiv.org/abs/2601.22142), from which it takes the estimates for the effective diffusivity and for the homogenization errors at each scale. A longer discussion is in Section 1.5 of the [paper](https://arxiv.org/abs/2612.50939).

## The proofs in Lean

The six papers have been formalized in [Lean 4](https://lean-lang.org), a language in which a computer checks every step of a proof. The folder [`lean`](lean/README.md) contains more than a million lines of code. The libraries have no unproved statements, and no axioms other than the three standard ones of Lean.

**The main paper is fully formalized, with its proof.** The library [`AZCondensed`](lean/AZCondensed) follows the 77 pages of the paper from the assumptions on the flow to the induction on the scale. Every numbered definition, lemma, proposition and theorem has a counterpart in Lean, and the two are listed side by side in a [table](lean/docs/anomalous-scaling.md). The estimates which the paper takes from the work of Armstrong, Bou-Rabee and Kuusi are not assumed. They are proved in Lean too, in the formalization of that paper.

**The companion papers.** Each of them has its own library, in which its theorems are proved. *Matrix chaos* is independent of the other papers. The other four build on the [long version](papers/anomalous-scaling/README.md#where-to-find-what) of the main paper, which was written by AI agents directed by the authors. It has the same theorems and a longer proof, and it is formalized separately.

A reader who wants to know what has been proved does not need to read the proofs, only the statements and the definitions on which they rest. For this purpose, most of the main theorems are stated a second time, in files which use nothing but [Mathlib](https://github.com/leanprover-community/mathlib4), the mathematical library of Lean. In these files, and only there, the proofs are left open. The program `lake comparator` checks that the libraries prove exactly these statements. The three main results of the main paper are among them, in a [file](lean/QuenchedIntermittencyChallenges/AZC/Challenge.lean) of about 390 lines, and they are proved from `AZCondensed`. For each paper, a [table](lean/docs/README.md) leads from the numbered statements to their Lean counterparts and says where the two differ in form.

The code builds on Mathlib, on [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining), [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean) and [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess), and on the formalizations of the two papers of Armstrong, Bou-Rabee and Kuusi, [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion) and [SpontaneousStochasticity](https://github.com/scottnarmstrong/SpontaneousStochasticity). The page of the folder `lean` explains [how to check the proofs](lean/README.md#how-to-check-it).

## Use of AI

This project was started in the fall of 2025, and the main paper is part of the PhD thesis of Shayan Zahedi. The ideas and the strategy of its proof are due to the authors. After a nearly complete first draft had been written by hand, AI agents were used to help with some of the technical details, to simplify them, and to help write the introduction and the explanations.

*The intermittent field* was written by AI agents, on the basis of an extensive outline and of ideas developed by the authors. The other four companion papers were developed more autonomously by AI agents, with much less supervision, and for this reason they are not signed by the authors. All of the Lean code was written by AI agents, and so were these pages, under the direction of the authors.

## Citation and license

To cite the main paper:

```bibtex
@misc{ArmstrongZahedi2026,
  author = {Scott Armstrong and Shayan Zahedi},
  title  = {Anomalous scaling of structure functions in self-similar random incompressible flows},
  year   = {2026},
  eprint = {2612.50939},
  archivePrefix = {arXiv},
  primaryClass  = {math-ph},
  note   = {Lean formalization: \url{https://github.com/scottnarmstrong/Intermittency}}
}
```

The file [`CITATION.cff`](CITATION.cff) has the details for the other papers and for the code. The Lean code and all programs in this repository are licensed under the [Apache License 2.0](LICENSE). The papers with their LaTeX files, the guides, and the figures and animations are licensed under the [Creative Commons Attribution 4.0 International License](papers/LICENSE) (CC BY 4.0). *Anomalous scaling of structure functions in self-similar random incompressible flows* and *The intermittent field of a self-similar random incompressible flow* are © Scott Armstrong and Shayan Zahedi.
