# The figures

Each picture in the guides is drawn by a program in the folder [`src`](src), which has the same name as the picture. The programs need Python with NumPy, SciPy and Matplotlib. They share the colors and fonts in [`style.py`](src/style.py). The three simulations of the equation use the solver in [`stirred.py`](src/stirred.py), and the longest of them takes about twenty minutes.

| Picture | Content | Kind |
|---|---|---|
| [`observe.gif`](observe.gif) | A solution of the equation in one flow, and its gradient averaged over smaller and smaller cells | simulation of the equation |
| [`exponents.svg`](exponents.svg) | The exponents of the structure functions | formula, to leading order |
| [`three-conditions.svg`](three-conditions.svg) | The three conditions which determine the exponents | exact formula |
| [`blocks.svg`](blocks.svg) | The gains and the errors in the blocks of scales | diagram |
| [`game.gif`](game.gif) | A game with fair coins, played by ten million players | simulation |
| [`tree.gif`](tree.gif) | The matrices of two cells: common up to their separation and then independent | simulation of the limit |
| [`path.gif`](path.gif) | The path of a diffusing particle, the scalar along it, and the dissipation which it meets | simulation of the equation |
| [`tails.gif`](tails.gif) | The law of the change of the scalar along the path of a particle | exact density of the limit, and samples |
| [`cascade.gif`](cascade.gif) | The energy density of a cascade of random matrices | simulation of the cascade model |
| [`order.svg`](order.svg) | Two stretchings applied in either order | exact computation |
| [`inviscid.gif`](inviscid.gif) | The solution in one flow and its dissipation, as the molecular diffusivity decreases | simulation of the equation |
| [`one-flow.svg`](one-flow.svg) | The growth exponents for all flows and for one flow | exact formula, and simulation of the cascade model |
| [`walkers.gif`](walkers.gif) | The local dimension at points chosen in two ways | simulation of the limit model |
| [`spectrum.svg`](spectrum.svg) | The spectrum of local dimensions of the dissipation | formula, to leading order |
