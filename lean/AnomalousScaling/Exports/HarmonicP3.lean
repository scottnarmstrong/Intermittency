module

public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicInteriorGradient
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicBallMeanValue
public import Homogenization.Sobolev.H1.Algebra.Membership
public import Homogenization.Sobolev.H1.BasicLemmas

/-!
# Harmonic functions and `H¹₀` for *The intermittent field*

Public imports, for `IntermittentField`, of the modules on Weyl's lemma and on membership in `H¹₀`. No
statement is repeated here. Each import, with what it provides:

* `Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl`:
  `exists_contDiff_ae_eq_of_isWeaklyHarmonicOn` (Weyl's lemma: a weakly harmonic function is a.e.
  equal to a smooth one) and, through its imports, `IsWeaklyHarmonicOn` (`HarmonicWeak`).
* `Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicInteriorGradient`:
  `exists_interior_gradient_bound`, the interior gradient estimate for harmonic functions.
* `Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicBallMeanValue`: the ball
  mean-value property for harmonic functions.
* `Homogenization.Sobolev.H1.Algebra.Membership`: `memH10_mul_of_contDiff_hasCompactSupport`
  (a smooth compactly supported cutoff times an `H¹₀` function is in `H¹₀`).
* `Homogenization.Sobolev.H1.BasicLemmas`: `memH10_of_contDiff` and `H10Function.ofContDiff`
  (smooth compactly supported functions as `H¹₀` functions).
-/
