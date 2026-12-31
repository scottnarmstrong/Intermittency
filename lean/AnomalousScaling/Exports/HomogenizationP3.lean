module

public import Homogenization.Sobolev.Foundations.Cutoff.DerivativeBounds
public import Homogenization.Sobolev.Truncation.MatchedTrace
public import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy

/-!
# Homogenization inputs for *The intermittent field*

Re-exports, for `IntermittentField`, three Homogenization modules used by *The intermittent field* Lemma 7.1
(the Poisson comparator `‖v̄‖_∞ ≤ 1/8` and the affine solution bounds):

* `Homogenization.Sobolev.Foundations.Cutoff.DerivativeBounds`:
  `Homogenization.fderiv_coord_sub_const_sq_apply_basisVec` (derivative of `x ↦ (x i - c i)^2`);
* `Homogenization.Sobolev.Truncation.MatchedTrace`:
  `Homogenization.memH10_max_sub_matched` (the truncation `(u - s)⁺` of an `H¹` function with
  matching trace lies in `H¹₀`);
* `Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy`:
  `Homogenization.memH10_of_ae_eq_h10` (an `H¹` function a.e. equal to an `H¹₀` function lies in
  `H¹₀`) and, for later use, `Homogenization.coupled_levelEnergy`.

No statement is restated here: the module consists of the public imports only.
-/
