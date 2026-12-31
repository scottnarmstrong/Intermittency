module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.eq_coarseSlope_iff
public import AnomalousScaling.Frozen.Defs.solutionFun

/-!
# The functions of a two-level configuration

AZ Definition 9.1(b) (`d.two.level`, `sections/09-two-levels.tex:44-49`). The configuration is
the data `hs : n + 2 ≤ L' ≤ L ≤ m` and the pair `i = (z, z')`. The fresh matrix
`T = T_{□_m,m-L}(I_z)` is `AnomalousScaling.blockFresh M hs i ω`, the slope `Σ` with `Σξ = ∇ℓ(w[ξ], W')` is
`AnomalousScaling.coarseSlope M hs i ω`, and `f_{l,l'}` is `bandForcing ω l l'`. This file defines `u[ξ]`,
`v[ξ]`, `w[ξ]`, `g[ξ]`, `w'[ξ]` and `g'[ξ]` as functions.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ}

/-- `u[ξ] = F(□_m, ξ, 0; a_m)`. -/
@[expose] noncomputable def twoU (M : ABKModel d) (n m : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    Vec d → ℝ :=
  haveI := neZero_of_model M
  solutionFun (cube (latticePt n 0) m) (cube_isDomain _ m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ 0

/-- `v[ξ] = F(W_z, (I + T)ξ, 0; a_L)`. -/
@[expose] noncomputable def twoV (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → ℝ :=
  haveI := neZero_of_model M
  solutionFun (cube (latticePt n i.1.1) L) (cube_isDomain _ L) (coeffField M.nu L ω)
    (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
    (matVecMul (1 + blockFresh M hs i ω) ξ) 0

/-- `w[ξ] = u[ξ] - v[ξ]` on `W_z`. -/
@[expose] noncomputable def twoW (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → ℝ :=
  fun x ↦ twoU M n m ω ξ x - twoV M hs i ω ξ x

/-- The coarse correction of Definition 3.8 is `w[ξ]` on the grandchild. -/
theorem coarseCorrection_ae_eq_twoW (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    coarseCorrection M hs i ω ξ =ᵐ[volume.restrict (cube (latticePt n i.1.2) L')]
      twoW M hs i ω ξ :=
  MemLp.coeFn_toLp _

/-- `g[ξ] = f_{m,L} (u[ξ] - (u[ξ])_{W_z})`. -/
@[expose] noncomputable def twoG (M : ABKModel d) (n L m : ℤ) (z : Fin d → ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → Vec d :=
  fun x ↦ (twoU M n m ω ξ x - volumeAverage (cube (latticePt n z) L) (twoU M n m ω ξ)) •
    bandForcing ω m L x

/-- `w'[ξ] = w[ξ] - F(W', Σξ, 0; a_{L'})` on `W'`. -/
@[expose] noncomputable def twoW' (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → ℝ :=
  haveI := neZero_of_model M
  fun x ↦ twoW M hs i ω ξ x -
    solutionFun (cube (latticePt n i.1.2) L') (cube_isDomain _ L') (coeffField M.nu L' ω)
      (coeffField_isUniformlyElliptic M.nu_pos L' ω (cube_isDomain _ L').2.1)
      (matVecMul (coarseSlope M hs i ω) ξ) 0 x

/-- `g'[ξ] = g[ξ] + f_{L,L'} (w[ξ] - (w[ξ])_{W'})` on `W'`. -/
@[expose] noncomputable def twoG' (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → Vec d :=
  fun x ↦ twoG M n L m i.1.1 ω ξ x +
    (twoW M hs i ω ξ x - volumeAverage (cube (latticePt n i.1.2) L') (twoW M hs i ω ξ)) •
      bandForcing ω L L' x

end AnomalousScaling.TwoLevel
