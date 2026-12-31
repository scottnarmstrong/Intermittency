module

public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_coord
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_gaussianSpace
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellCoord
public import QuenchedIntermittency.Frozen.Defs.Separation_qidirB_strain
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess

import QuenchedIntermittency.Separation.DirMain.Direction

/-! # Proof of `exists_unit_cameronMartin_direction`

Source: *Quenched intermittency*, `sections/08-separation.tex:36-50`. -/

public section

open Filter MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.Provider

/-- Lemma 10.2. A unit Cameron–Martin direction for the zero Gaussian shell, with
closed support in the prescribed cube and the two quantitative Poisson bounds. -/
theorem exists_unit_cameronMartin_direction (d : ℕ) (hd : 2 ≤ d) (cG : ℝ) (_hcG : 0 < cG) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (rstar : ℕ) (C : ℝ), 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∀ Mg : ABKModel d, IsShellModel Mg γ cG → IsRotationInvariant Mg →
      IsCentredGaussianProcess qicm_coord Mg.P.toMeasure →
      ∀ (r₀ : ℤ) (_hr : (rstar : ℤ) ≤ r₀),
        ∃ (f : ShellField d) (Z : ShellField d → ℝ)
          (hZ : MemLp Z 2 (ShellField.zeroShellLaw Mg.P).toMeasure),
          hZ.toLp Z ∈ qicm_gaussianSpace qicm_shellCoord (ShellField.zeroShellLaw Mg.P).toMeasure ∧
          (∫ j, Z j ^ 2 ∂(ShellField.zeroShellLaw Mg.P).toMeasure) = 1 ∧
          (∀ x i m, f x i m = ∫ j, j x i m * Z j ∂(ShellField.zeroShellLaw Mg.P).toMeasure) ∧
          tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) ∧
          (∀ x, shellWeight 0 f x ≤ C) ∧
          ∀ (L : ℤ) (_hL : r₀ + 3 ≤ L) (ξ : Vec d),
            ∃ w : H10Function (cube (0 : Vec d) L),
              IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
                w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
              cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
                C * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) * vecNorm ξ ∧
              ∀ (J : ℤ) (_hJ : 2 ≤ J),
                let V := cube (0 : Vec d) (-J)
                let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
                  (chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega))
                vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J))
                  (u.memL2.toLp u.toFun) - matVecMul (qidirB_strain d cG) ξ) +
                  affineExcessScaled (-J) V u.toFun ≤
                  C * ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
                    vecNorm ξ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨rstar, C, hC, hdirection⟩ := qidir_direction d cG _hcG
  exact ⟨rstar, C, hC, fun γ _ _ Mg hM hrot hGauss r₀ hr ↦
    hdirection Mg γ hM hrot hGauss r₀ hr⟩

end QuenchedIntermittency.Provider
