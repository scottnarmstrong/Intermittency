module

public import AnomalousScaling.Exports.Ellipticity
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.pathError_eq_cubeError
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw

import QuenchedIntermittency.Bridge.B2B.Descent
import QuenchedIntermittency.Window.Descent.Errors.Main

/-! Proof of `window_descent_bounds`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Provider

/-- Lemma 6.2(a,b). A tail bound for the descent errors and the deterministic descent estimate
on the event where the two error tests pass. -/
theorem window_descent_bounds (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ tstar C' : ℝ, 0 < tstar ∧ tstar ≤ 1 / 4 ∧ 0 < C' ∧
    ∀ (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
      (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1) (C₆ εstar : ℝ),
      10 ≤ C₆ → 0 < εstar → εstar ≤ 1 / 4 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∀ γflat : ℝ, 0 < γflat →
        ∃ γdes : ℝ, 0 < γdes ∧ γdes ≤ γflat ∧
        ∀ cflat : ℝ, 0 < cflat → cflat ≤ 1 →
        ∀ γ : ℝ, 0 < γ → γ ≤ γdes →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        let h := blockLength κ γ
        32 ≤ h →
        ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
        let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
        ∀ l : ℤ, n + 2 + kin ≤ l → ∀ x ∈ cube (0 : Vec d) (l - 2),
          let l' := l - kin
          let W := cube (0 : Vec d) l
          let V := cube x
          let err := fun ω r ↦ pathError M.nu (sigmaBar M) ∅ 1 ω x r l
          let errSum := fun ω ↦ ∑ r ∈ Finset.Icc (l' + 2) (l - 1), err ω r
          (M.P.toMeasure {ω | εstar < errSum ω} ≤
            ENNReal.ofReal (C * Real.exp (-(c * (h : ℝ) * p)))) ∧
          (εstar ≤ tstar → ∀ ω,
            let a := coeffField M.nu l ω
            homogErrorS (1 / 16) 1 0 l a (sigmaBar M l) ≤ εstar →
            errSum ω ≤ εstar →
            let u := fun e ↦ solutionFun W (cube_isDomain 0 l) a
              (coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain 0 l).2.1) e 0
            let f := fun e y ↦ u e y - vecDot e y
            (∀ e : Vec d, vecNorm e = 1 →
              (∀ r ∈ Finset.Icc (l' + 2) (l - 1),
                ∃ hf : MemLp (f e) 2 (volume.restrict (V r)),
                  cubeOscillation (V r) r (f e) +
                    vecNorm (affineSlope (V r) (cube_isDomain x r) (hf.toLp (f e))) ≤ C' * εstar) ∧
              affineExcessScaled (l' + 2) (V (l' + 2)) (u e) ≤ C' * εstar ∧
              (C' * εstar ≤ 1 / 2 → cubeOscillation (V (l' + 4)) (l' + 4) (u e) ≤ 1)) ∧
            ∃ (hu : ∀ e : Vec d, MemLp (u e) 2 (volume.restrict (V (l' + 2)))) (G : Mat d),
              (∀ e : Vec d, matVecMul G e =
                affineSlope (V (l' + 2)) (cube_isDomain x (l' + 2)) ((hu e).toLp (u e))) ∧
              matrixOperatorNorm (G - 1) ≤ C' * εstar) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨tstar, C', ht, ht₄, hC', Hdet⟩ := Bridge.B2B.window_descent_solution_bounds d hd
  refine ⟨tstar, C', ht, ht₄, hC', ?_⟩
  intro cstar hcstar κ hκ C₆ εstar hC₆ hε hε₄
  obtain ⟨c, C, δ, hc, hC, hδ, HA⟩ :=
    Window.qidesA_prob_sum_pathError_gt d hd cstar hcstar κ hκ C₆ εstar (by linarith) hε
  refine ⟨c, C, hc, hC, fun Cmol hCmol γflat hγflat ↦
    ⟨min γflat δ, lt_min hγflat hδ, min_le_left _ _, ?_⟩⟩
  intro cflat hcf hcf1 γ hγ hγdes M hM hrot h hh p hp hpmax n hmol kin l hl x hx l' W V err errSum
  refine ⟨HA cflat hcf hcf1 γ hγ (hγdes.trans (min_le_right _ _)) M hM hrot p hp hpmax l x, ?_⟩
  intro hεt ω a htop hpath u f
  have hkin : 2 * h + 2 ≤ kin := by
    have hmul := mul_le_mul_of_nonneg_right
      (le_max_left (2 : ℤ) ⌈C₆ * p / (h : ℝ)⌉) (show 0 ≤ h by omega)
    dsimp only [kin]
    omega
  have hs : (l' + 2) + 3 ≤ l := by dsimp [l']; omega
  simpa only [show (l' + 2) + 2 = l' + 4 by omega] using
    Hdet εstar hε hεt M ω 0 x l (l' + 2) hx hs htop hpath

end QuenchedIntermittency.Provider
