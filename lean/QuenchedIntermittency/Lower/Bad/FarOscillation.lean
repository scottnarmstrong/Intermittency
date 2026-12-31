module

public import QuenchedIntermittency.Lower.Cells.Good
public import QuenchedIntermittency.Moments.Window.Resample.Defs
import QuenchedIntermittency.Moments.Window.Spatial.Det
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.Weighted.Defs.Continuity
import IntermittentField.Exponents.Projections.Coefficients

/-! # Oscillation of the resampling difference in a far window

The fields agree on each far window. The restriction of the solution
difference is then admissible with zero forcing, and *The intermittent field* (11.12) bounds its
size by the exterior energy of the difference.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

/-- On a far window contained in the exterior set, the homogeneous difference
has normalized size controlled by its exterior gradient energy. -/
theorem qilowB_far_oscillation :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (m : ℤ) (ω η : ℤ → ShellField d)
      (U S : Set (Vec d)) (u v : H1Function U),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) U u 0 →
      IsDivFormWeakSolutionOn (coeffField M.nu m η) U v 0 →
      IntegrableOn (fun y ↦ M.nu * vecNormSq ((u - v).grad y)) S →
      ∀ (l : ℤ) (j : Fin d → ℤ) (Cδ C₃ : ℝ),
        let W := lowWindow l j
        W.carrier ⊆ S → W.carrier ⊆ U →
        Set.EqOn (coeffField M.nu m ω) (coeffField M.nu m η) W.carrier →
        qiresampleZ M (l - 3) m (N := 0) (fun _ ↦ W.centre) ω ≤ C₃ →
        ∃ w : H1Function W.carrier,
          IsAdmissiblePair W (coeffField M.nu m ω) w 0 ∧
          w.grad =ᵐ[volume.restrict W.carrier] (u - v).grad ∧
          normalizedSize (sigmaBar M) Cδ (l - 3) W.carrier w.toFun 0 ≤
            ENNReal.ofReal (Real.sqrt (C * C₃ ^ 2 *
              (∫ y in S, M.nu * vecNormSq ((u - v).grad y)) /
              ((volume W.carrier).toReal * sigmaBar M (l - 3)))) := by
  obtain ⟨C, hC, HC⟩ := exproj_osc (d := d)
  refine ⟨C, hC, ?_⟩
  intro M m ω η U S u v hu hv hInt l j Cδ C₃ W hWS hWU hag hZ
  let a := coeffField M.nu m ω
  let hopen := (isDomain_window W).1
  let w := u.restrict hopen hWU - v.restrict hopen hWU
  have hwGrad : w.grad = (u - v).grad := rfl
  have hW : W.carrier = rotCube 1 W.centre (l - 3) := rfl
  have hW' : W.carrier = cube W.centre (l - 3) := hW.trans (compare_rotCube_one _ _)
  have hw₁ := isDivFormWeakSolutionOn_restrict hopen hWU hu
  have hw₂ := Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff hopen.measurableSet
    (fun _ hx ↦ (hag hx).symm) (isDivFormWeakSolutionOn_restrict hopen hWU hv)
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (isDomain_window W).2.1
  have hw : IsDivFormWeakSolutionOn a W.carrier w 0 := by
    have H := TwoLevel.weak_sub ha MemLp.zero MemLp.zero hw₁ hw₂
    simpa only [sub_zero] using H
  have hosc : sigmaBar M (l - 3) * cubeOscillation W.carrier (l - 3) w.toFun ^ 2 ≤
      C * C₃ ^ 2 * (M.nu * volumeAverage W.carrier fun y ↦ vecNormSq (w.grad y)) := by
    exact HC W.centre (l - 3) a ha M.nu M.nu_pos
      (Filter.Eventually.of_forall (FirstOrder.osa_symmPart_coeffField M.nu m ω))
      _ (qiresample_H_skew ω W.centre (l - 3) m) (sigmaBar M (l - 3)) C₃
      (Annealed.sigmaBar M (l - 3)).2
      ((qiresampleZ_ge M (l - 3) m (fun _ : Fin 1 ↦ W.centre) ω 0).trans hZ) w hw
  have hV : 0 < (volume W.carrier).toReal := by
    rw [hW']
    exact ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  have hσ : 0 < sigmaBar M (l - 3) := (Annealed.sigmaBar M (l - 3)).2
  have hmul : 0 ≤ C * C₃ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
  have hmon := setIntegral_mono_set hInt
    (Filter.Eventually.of_forall (fun y ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg ((u - v).grad y))))
    (Filter.Eventually.of_forall hWS)
  let J := ∫ y in S, M.nu * vecNormSq ((u - v).grad y)
  have haver : M.nu * volumeAverage W.carrier (fun y ↦ vecNormSq (w.grad y)) ≤
      ((volume W.carrier).toReal)⁻¹ * J := by
    rw [volumeAverage, hwGrad, mul_left_comm, ← integral_const_mul M.nu]
    exact mul_le_mul_of_nonneg_left hmon (inv_nonneg.2 hV.le)
  have hsq := hosc.trans (mul_le_mul_of_nonneg_left haver hmul)
  have hsq' : cubeOscillation W.carrier (l - 3) w.toFun ^ 2 ≤
      C * C₃ ^ 2 * J / ((volume W.carrier).toReal * sigmaBar M (l - 3)) := by
    apply (le_div_iff₀ (mul_pos hV hσ)).2
    calc
      _ = (sigmaBar M (l - 3) * cubeOscillation W.carrier (l - 3) w.toFun ^ 2) *
          (volume W.carrier).toReal := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsq hV.le).trans_eq (by field_simp [hV.ne'])
  have hroot := Real.sqrt_le_sqrt hsq'
  rw [Real.sqrt_sq_eq_abs] at hroot
  have hzero : sizeDelta (sigmaBar M) (l - 3) W.carrier (0 : Vec d → Vec d) = 0 := by
    simpa only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] using
      (Prelim.sizeDelta_smul (sigmaBar M) (l - 3) W.carrier 0 (0 : Vec d → Vec d))
  refine ⟨w, ⟨MemLp.zero, hw⟩, Filter.EventuallyEq.of_eq hwGrad, ?_⟩
  rw [normalizedSize, hzero, mul_zero, add_zero]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hroot)

end QuenchedIntermittency
