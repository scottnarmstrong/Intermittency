module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderSchauderBall

/-!
# Schauder estimates on a ball with a divergence load

The normalization for the ball chart leaves the vector load unscaled and
multiplies the scalar load by the radius.

Adapted from the Superdiffusion library:
`Algsuperdiff/StochasticProcess/Common/Regularity/Ported/ZerothOrderSchauderBall.lean`
-/

public section

namespace SpontaneousStochasticity.Resolvent

open MeasureTheory Homogenization
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ}

/-- Transport both loads in the weak equation to the unit ball. -/
theorem killed_weak_ballTransfer
    {a : CoeffField d} (x₀ : Vec d) {r : ℝ} (hr : 0 < r)
    {u : H1Function (euclideanBall x₀ r)} {g : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a (euclideanBall x₀ r) u g F) :
    IsMatrixDivFormWeakSolutionZerothOrderOn (ballCoeff a x₀ r)
      (smallContrastUnitBall d) (ballTransfer x₀ hr u)
      (ballScalarSource g x₀ r) (fun x => F (ballChart x₀ r x)) := by
  intro psi
  have hrd : (0 : ℝ) < r ^ d := pow_pos hr d
  set A : ℝ := ∫ y in euclideanBall x₀ r,
    vecDot (matVecMul (a y) (u.grad y))
      (psi.toH1Function.grad (r⁻¹ • (y - x₀))) ∂volume with hA
  set C : ℝ := ∫ y in euclideanBall x₀ r,
    vecDot (F y) (psi.toH1Function.grad (r⁻¹ • (y - x₀))) ∂volume with hC
  set B : ℝ := ∫ y in euclideanBall x₀ r,
    g y * psi.toH1Function.toFun (r⁻¹ • (y - x₀)) ∂volume with hB
  have hphi := hu (ballTestTransfer x₀ hr psi)
  have hsmulInv : ∀ x : Vec d, r⁻¹ • (r • x) = x := by
    intro x
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  simp only [ballTestTransfer_grad, ballTestTransfer_toFun, vecDot_smul_right] at hphi
  have hkey : r⁻¹ * A = B - r⁻¹ * C := by
    rw [hA, hB, hC, ← integral_const_mul, ← integral_const_mul]
    exact hphi
  have hL : ∫ x in smallContrastUnitBall d,
      vecDot (matVecMul (ballCoeff a x₀ r x) ((ballTransfer x₀ hr u).grad x))
        (psi.toH1Function.grad x) ∂volume = (r ^ d)⁻¹ * A := by
    have hcov := setIntegral_comp_ballChart x₀ hr
      (fun y => vecDot (matVecMul (a y) (u.grad y))
        (psi.toH1Function.grad (r⁻¹ • (y - x₀))))
    have hfun : (fun x : Vec d =>
        vecDot (matVecMul (a (r • x + x₀)) (u.grad (r • x + x₀)))
          (psi.toH1Function.grad (r⁻¹ • ((r • x + x₀) - x₀)))) =
        fun x : Vec d =>
        vecDot (matVecMul (ballCoeff a x₀ r x) ((ballTransfer x₀ hr u).grad x))
          (psi.toH1Function.grad x) := by
      funext x
      simp [ballCoeff, ballChart, hsmulInv]
    rw [hA, ← hcov, ← hfun]
  have hR : ∫ x in smallContrastUnitBall d,
      ballScalarSource g x₀ r x * psi.toH1Function.toFun x ∂volume =
      r * ((r ^ d)⁻¹ * B) := by
    have hcov := setIntegral_comp_ballChart x₀ hr
      (fun y => g y * psi.toH1Function.toFun (r⁻¹ • (y - x₀)))
    have hfun : (fun x : Vec d =>
        ballScalarSource g x₀ r x * psi.toH1Function.toFun x) =
        fun x : Vec d => r *
          (g (r • x + x₀) * psi.toH1Function.toFun (r⁻¹ • ((r • x + x₀) - x₀))) := by
      funext x
      simp [ballScalarSource, ballChart, hsmulInv, mul_assoc]
    rw [hfun, integral_const_mul, hcov, hB]
  have hV : ∫ x in smallContrastUnitBall d,
      vecDot (F (ballChart x₀ r x)) (psi.toH1Function.grad x) ∂volume = (r ^ d)⁻¹ * C := by
    have hcov := setIntegral_comp_ballChart x₀ hr
      (fun y => vecDot (F y) (psi.toH1Function.grad (r⁻¹ • (y - x₀))))
    have hfun : (fun x : Vec d =>
        vecDot (F (r • x + x₀)) (psi.toH1Function.grad (r⁻¹ • ((r • x + x₀) - x₀)))) =
        fun x : Vec d => vecDot (F (ballChart x₀ r x)) (psi.toH1Function.grad x) := by
      funext x
      simp [ballChart, hsmulInv]
    rw [hC, ← hcov, ← hfun]
  rw [hL, hR, hV]
  have hAB : A = r * B - C := by
    field_simp at hkey
    linarith only [hkey]
  rw [hAB]
  ring

/-- Pull back the unit-ball Schauder estimate with both loads. -/
theorem killed_schauder_ball [NeZero d]
    {a : CoeffField d} (x₀ : Vec d) {r : ℝ} (hr : 0 < r)
    {u : H1Function (euclideanBall x₀ r)} {g : Vec d → ℝ} {F : Vec d → Vec d} {delta alpha : ℝ}
    (hd : 2 ≤ d) (halpha : alpha ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hdelta0 : 0 ≤ delta) (hdelta : delta ≤ smallContrastThreshold d alpha)
    (hameas : Measurable a)
    (ha : CoefficientIdentityDistanceLE (euclideanBall x₀ r) a delta)
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a (euclideanBall x₀ r) u g F)
    (hg : MemScalarLInfOn (euclideanBall x₀ r) g)
    (hF : MemVectorLpOn (smallContrastUnitBall d) (schauderSourceExponent d alpha)
      (fun x => F (ballChart x₀ r x))) :
    ∃ v : Vec d → ℝ,
      ContinuousOn v (euclideanBall x₀ (r / 2)) ∧
      v =ᵐ[volume.restrict (euclideanBall x₀ r)] u.toFun ∧
      EuclideanHolderBoundOn (euclideanBall x₀ (r / 2)) alpha
        (r ^ (1 - alpha) * (smallContrastZerothSchauderConstant d *
          smallContrastZerothOrderDataSize d alpha (ballTransfer x₀ hr u)
            (fun x => F (ballChart x₀ r x)) (ballScalarSource g x₀ r))) v := by
  obtain ⟨-, vRep, hvcont, hvae, hvholder⟩ :=
    schauder_interior_holder_zerothOrder (d := d) hd halpha hdelta0 hdelta
      (measurable_ballCoeff hameas x₀ hr)
      (coefficientIdentityDistanceLE_ballCoeff x₀ hr ha)
      (killed_weak_ballTransfer x₀ hr hu)
      (memScalarLInfOn_ballScalarSource x₀ hr hg) hF
  refine ⟨fun y => r * vRep (ballChartInv x₀ r y), ?_, ?_, ?_⟩
  · have hmaps : Set.MapsTo (ballChartInv (d := d) x₀ r)
        (euclideanBall x₀ (r / 2)) (smallContrastBall d (1 / 2)) := by
      intro y hy
      refine (ballChart_mem_euclideanBall_iff x₀ hr (ballChartInv x₀ r y)).1 ?_
      rw [ballChart_ballChartInv x₀ hr, show r * (1 / 2 : ℝ) = r / 2 by ring]
      exact hy
    exact continuousOn_const.mul
      (hvcont.comp (continuous_ballChartInv (d := d) x₀ r).continuousOn hmaps)
  · have hpull := (quasiMeasurePreserving_ballChartInv (d := d) x₀ hr).ae hvae
    filter_upwards [hpull] with y hy
    have hy' : vRep (ballChartInv x₀ r y) =
        r⁻¹ * u.toFun (r • ballChartInv x₀ r y + x₀) := by
      simpa using hy
    have hinv : r • ballChartInv x₀ r y + x₀ = y :=
      ballChart_ballChartInv x₀ hr y
    rw [hy', hinv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · exact holderBound_of_ballTransfer x₀ hr hvholder

end SpontaneousStochasticity.Resolvent
