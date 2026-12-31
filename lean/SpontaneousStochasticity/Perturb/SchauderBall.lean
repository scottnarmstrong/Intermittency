module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderSchauderBall
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import Homogenization.Book.Ch01.Theorems.MeanSquareDeviation

/-! # The finite-seminorm estimate on interior balls

Freezing a continuous skew part and dividing by viscosity gives the small
contrast required by the ABK interior estimate at the desired exponent.
-/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Decay
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem perturb_smul_weak {U : Set (Vec d)} {a : CoeffField d}
    {u : H1Function U} {g : Vec d → Vec d} (c : ℝ)
    (hu : IsDivFormWeakSolutionOn a U u g) :
    IsDivFormWeakSolutionOn (fun x => c • a x) U u (fun x => c • g x) := by
  intro φ
  simp only [smul_matVecMul, vecDot_smul_left, integral_const_mul, hu φ, mul_neg]

private theorem perturb_ball_chart_weak (z : Vec d) {r : ℝ} (hr : 0 < r)
    {a : CoeffField d} {u : H1Function (euclideanBall z r)} {g : Vec d → Vec d}
    (hu : IsDivFormWeakSolutionOn a (euclideanBall z r) u g) :
    IsDivFormWeakSolutionOn (ballCoeff a z r) (smallContrastUnitBall d)
      (ballTransfer z hr u) (fun x => g (ballChart z r x)) := by
  intro φ
  let ψ := ballTestTransfer z hr φ
  let F (y : Vec d) := vecDot (matVecMul (a y) (u.grad y)) (φ.toH1Function.grad (ballChartInv z r y))
  let G (y : Vec d) := vecDot (g y) (φ.toH1Function.grad (ballChartInv z r y))
  have hψ := hu ψ
  have hkey : r⁻¹ * (∫ y in euclideanBall z r, F y) =
      -(r⁻¹ * ∫ y in euclideanBall z r, G y) := by
    simpa only [ψ, ballTestTransfer_grad, vecDot_smul_right, integral_const_mul, F, G, ballChartInv]
      using hψ
  have h := mul_left_cancel₀ (inv_ne_zero hr.ne')
    (hkey.trans (neg_mul_eq_mul_neg _ _))
  have hinv (x : Vec d) : ballChartInv z r (ballChart z r x) = x := by
    rw [ballChartInv_apply, ballChart_apply, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hF := setIntegral_comp_ballChart z hr F
  have hG := setIntegral_comp_ballChart z hr G
  have heq : (∫ x in smallContrastUnitBall d, F (ballChart z r x)) =
      -∫ x in smallContrastUnitBall d, G (ballChart z r x) :=
    hF.trans (by rw [h, mul_neg, ← hG]; rfl)
  simpa only [F, G, hinv, ballCoeff, ballTransfer_grad, ← ballChart_apply]
    using heq

private theorem perturb_ball_schauder [NeZero d] (hd : 2 ≤ d) {α : ℝ}
    (hα : α ∈ Ico (1 / 2 : ℝ) 1) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {a : CoeffField d} (ha : Measurable a)
    (hcontrast : CoefficientIdentityDistanceLE (euclideanBall z r) a (smallContrastThreshold d α))
    {u : H1Function (euclideanBall z r)} {g : Vec d → Vec d}
    (hu : IsDivFormWeakSolutionOn a (euclideanBall z r) u g)
    (hg : MemLp (fun x => HilbertVec.ofVec (g x)) ∞ (volume.restrict (euclideanBall z r))) :
    ∃ v : Vec d → ℝ,
      ContinuousOn v (euclideanBall z (r / 2)) ∧
      v =ᵐ[volume.restrict (euclideanBall z (r / 2))] u.toFun ∧
      ∃ L : ℝ, 0 ≤ L ∧ EuclideanHolderBoundOn (euclideanBall z (r / 2)) α L v := by
  let f (x : Vec d) := g (ballChart z r x)
  let a₀ := ballCoeff a z r
  let w := ballTransfer z hr u
  have hunit := perturb_ball_chart_weak z hr hu
  have hw : IsMatrixDivFormWeakSolutionZerothOrderOn a₀ (smallContrastUnitBall d) w 0 f := by
    intro φ
    simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] using hunit φ
  have hgmap : MemLp (fun x => HilbertVec.ofVec (g x)) ∞
      (Measure.map (ballChart z r) (volume.restrict (smallContrastUnitBall d))) := by
    rw [map_ballChart_volume_restrict z hr]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (volume.restrict (smallContrastUnitBall d)) :=
    Book.Ch01.isFiniteMeasure_volumeMeasureOn_euclideanBall 0 1
  have hf : MemVectorLpOn (smallContrastUnitBall d) (schauderSourceExponent d α) f :=
    (hgmap.comp_of_map (measurableEmbedding_ballChart z hr).measurable.aemeasurable).mono_exponent le_top
  obtain ⟨_, v₀, hvcont, hvae, hvbound⟩ :=
    schauder_interior_holder_zerothOrder hd hα (smallContrastThreshold_nonneg d hα.2.le)
      le_rfl (measurable_ballCoeff ha z hr) (coefficientIdentityDistanceLE_ballCoeff z hr hcontrast)
      hw MemLp.zero' hf
  let v (y : Vec d) := r * v₀ (ballChartInv z r y)
  have hmaps : MapsTo (ballChartInv z r) (euclideanBall z (r / 2)) (smallContrastBall d (1 / 2)) := by
    intro y hy
    refine (ballChart_mem_euclideanBall_iff z hr (ballChartInv z r y)).1 ?_
    rw [ballChart_ballChartInv z hr, show r * (1 / 2 : ℝ) = r / 2 by ring]
    exact hy
  refine ⟨v, continuousOn_const.mul
    (hvcont.comp (continuous_ballChartInv z r).continuousOn hmaps), ?_, ?_⟩
  · have hpull := (quasiMeasurePreserving_ballChartInv (d := d) z hr).ae hvae
    apply ae_restrict_of_ae_restrict_of_subset
      (euclideanBall_subset_euclideanBall (by positivity) (half_lt_self hr))
    filter_upwards [hpull] with y hy
    have hy' : v₀ (ballChartInv z r y) = r⁻¹ * u.toFun (ballChart z r (ballChartInv z r y)) := by
      simpa only [w, ballTransfer_toFun, ballChart] using hy
    change r * v₀ (ballChartInv z r y) = u.toFun y
    rw [hy', ballChart_ballChartInv z hr, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · have hb := holderBound_of_ballTransfer z hr hvbound
    exact ⟨max 0 _, le_max_left _ _, fun x hx y hy => (hb x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (euclideanNorm_nonneg _) _))⟩

/-- At every interior point the weak solution has a continuous representative
with finite Hölder seminorm on a smaller ball. Continuity of the skew
coefficient suffices for the freezing argument. -/
theorem perturb_local_schauder [NeZero d] (hd : 2 ≤ d) {α nu : ℝ}
    (hα : α ∈ Ico (1 / 2 : ℝ) 1) (hν : 0 < nu)
    {U : Set (Vec d)} (hU : IsOpen U) {b : CoeffField d}
    (hb : Measurable b) (hbc : ContinuousOn b U) (hskew : ∀ x, matTranspose (b x) = -b x)
    {u : H1Function U} {g : Vec d → Vec d}
    (hg : MemLp (fun x => HilbertVec.ofVec (g x)) ∞ (volume.restrict U))
    (hu : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b x) U u g)
    {z : Vec d} (hz : z ∈ U) :
    ∃ r > 0, euclideanBall z r ⊆ U ∧ ∃ v : Vec d → ℝ,
      ContinuousOn v (euclideanBall z r) ∧ v =ᵐ[volume.restrict (euclideanBall z r)] u.toFun ∧
      ∃ L : ℝ, 0 ≤ L ∧ EuclideanHolderBoundOn (euclideanBall z r) α L v := by
  let a (x : Vec d) := nu • (1 : Mat d) + b x
  have hac : ContinuousOn (fun x => a x - nu • (1 : Mat d)) U := by
    simpa only [a, add_sub_cancel_left] using hbc
  have has (x : Vec d) : symmPart (a x) = nu • (1 : Mat d) :=
    symmPart_scalar_add_skew rfl (hskew x)
  have hK : 0 < smallContrastThreshold d α := by
    unfold smallContrastThreshold
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr hα.2)
  obtain ⟨r, hr, hR, hcontrast, _⟩ :=
    exists_ball_coefficientIdentityDistanceLE_normalizedFrozenCoeff hU hν has hac hz hK
  let w := u.restrict (isOpen_euclideanBall z r) hR
  let f (x : Vec d) := nu⁻¹ • g x
  have hw := isDivFormWeakSolutionOn_restrict (isOpen_euclideanBall z r) hR hu
  have hshift : matTranspose (a z - nu • (1 : Mat d)) = -(a z - nu • (1 : Mat d)) := by
    simpa only [a, add_sub_cancel_left] using hskew z
  have hweak : IsDivFormWeakSolutionOn (normalizedFrozenCoeff nu a z) (euclideanBall z r) w f :=
    perturb_smul_weak nu⁻¹ ((isDivFormWeakSolutionOn_sub_const_of_skew_iff hshift).2 hw)
  have ha : Measurable a := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    change Measurable (fun x => (nu • (1 : Mat d)) i j + b x i j)
    exact measurable_const.add (measurable_pi_iff.mp
      (measurable_pi_iff.mp hb i) j)
  have hm : Measurable (normalizedFrozenCoeff nu a z) := measurable_normalizedFrozenCoeff ha z
  have hf : MemLp (fun x => HilbertVec.ofVec (f x)) ∞ (volume.restrict (euclideanBall z r)) := by
    have he (x : Vec d) : HilbertVec.ofVec (f x) = nu⁻¹ • HilbertVec.ofVec (g x) :=
      (HilbertVec.ofVecL d).map_smul nu⁻¹ (g x)
    simp_rw [he]
    change MemLp (nu⁻¹ • (fun x => HilbertVec.ofVec (g x))) ∞ (volume.restrict (euclideanBall z r))
    exact (hg.mono_measure (Measure.restrict_mono hR le_rfl)).const_smul nu⁻¹
  have ⟨v, hvc, hva, hv⟩ := perturb_ball_schauder hd hα z hr hm hcontrast hweak hf
  exact ⟨r / 2, half_pos hr, (euclideanBall_subset_euclideanBall
    (half_pos hr).le (half_lt_self hr)).trans hR, v, hvc, hva, hv⟩

end SpontaneousStochasticity.Perturb
