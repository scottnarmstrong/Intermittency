module

public import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLp
public import Homogenization.Sobolev.Fractional.EuclideanWspNegativeLocalization
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLpDuality
import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDensity
import Homogenization.Sobolev.Fractional.EuclideanWspSmoothMembership
import Mathlib.Analysis.MeanInequalitiesPow
import Homogenization.Sobolev.Fractional.ShellGeometry

/-!
# The negative fractional norm and non-smooth test fields

The norm `‖G‖_{W^{-s,p}(Q)}` is defined with smooth test fields. By density it controls the pairing
with every test field in `W^{s,q}(Q) ∩ L²(Q)`, `1/p + 1/q = 1`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.CubeCalderonZygmund.INTERNAL
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

private theorem toReal_pos' (q : FiniteLpExponent) : 0 < q.exponent.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans q.one_lt).ne' q.lt_top.ne

private theorem one_le_toReal' (q : FiniteLpExponent) : 1 ≤ q.exponent.toReal := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono q.lt_top.ne q.one_lt.le

private theorem scaleWeight_rpow_inv (Q : TriadicCube d) (s : FractionalOrder)
    (q : FiniteLpExponent) :
    cubeEuclideanWspScalePowerWeight Q s q ^ q.exponent.toReal⁻¹ =
      ENNReal.ofReal (cubeScaleFactor Q ^ (-s.1)) := by
  rw [cubeEuclideanWspScalePowerWeight, ← ENNReal.rpow_mul, mul_assoc,
    mul_inv_cancel₀ (toReal_pos' q).ne', mul_one,
    ENNReal.ofReal_rpow_of_pos (Gagliardo.cubeScaleFactor_pos' Q)]

private theorem normalizedNorm_eq (Q : TriadicCube d) (q : ℝ≥0∞) {F : Vec d → Vec d}
    (hF : AEStronglyMeasurable (fun x ↦ HilbertVec.ofVec (F x)) (normalizedCubeMeasure Q)) :
    (cubeBoundedMeasurableDomain Q).normalizedEuclideanLpENorm q F =
      eLpNorm (fun x ↦ HilbertVec.ofVec (F x)) q (normalizedCubeMeasure Q) := by
  simp only [BoundedMeasurableDomain.normalizedEuclideanLpENorm,
    BoundedMeasurableDomain.normalizedLpENorm,
    cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure,
    euclideanNorm_eq_norm_ofVec, eLpNorm_norm _ hF]

/-- The full norm is at most the sum of its two parts. -/
theorem cubeEuclideanWspFullENorm_le (Q : TriadicCube d) (s : FractionalOrder)
    (q : FiniteLpExponent) {F : Vec d → Vec d}
    (hF : AEStronglyMeasurable (fun x ↦ HilbertVec.ofVec (F x)) (normalizedCubeMeasure Q)) :
    cubeEuclideanWspFullENorm Q s q F ≤
      ENNReal.ofReal (cubeScaleFactor Q ^ (-s.1)) *
          eLpNorm (fun x ↦ HilbertVec.ofVec (F x)) q.exponent (normalizedCubeMeasure Q) +
        cubeEuclideanWspESeminorm Q s q F := by
  have hq := toReal_pos' q
  rw [cubeEuclideanWspFullENorm, normalizedNorm_eq Q _ hF]
  refine (ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hq.le)).trans_eq (ENNReal.rpow_rpow_inv hq.ne' _)
  refine le_trans (le_of_eq ?_) (ENNReal.add_rpow_le_rpow_add _ _ (one_le_toReal' q))
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← scaleWeight_rpow_inv Q s q,
    ENNReal.rpow_inv_rpow hq.ne']

private theorem parts_le_fullENorm (Q : TriadicCube d) (s : FractionalOrder)
    (q : FiniteLpExponent) {F : Vec d → Vec d}
    (hF : AEStronglyMeasurable (fun x ↦ HilbertVec.ofVec (F x)) (normalizedCubeMeasure Q)) :
    ENNReal.ofReal (cubeScaleFactor Q ^ (-s.1)) *
          eLpNorm (fun x ↦ HilbertVec.ofVec (F x)) q.exponent (normalizedCubeMeasure Q) ≤
        cubeEuclideanWspFullENorm Q s q F ∧
      cubeEuclideanWspESeminorm Q s q F ≤ cubeEuclideanWspFullENorm Q s q F := by
  have hq := toReal_pos' q
  rw [cubeEuclideanWspFullENorm, normalizedNorm_eq Q _ hF]
  constructor
  · rw [ENNReal.le_rpow_inv_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← scaleWeight_rpow_inv Q s q, ENNReal.rpow_inv_rpow hq.ne']
    exact le_self_add
  · rw [ENNReal.le_rpow_inv_iff hq]
    exact le_add_self

/-- The pairing of `G` with a field in `W^{s,q}(Q) ∩ L²(Q)` is at most the product of the norm of
`G` in `W^{-s,p}(Q)` and the norm of the field. -/
theorem ofReal_abs_integral_vecDot_le_smoothDual (Q : TriadicCube d) (s : FractionalOrder)
    (p : FiniteLpExponent) (G : CubeEuclideanLpField Q FiniteLpExponent.two)
    (hG : cubeEuclideanNegativeWspSmoothDualENorm Q s p G ≠ ∞)
    (W : CubeEuclideanWspL2Field Q s p.conjugate) :
    ENNReal.ofReal |∫ x, vecDot (G.toField x) (W.toField x) ∂normalizedCubeMeasure Q| ≤
      cubeEuclideanNegativeWspSmoothDualENorm Q s p G *
        (ENNReal.ofReal (cubeScaleFactor Q ^ (-s.1)) *
            eLpNorm (fun x ↦ HilbertVec.ofVec (W.toField x)) p.conjugate.exponent
              (normalizedCubeMeasure Q) +
          cubeEuclideanWspESeminorm Q s p.conjugate W.toField) := by
  set μ := normalizedCubeMeasure Q
  set D := cubeEuclideanNegativeWspSmoothDualENorm Q s p G
  set g := eLpNorm (fun x ↦ HilbertVec.ofVec (G.toField x)) 2 μ
  have hg : g ≠ ∞ := G.euclideanMemLp.eLpNorm_ne_top
  have hG2 : MemLp (fun x ↦ HilbertVec.ofVec (G.toField x)) 2 μ := G.euclideanMemLp
  have hq1 : 1 ≤ p.conjugate.exponent := p.conjugate.one_lt.le
  set S := ENNReal.ofReal (cubeScaleFactor Q ^ (-s.1)) *
    eLpNorm (fun x ↦ HilbertVec.ofVec (W.toField x)) p.conjugate.exponent μ +
      cubeEuclideanWspESeminorm Q s p.conjugate W.toField with hS
  have hWm := W.euclideanMemLp.aestronglyMeasurable
  have key : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ →
      ENNReal.ofReal |∫ x, vecDot (G.toField x) (W.toField x) ∂μ| ≤ D * S + (g + D * 2) * ε := by
    intro ε hε hεtop
    obtain ⟨h, h1, h2⟩ := exists_cubeEuclideanWspSmoothTest_fullENorm_and_l2_sub_lt W hε
    have hh2 : MemLp (fun x ↦ HilbertVec.ofVec (h.toField x)) 2 μ := h.euclideanMemLp_two
    have hhm := hh2.aestronglyMeasurable
    have hdm : AEStronglyMeasurable
        (fun x ↦ HilbertVec.ofVec (h.toField x - W.toField x)) μ := hhm.sub hWm
    have hd2 : MemLp (fun x ↦ HilbertVec.ofVec (h.toField x - W.toField x)) 2 μ :=
      hh2.sub W.euclideanMemL2
    obtain ⟨h3, h4⟩ := parts_le_fullENorm Q s p.conjugate hdm
    have hkh := (h.memCubeEuclideanWsp).aestronglyMeasurable
    have hkW := W.euclideanMemWsp.aestronglyMeasurable
    have hker : ∀ F F' : Vec d → Vec d, cubeEuclideanWspKernel s p.conjugate (fun x ↦ F x - F' x) =
        cubeEuclideanWspKernel s p.conjugate F - cubeEuclideanWspKernel s p.conjugate F' := by
      intro F F'
      funext z
      simp only [Pi.sub_apply, cubeEuclideanWspKernel_apply, ← smul_sub]
      refine congrArg _ ?_
      change HilbertVec.ofVec _ = HilbertVec.ofVec (_ - _)
      exact congrArg _ (sub_sub_sub_comm _ _ _ _)
    -- the norm of the smooth field
    have hfull : cubeEuclideanWspFullENorm Q s p.conjugate h.toField ≤ S + 2 * ε := by
      refine (cubeEuclideanWspFullENorm_le Q s p.conjugate hhm).trans ?_
      have h5 : eLpNorm (fun x ↦ HilbertVec.ofVec (h.toField x)) p.conjugate.exponent μ ≤
          eLpNorm (fun x ↦ HilbertVec.ofVec (W.toField x)) p.conjugate.exponent μ +
            eLpNorm (fun x ↦ HilbertVec.ofVec (h.toField x - W.toField x))
              p.conjugate.exponent μ := by
        refine le_trans (le_of_eq ?_) (eLpNorm_add_le hq1)
        refine congrArg (fun f ↦ eLpNorm f _ _) (funext fun x ↦ ?_)
        change HilbertVec.ofVec _ = HilbertVec.ofVec (W.toField x + (h.toField x - W.toField x))
        rw [add_sub_cancel]
      have h6 : cubeEuclideanWspESeminorm Q s p.conjugate h.toField ≤
          cubeEuclideanWspESeminorm Q s p.conjugate W.toField +
            cubeEuclideanWspESeminorm Q s p.conjugate (fun x ↦ h.toField x - W.toField x) := by
        simp only [cubeEuclideanWspESeminorm]
        rw [hker]
        refine le_trans (le_of_eq ?_) (eLpNorm_add_le hq1)
        rw [add_sub_cancel]
      calc _ ≤ ENNReal.ofReal (cubeScaleFactor Q ^ (-s.1)) *
              (eLpNorm (fun x ↦ HilbertVec.ofVec (W.toField x)) p.conjugate.exponent μ +
                eLpNorm (fun x ↦ HilbertVec.ofVec (h.toField x - W.toField x))
                  p.conjugate.exponent μ) +
            (cubeEuclideanWspESeminorm Q s p.conjugate W.toField +
              cubeEuclideanWspESeminorm Q s p.conjugate (fun x ↦ h.toField x - W.toField x)) := by
            gcongr
        _ = S + (ENNReal.ofReal (cubeScaleFactor Q ^ (-s.1)) *
              eLpNorm (fun x ↦ HilbertVec.ofVec (h.toField x - W.toField x))
                p.conjugate.exponent μ +
                cubeEuclideanWspESeminorm Q s p.conjugate (fun x ↦ h.toField x - W.toField x)) := by
            rw [hS]
            ring
        _ ≤ S + (ε + ε) := by
            gcongr
            · exact h3.trans h1.le
            · exact h4.trans h1.le
        _ = S + 2 * ε := by rw [two_mul]
    have hStop : S ≠ ∞ := ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top W.euclideanMemLp.eLpNorm_ne_top,
        W.euclideanMemWsp.eSeminorm_lt_top.ne⟩
    have hfin : cubeEuclideanWspFullENorm Q s p.conjugate h.toField < ∞ :=
      hfull.trans_lt (ENNReal.add_lt_top.2 ⟨hStop.lt_top,
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top hεtop.lt_top⟩)
    have h7 := negativeLocalization_pairing_le_dual_mul_full Q s p G h hfin
    -- the error of the approximation
    have hle1 : eLpNorm (fun x ↦ vecDot (G.toField x) (h.toField x - W.toField x)) 1 μ ≤ g * ε :=
      (eLpNorm_vecDot_le_mul (p := 2) (r := 2) hG2 hd2).trans (mul_le_mul_right h2.le _)
    have hi1 : Integrable (fun x ↦ vecDot (G.toField x) (h.toField x - W.toField x)) μ :=
      memLp_one_iff_integrable.1 (hle1.trans_lt (ENNReal.mul_lt_top hg.lt_top hεtop.lt_top))
    have hi2 : Integrable (fun x ↦ vecDot (G.toField x) (h.toField x)) μ :=
      cubeEuclideanNormalizedSmoothPairing_integrable G h
    have hsplit : ∫ x, vecDot (G.toField x) (W.toField x) ∂μ =
        ∫ x, vecDot (G.toField x) (h.toField x) ∂μ -
          ∫ x, vecDot (G.toField x) (h.toField x - W.toField x) ∂μ := by
      rw [← integral_sub hi2 hi1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have h8 : ENNReal.ofReal |∫ x, vecDot (G.toField x) (h.toField x - W.toField x) ∂μ| ≤
        g * ε := by
      rw [← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rwa [← eLpNorm_one_eq_lintegral_enorm hi1.aestronglyMeasurable]
    calc ENNReal.ofReal |∫ x, vecDot (G.toField x) (W.toField x) ∂μ|
        ≤ ENNReal.ofReal |∫ x, vecDot (G.toField x) (h.toField x) ∂μ| +
            ENNReal.ofReal |∫ x, vecDot (G.toField x) (h.toField x - W.toField x) ∂μ| := by
          rw [hsplit, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
      _ ≤ D * (S + 2 * ε) + g * ε := add_le_add (h7.trans (mul_le_mul_right hfull _)) h8
      _ = D * S + (g + D * 2) * ε := by ring
  have hlim : Filter.Tendsto (fun n : ℕ ↦ D * S + (g + D * 2) * (n : ℝ≥0∞)⁻¹) Filter.atTop
      (nhds (D * S + (g + D * 2) * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.add_ne_top.2 ⟨hg, ENNReal.mul_ne_top hG ENNReal.ofNat_ne_top⟩)))
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  exact key _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hn.ne'))

end AnomalousScaling
