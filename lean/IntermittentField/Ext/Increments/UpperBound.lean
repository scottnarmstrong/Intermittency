module

public import IntermittentField.Frozen.Defs.incrementMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import MatrixChaos.Frozen.Defs.frobNorm
import AnomalousScaling.TwoLevel.WindowAB.CubicMaximum
import IntermittentField.Ext.IncUpper.Increment
import IntermittentField.Corollaries.Wedge.CellAvg
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Second.Pass2.Integrate
import MatrixChaos.Noise.Moments2.Products
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! From the face-gradient series to the uniform annealed increment estimate. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- Countable Minkowski applied to Lemma 11.6 with a common Frobenius majorant for the directions. -/
theorem inc_lintegral_directionSup_le (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 2 ≤ p) (K : ℝ) (hK : 0 < K) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d)
      (_hlin : ∀ᵐ ω ∂M.P.toMeasure, ∀ e : Vec d, inviscidSolution 0 e ω =
        fun x ↦ ∑ i, e i * inviscidSolution 0 (Pi.single i 1) ω x)
      (e' : Vec d) (N : ℤ) (hN : 4 ≤ N) (r : ℝ)
      (_hrlo : (3 : ℝ) ^ (-N - 1) ≤ r) (_hrhi : r < (3 : ℝ) ^ (-N))
      (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))),
      let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      let F (ω : ℤ → ShellField d) := ⨆ (e : Sph) (v : Sph),
        ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp) e (radialDisplacement r hr v) ω)
      let B (s : ℕ) (ω : ℤ → ShellField d) := cellAvg (cellIndex d (-N - s) (-1)) fun y ↦
        MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-N - s) y) (-N - s) ω) ^ p
      let S := inviscidStructureFn M e' p N (by omega)
      AEMeasurable F M.P.toMeasure → (∀ s, AEMeasurable (B s) M.P.toMeasure) →
      (∀ s, (∫⁻ ω, ENNReal.ofReal (B s ω) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (K * (3 : ℝ) ^ (p / 2 * (s : ℝ))) * S) →
      (∫⁻ ω, F ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * r ^ p) * S := by
  classical
  let : NeZero d := ⟨by omega⟩
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  set q := 1 / p with hqdef
  have hq : 0 < q := one_div_pos.2 hp0
  have hqp : q * p = 1 := one_div_mul_cancel hp0.ne'
  obtain ⟨D, hD, HD⟩ := increment_le_faceGrad_lib d hd
  let ρ := (3 : ℝ) ^ (-(1 / 2 : ℝ))
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let a (s : ℕ) : ℝ := ((s : ℝ) + 1) * ρ ^ s
  have ha (s : ℕ) : 0 ≤ a s := by dsimp [a]; positivity
  have hsa : Summable a := by
    exact (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hρ0.le])).add
      (summable_geometric_of_lt_one hρ0.le hρ1) |>.congr (fun s ↦ by simp [a, add_mul])
  let A := ∑' s : ℕ, a s
  have hA : 0 < A := by
    calc 0 < a 0 := by simp [a]
      _ ≤ A := hsa.le_tsum 0 fun s _ ↦ ha s
  refine ⟨(D * (K ^ q * A)) ^ p, by positivity, ?_⟩
  intro M hlin e' N hN r hrlo hrhi hr Sph F B S hF hB hBS
  let μ := M.P.toMeasure
  let w (s : ℕ) := ((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ))
  have hw (s : ℕ) : 0 ≤ w s := by dsimp [w]; positivity
  let H (s : ℕ) (ω : ℤ → ShellField d) := ENNReal.ofReal (w s) * ENNReal.ofReal (B s ω) ^ q
  have hH (s : ℕ) : AEMeasurable (H s) μ := ((hB s).ennreal_ofReal.pow_const _).const_mul _
  have hB0 (s : ℕ) (ω : ℤ → ShellField d) : 0 ≤ B s ω := by
    exact Corollaries.Wedge.wedge_cellAvg_nonneg fun _ ↦ Real.rpow_nonneg (MatrixChaos.frobNorm_nonneg _) _
  have hpt : ∀ᵐ ω ∂μ, F ω ^ q ≤ ENNReal.ofReal (D * r) * ∑' s, H s ω := by
    filter_upwards [hlin] with ω hl
    rw [← ENNReal.orderIsoRpow_apply q hq, (ENNReal.orderIsoRpow q hq).map_iSup]
    refine iSup_le fun e ↦ ?_
    rw [(ENNReal.orderIsoRpow q hq).map_iSup]
    refine iSup_le fun v ↦ ?_
    let u := inviscidSolution 0 (WithLp.ofLp e.val) ω
    have hu := continuous_inviscidSolution 0 (WithLp.ofLp e.val) ω
    have hz : WithLp.ofLp (radialDisplacement r hr v).val = r • WithLp.ofLp v.val := rfl
    have hX0 : 0 ≤ volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r • WithLp.ofLp v.val) - u x| ^ p) :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    change ENNReal.ofReal (inviscidIncrement hd p hp0 e (radialDisplacement r hr v) ω) ^ q ≤ _
    rw [inviscidIncrement, hz]
    change ENNReal.ofReal (volumeAverage (cube 0 (-2)) (fun x ↦
      |u (x + r • WithLp.ofLp v.val) - u x| ^ p)) ^ q ≤ _
    rw [ENNReal.ofReal_rpow_of_nonneg hX0 hq.le]
    refine (HD u hu.continuousOn N hN r hrlo hrhi _ (extwo_vecNorm_sphere v) p hp).trans ?_
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun s ↦ ?_) _
    unfold H
    rw [ENNReal.ofReal_rpow_of_nonneg (hB0 s ω) hq.le, ← ENNReal.ofReal_mul (hw s)]
    apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hw s))
    apply Real.rpow_le_rpow (Corollaries.Wedge.wedge_cellAvg_nonneg
      fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) _ hq.le
    refine gndesc_cellAvg_mono (finite_cellIndex d _ _) fun y ↦ ?_
    rw [exosc_faceGrad_inviscid _ (hl _) _ _]
    apply Real.rpow_le_rpow (vecNorm_nonneg _) _ hp0.le
    have hh := exconv_vecNorm_transpose_le_frobNorm
      (matTranspose (inviscidCellMatrix 0 (latticePt (-N - s) y) (-N - s) ω)) (extwo_vecNorm_sphere e)
    simpa only [matTranspose, Matrix.transpose_transpose, MatrixChaos.Noise.noise_frobNorm_transpose] using hh
  let P := ENNReal.ofReal p
  have hP : 1 ≤ P := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have heLp (f : (ℤ → ShellField d) → ℝ≥0∞) (hf : AEMeasurable f μ) :
      eLpNorm f P μ = (∫⁻ ω, f ω ^ p ∂μ) ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    rfl
  have hHnorm (s : ℕ) : eLpNorm (H s) P μ =
      ENNReal.ofReal (w s) * (∫⁻ ω, ENNReal.ofReal (B s ω) ∂μ) ^ q := by
    rw [heLp _ (hH s)]
    simp only [H, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, hqp, ENNReal.rpow_one]
    rw [lintegral_const_mul'' _ (hB s).ennreal_ofReal, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, mul_comm p q, hqp, ENNReal.rpow_one]
  let Hm (s : ℕ) := (hH s).mk (H s)
  have hHm : ∀ᵐ ω ∂μ, ∀ s, H s ω = Hm s ω := ae_all_iff.2 fun s ↦ (hH s).ae_eq_mk
  have hsum : eLpNorm (fun ω ↦ ∑' s, H s ω) P μ ≤ ∑' s, eLpNorm (H s) P μ := by
    rw [eLpNorm_congr_ae (hHm.mono fun ω h ↦ tsum_congr h)]
    refine (TwoLevel.windowAB_eLpNorm_tsum_le (fun s ↦ (hH s).measurable_mk) hP ENNReal.ofReal_ne_top).trans_eq ?_
    exact tsum_congr fun s ↦ eLpNorm_congr_ae (hH s).ae_eq_mk.symm
  have hseries : (∑' s, eLpNorm (H s) P μ) ≤ ENNReal.ofReal (K ^ q * A) * S ^ q := by
    have hmajor (s : ℕ) : eLpNorm (H s) P μ ≤
        ENNReal.ofReal (a s) * (ENNReal.ofReal (K ^ q) * S ^ q) := by
      rw [hHnorm]
      refine (mul_le_mul_right (ENNReal.rpow_le_rpow (hBS s) hq.le) _).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _)) hq.le,
        Real.mul_rpow hK.le (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul (by norm_num),
        show p / 2 * (s : ℝ) * q = (s : ℝ) / 2 by rw [hqdef]; field_simp,
        ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)]
      have hwₐ : w s * (3 : ℝ) ^ ((s : ℝ) / 2) = a s := by
        dsimp [a, w, ρ]
        rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2
        ring
      rw [← hwₐ, ENNReal.ofReal_mul (hw s)]
      ac_rfl
    refine (ENNReal.tsum_le_tsum hmajor).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg ha hsa,
      ← mul_assoc, ← ENNReal.ofReal_mul hA.le, mul_comm A]
  have hnorm : (∫⁻ ω, F ω ∂μ) ^ q ≤ ENNReal.ofReal (D * (K ^ q * A) * r) * S ^ q := by
    have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (D * r) * ∑' s, H s ω) μ :=
      ((Measurable.tsum (fun s ↦ (hH s).measurable_mk)).aemeasurable.congr
        (hHm.mono fun ω h ↦ (tsum_congr h).symm)).const_mul _
    calc
      _ = eLpNorm (fun ω ↦ F ω ^ q) P μ := by
        rw [heLp _ (hF.pow_const _)]
        simp only [← ENNReal.rpow_mul, hqp, ENNReal.rpow_one]
      _ ≤ eLpNorm (fun ω ↦ ENNReal.ofReal (D * r) * ∑' s, H s ω) P μ :=
        eLpNorm_mono_enorm_ae (hF.pow_const _).aestronglyMeasurable (hpt.mono fun ω h ↦ by
          simpa only [enorm_eq_self] using h)
      _ ≤ ENNReal.ofReal (D * r) * eLpNorm (fun ω ↦ ∑' s, H s ω) P μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' P hm.aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by simp only [enorm_eq_self]; rfl)
      _ ≤ ENNReal.ofReal (D * r) * (ENNReal.ofReal (K ^ q * A) * S ^ q) :=
        mul_le_mul_right (hsum.trans hseries) _
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hD.le hr.1.le), mul_right_comm D r]
  have H := ENNReal.rpow_le_rpow hnorm hp0.le
  rwa [← ENNReal.rpow_mul, hqp, ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ← ENNReal.rpow_mul, hqp, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) hr.1.le) hp0.le,
    Real.mul_rpow (by positivity) hr.1.le] at H

end IntermittentField
