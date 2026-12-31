module

public import SpontaneousStochasticity.Energy.GoodCaccioppoli
public import SpontaneousStochasticity.Energy.GoodRadial
public import SpontaneousStochasticity.Energy.MollifiedReadout
import SpontaneousStochasticity.Energy.ParentEnergy
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The good-cell lower estimate at the cutoff scale -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch02 MeasureTheory FractionalNecas Radial
open Algsuperdiff.Section4.Support Interfaces.Compare Interfaces.Energygood
open Interfaces.Blocksetup Interfaces.Energy
open scoped ENNReal Convolution Matrix.Norms.Elementwise

private theorem energy_good_centered_coeff {d : ℕ} (ν : {v : ℝ // 0 < v})
    (m k : ℤ) (ω : ShellSequence d) (adjoint : Bool) (x : Vec d) :
    let κ := blockLocalSkew m ω
    let a := blockCenteredCoeffFamily ν 0 κ.1 κ.2 adjoint
    (a.coeffOn (originCube d k)).toCoeffField x =
      comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ.1 x) := by
  intro κ a
  cases adjoint
  · change ν.1 • (1 : Mat d) + κ.1 (x + 0) = ν.1 • 1 + κ.1 x
    rw [add_zero]
  · change ν.1 • (1 : Mat d) + (κ.1 (x + 0)).transpose =
      (ν.1 • (1 : Mat d) + κ.1 x).transpose
    rw [add_zero, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]

private theorem energy_good_symmPart {d : ℕ} (ν : ℝ) (K : Mat d)
    (hK : K.transpose = -K) (adjoint : Bool) :
    symmPart (comparisonOrient adjoint (ν • (1 : Mat d) + K)) = scalarMatrix ν := by
  have he (B : Mat d) (hB : B.transpose = -B) : symmPart (ν • (1 : Mat d) + B) = scalarMatrix ν := by
    rw [symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, hB]
    rw [show ν • (1 : Mat d) + B + (ν • 1 + -B) = (2 * ν) • (1 : Mat d) by
      rw [mul_smul, two_smul]
      abel, smul_smul, ← mul_assoc]
    simp [scalarMatrix]
  cases adjoint
  · exact he K hK
  · change symmPart (ν • (1 : Mat d) + K).transpose = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hK]
    exact he (-K) (by rw [Matrix.transpose_neg, hK])

/-- The order-(3/16) Caccioppoli estimate and the buffered radial
oscillation readout imply the good-event lower comparison in :243–248. -/
theorem block_good_lower_spatial (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hmass : ∫ x, ζ x = 1)
    (T L : ℝ) (hT : 0 < T) (hL : 0 ≤ L) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ}
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ)
      (ω : OmegaReg d γ) (adjoint : Bool),
      let σ : ℝ := effectiveDiffusivity P hP m ν
      let B := Blocks.normalizedUpperBlock P hP ν m h h0 ω.1
      let A := fun x => comparisonOrient adjoint
        (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x)
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 2))
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
      let κ := blockLocalSkew m ω.1
      let a := blockCenteredCoeffFamily ν 0 κ.1 κ.2 adjoint
      ∀ (v : H1Function V) (w : H1Function U),
      v.toFun = w.toFun → v.grad = w.grad →
      ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      let D := blockNormalizedEnergy ν σ U w.grad
      (∀ x ∈ U, (blockLocalSkew m ω.1).1 x = Blocks.retainedShellSum m ∅ ∅ ω.1 x) →
      blockLocalDefect ν σ m (m + 3) adjoint ω.1 ≤ 2 * η →
      σ⁻¹ * LambdaSq (originCube d (m + 2)) (1 / 32) (.finite 2) a +
        σ * (lambdaSq (originCube d (m + 2)) (1 / 32) (.finite 2) a)⁻¹ ≤ T →
      ContDiff ℝ 1 B →
      let g₂ := blockLocalLoad σ (m + 2) adjoint B v.toFun
      let g₃ := blockLocalLoad σ (m + 3) adjoint B w.toFun
      IsDivFormWeakSolutionOn A V v g₂ → IsDivFormWeakSolutionOn A U w g₃ →
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * ((m + 2 : ℤ) : ℝ))) *
        blockFractionalSeminorm 0 (m + 2) g₂ ≤ ENNReal.ofReal (L * η * D) →
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * ((m + 3 : ℤ) : ℝ))) *
        blockFractionalSeminorm 0 (m + 3) g₃ ≤ ENNReal.ofReal (L * η * D) →
      let G := fun x => ∫ y, radialMollifier ζ m (x - y) • HilbertVec.ofVec (w.grad y)
      MemLp G 2 (necasCubeMeasure 0 ((3 : ℝ) ^ (m + 2))) →
      blockNormalizedEnergy ν σ Q w.grad ≤
        C * (normalizedL2On V (fun x => ‖G x‖) + η * D) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cr, hCr, Hr⟩ := block_good_radial_readouts d hd ζ hζ hcs hnn hrad hs hmass
  obtain ⟨Cc, hCc, Hc⟩ := block_good_caccioppoli (d := d)
  let K := (3 : ℝ) ^ (3 * (d : ℝ) / 2)
  let C := (Cc * T ^ (9 / 5 : ℝ)) * (1 + Cr.toReal * (1 + (2 * K + 5 * L)) + L)
  have hC : 0 < C := by dsimp only [C, K]; positivity
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν m h h0 ω adjoint σ B A Q V U κ a v w hvu hvg η hη hη₁ D
    he hdef hell hB g₂ g₃ hv hw hg₂ hg₃ G hG
  let r := (3 : ℝ) ^ (m + 2)
  let μ := necasCubeMeasure (0 : Vec d) r
  have hr : 0 < r := by dsimp only [r]; positivity
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hsub : V ⊆ U := by
    change openCube (0 : Vec d) _ ⊆ openCube 0 _
    rw [Classical.openCube_eq_supBall 0 (by positivity), Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  let a₂ := (a.coeffOn (originCube d (m + 2))).toCoeffField
  have ha (x : Vec d) (hx : x ∈ V) : a₂ x = A x := by
    rw [show a₂ x = comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ.1 x) from
      energy_good_centered_coeff ν m (m + 2) ω.1 adjoint x, he x (hsub hx)]
  have hsA : ∀ᵐ y ∂volume.restrict Q, symmPart (a₂ y) = scalarMatrix ν.1 :=
    ae_of_all _ fun y => by
      change symmPart ((a.coeffOn (originCube d (m + 2))).toCoeffField y) = _
      rw [energy_good_centered_coeff ν m (m + 2) ω.1 adjoint y]
      exact energy_good_symmPart ν.1 _ (κ.2 y) adjoint
  have hv' : IsDivFormWeakSolutionOn a₂ V v g₂ := by
    intro φ
    refine (integral_congr_ae ?_).trans (hv φ)
    have hV : MeasurableSet V := by
      change MeasurableSet (openCube (0 : Vec d) r)
      rw [Classical.openCube_eq_supBall 0 hr]
      exact Metric.isOpen_ball.measurableSet
    exact ae_restrict_of_forall_mem hV fun x hx => by dsimp only; rw [ha x hx]
  have hSmall : 0 ≤ σ * (lambdaSq (originCube d (m + 2)) (1 / 32) (.finite 2) a)⁻¹ :=
    mul_nonneg hσ.le (inv_nonneg.mpr (lambdaSq_finite_pos _ _ (by norm_num) (by norm_num)).le)
  have hLarge : 0 ≤ σ⁻¹ * LambdaSq (originCube d (m + 2)) (1 / 32) (.finite 2) a :=
    mul_nonneg (inv_nonneg.mpr hσ.le) (LambdaSq_finite_pos _ _ (by norm_num) (by norm_num)).le
  have hUell : LambdaSq (originCube d (m + 2)) (1 / 32) (.finite 2) a / σ ≤ T := by
    rw [div_eq_mul_inv, mul_comm]
    exact (le_add_of_nonneg_right hSmall).trans hell
  have hLell : σ / lambdaSq (originCube d (m + 2)) (1 / 32) (.finite 2) a ≤ T := by
    rw [div_eq_mul_inv]
    exact (le_add_of_nonneg_left hLarge).trans hell
  obtain ⟨_, h₂, hf₂, hn₂⟩ := block_local_load_memLp (m + 2) v hσ hB adjoint hg₂
  have hW := radial_physical_load_centered (0 : Vec d) (m + 2) ⟨3 / 8, by norm_num, by norm_num⟩ h₂ hf₂
  simp only [add_zero] at hW
  have hc := Hc m a ν.1 σ T ν.2.le hσ hT hUell hLell hsA v g₂ hW hv'
  have hg₂r : σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * ((m + 2 : ℤ) : ℝ)) *
      (blockFractionalSeminorm 0 (m + 2) g₂).toReal ≤ L * η * D := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₂
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hh
  have hg₂r' : σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * ((m + 2 : ℤ) : ℝ)) *
      (cubeEuclideanWspESeminorm (originCube d (m + 2)) ⟨3 / 8, by norm_num, by norm_num⟩
        FiniteLpExponent.two g₂).toReal ≤ L * η * D := by
    simpa only [blockFractionalSeminorm, add_zero] using hg₂r
  have hwenergy : blockNormalizedEnergy ν σ U w.grad ≤ K * D :=
    le_mul_of_one_le_left hD (Real.one_le_rpow (by norm_num) (by positivity))
  obtain ⟨_, hradio⟩ := Hr P hP hγ ω ν m h h0 (m + 3) adjoint w hη.le hη₁ hK hL hD
    he hdef hB hwenergy hw hg₃
  let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator w.toFun
  have hgrad : (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) =ᵐ[μ] G := by
    have hV : MeasurableSet V := by
      change MeasurableSet (openCube (0 : Vec d) r)
      rw [Classical.openCube_eq_supBall 0 hr]
      exact Metric.isOpen_ball.measurableSet
    change _ =ᵐ[necasCubeMeasure 0 r] _
    rw [necas_cube_measure_eq_restrict 0 hr]
    exact (ae_restrict_of_forall_mem hV (block_mollified_gradient_readout m hζ hcs hs w)).filter_mono
      (Measure.ae_smul_measure_le _)
  have hrad' := hradio rfl
  change _ ≤ Cr * (eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) 2 μ + _) at hrad'
  rw [eLpNorm_congr_ae hgrad] at hrad'
  have hwmem : MemLp (fun x => w x - volumeAverage V w.toFun) 2 μ := by
    have hvvol : volume V < ∞ := by
      change volume (openCube (0 : Vec d) r) < ∞
      rw [Classical.volume_openCube_side 0 hr]
      exact ENNReal.ofReal_lt_top
    let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hvvol.ne
    have hY : MemScalarL2 V (fun x => v x - volumeAverage V v.toFun) :=
      v.memL2.sub (memLp_const _)
    change MemLp _ 2 (necasCubeMeasure 0 r)
    rw [necas_cube_measure_eq_restrict 0 hr, ← hvu]
    exact hY.smul_measure ENNReal.ofReal_ne_top
  have hnorm := block_normalizedL2On_eq_eLpNorm 0 hr hwmem
  simp only [Real.norm_eq_abs] at hnorm
  have habs : normalizedL2On V (fun x => |w x - volumeAverage V w.toFun|) =
      normalizedL2On V (fun x => w x - volumeAverage V w.toFun) := by
    simp only [normalizedL2On, sq_abs]
  rw [habs] at hnorm
  have hGn := block_normalizedL2On_eq_eLpNorm 0 hr hG
  change (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ * eLpNorm (fun x => w x - volumeAverage V w.toFun) 2 μ ≤ _
    at hrad'
  rw [← hnorm, ← hGn] at hrad'
  have hx : 0 ≤ normalizedL2On V (fun x => ‖G x‖) := normalizedL2On_nonneg _ _
  have hosc : ((3 : ℝ) ^ m)⁻¹ * normalizedL2On V (fun x => w x - volumeAverage V w.toFun) ≤
      Cr.toReal * (normalizedL2On V (fun x => ‖G x‖) + (2 * K + 5 * L) * η * D) := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hCr.ne (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)) hrad'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (zpow_nonneg (by norm_num) _),
      ENNReal.toReal_ofReal (normalizedL2On_nonneg _ _),
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal (by positivity)] at hh
  rw [hvg, hvu] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left (add_le_add hosc hg₂r')
    (mul_nonneg hCc.le (Real.rpow_nonneg hT.le _))).trans ?_)
  dsimp only [C]
  rw [mul_assoc (Cc * T ^ (9 / 5 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCc.le (Real.rpow_nonneg hT.le _))
  have hCr₀ : 0 ≤ Cr.toReal := ENNReal.toReal_nonneg
  have hB₀ : 0 ≤ 2 * K + 5 * L := by positivity
  have hE : 0 ≤ η * D := mul_nonneg hη.le hD
  nlinarith only [mul_nonneg (mul_nonneg hCr₀ hB₀) hx, mul_nonneg hL hx,
    mul_nonneg hCr₀ hE, hE, hx]

end SpontaneousStochasticity.Energy
