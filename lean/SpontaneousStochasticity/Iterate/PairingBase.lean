module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Pairing.RandomScore
import SpontaneousStochasticity.Iterate.PairEnergy
import SpontaneousStochasticity.Pairing.ObjectiveBound
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # A uniform fourth-moment starting bound for the local pairing -/

public section

namespace SpontaneousStochasticity.Iterate

open Homogenization MeasureTheory Filter Set Pairing Blocks Grad Defect CoarseObservables
open scoped ENNReal RealInnerProductSpace

private theorem rate_gradNorm_sq {d : ℕ} {Q : Set (Vec d)} (u : H1Function Q) :
    ‖u.gradToHilbertVectorL2‖ ^ 2 = ∫ x in Q, vecNormSq (u.grad x) := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_toHilbertVectorL2OfVecField_eq_integral _ _

private theorem rate_sqrt_mul_norm_le {A C X Z : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : A * X ^ 2 ≤ C * Z ^ 4) :
    Real.sqrt A * X ≤ Real.sqrt C * Z ^ 2 := by
  have he : (Real.sqrt A * X) ^ 2 ≤ (Real.sqrt C * Z ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC, ← pow_mul]
    exact h
  exact (Real.le_sqrt_of_sq_le he).trans_eq (Real.sqrt_sq (by positivity))

private theorem rate_pairingObjective_of_energy {d : ℕ} (r : ℤ) {ν S C Zp Zm : ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hC : 0 ≤ C)
    (u v : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ (r + 1))))
    (φ : localPairingTests r (openCube (0 : Vec d) ((3 : ℝ) ^ r)))
    (hu : ν / S * volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ r)) (fun x => vecNormSq (u.grad x)) ≤
      C * Zp ^ 4)
    (hv : ν / S * volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ r)) (fun x => vecNormSq (v.grad x)) ≤
      C * Zm ^ 4) :
    localPairingObjective ν S (openCube (0 : Vec d) ((3 : ℝ) ^ r)) φ.1 u v ≤
      ENNReal.ofReal (C * Zp ^ 2 * Zm ^ 2) := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ r)
  have hQ : IsOpen Q := by
    change IsOpen (openCube (0 : Vec d) ((3 : ℝ) ^ r))
    rw [Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.isOpen_ball
  have hQU : Q ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ (r + 1)) := by
    rw [show Q = openCube (0 : Vec d) ((3 : ℝ) ^ r) from rfl,
      Classical.openCube_eq_supBall 0 (by positivity),
      Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  let u' := u.restrict hQ hQU
  let v' := v.restrict hQ hQU
  obtain ⟨ψ, hψ, hψφ⟩ := φ.2
  have hψ₀ : (⨆ x : Vec d, ENNReal.ofReal |ψ x|) ≤ 1 :=
    (le_add_right (le_refl (_ : ℝ≥0∞))).trans hψ.2.2.2
  have hb (x : Vec d) : |ψ x| ≤ 1 := by
    have hh := (le_iSup (fun y : Vec d => ENNReal.ofReal |ψ y|) x).trans hψ₀
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hh
  have hobj := abs_setIntegral_pairing_grad_le hQ.measurableSet (Subset.rfl : Q ⊆ Q)
    u' v' hψ.1.continuous zero_le_one (fun x _ => hb x)
  have he : (∫ x in Q, pairingTestExtension φ.1 x * vecDot (u.grad x) (v.grad x)) =
      ∫ x in Q, ψ x * vecDot (u'.grad x) (v'.grad x) := by
    classical
    apply setIntegral_congr_fun hQ.measurableSet
    intro x hx
    change pairingTestExtension φ.1 x * vecDot (u.grad x) (v.grad x) =
      ψ x * vecDot (u'.grad x) (v'.grad x)
    rw [pairingTestExtension, dite_eq_left (subset_closure hx), hψφ]
    rfl
  let A := (ν / S) * (volume Q).toReal⁻¹
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have h₁ : A * ‖u'.gradToHilbertVectorL2‖ ^ 2 ≤ C * Zp ^ 4 := by
    rw [rate_gradNorm_sq, mul_assoc]
    exact hu
  have h₂ : A * ‖v'.gradToHilbertVectorL2‖ ^ 2 ≤ C * Zm ^ 4 := by
    rw [rate_gradNorm_sq, mul_assoc]
    exact hv
  have hmul := mul_le_mul (rate_sqrt_mul_norm_le hA hC h₁) (rate_sqrt_mul_norm_le hA hC h₂)
    (by positivity) (by positivity)
  unfold localPairingObjective
  change ENNReal.ofReal ((ν / S) * |(volume Q).toReal⁻¹ * _|) ≤ _
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (volume Q).toReal⁻¹), ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ A * (‖u'.gradToHilbertVectorL2‖ * ‖v'.gradToHilbertVectorL2‖) :=
      mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hobj) hA
    _ = (Real.sqrt A * ‖u'.gradToHilbertVectorL2‖) *
          (Real.sqrt A * ‖v'.gradToHilbertVectorL2‖) := by
      rw [mul_mul_mul_comm (Real.sqrt A) _ (Real.sqrt A), ← pow_two, Real.sq_sqrt hA]
    _ ≤ _ := hmul.trans_eq (by rw [mul_mul_mul_comm (Real.sqrt C) _ (Real.sqrt C), ← pow_two, Real.sq_sqrt hC, mul_assoc])

private theorem rate_pairingPower_le {C Zp Zm : ℝ} (hC : 0 ≤ C) :
    ENNReal.ofReal (C * Zp ^ 2 * Zm ^ 2) ^ (4 : ℕ) ≤
      ENNReal.ofReal (C ^ 4 * (Zp ^ 16 + Zm ^ 16)) := by
  rw [← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : Zp ^ 8 * Zm ^ 8 ≤ Zp ^ 16 + Zm ^ 16 := by
    nlinarith only [sq_nonneg (Zp ^ 8 - Zm ^ 8), sq_nonneg (Zp ^ 8), sq_nonneg (Zm ^ 8)]
  calc
    _ = C ^ 4 * (Zp ^ 8 * Zm ^ 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg hC _)

/-- The base local pairing bound, uniform in scale, viscosity and shell law.
Conditional on `e.fixed.cutoff.ellipticity`. -/
theorem rate_pairingBase_cond (h_fixed : Interfaces.Fixed.fixedCutoffEllipticityStmt)
    (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C₀ γ₀ : ℝ, 0 < C₀ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (Creg : ℝ), 0 ≤ Creg * Real.sqrt γ → Creg * Real.sqrt γ ≤ 1 / 4 →
            ∀ (ν : Set.Ioi (0 : ℝ)) (r : ℤ),
              localPairingFourthMoment hP Creg r ν ≤ ENNReal.ofReal C₀ := by
  obtain ⟨γ₀, M, hγ₀, hγ₀', hM, hmoment⟩ := h_fixed d cstar hcstar
  obtain ⟨C, hC, hEnergy⟩ := rate_cutoffPairEnergy (d := d)
  let K := C ^ 4 * (M + M)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K ^ (1 / 4 : ℝ), γ₀, Real.rpow_pos_of_pos hK _, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγle P hP Creg hβ₀ hβ ν r
  let S := effectiveDiffusivity P hP r ν
  let hκ := retainedShellSum_cutoff_isStationarySkewField hP r
  let Z (adjoint : Bool) (j : ShellSequence d) := relativeCoarseEllipticity
    (originCube d (r + 1)) (if adjoint then finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν j
      else finiteRangeCoeffFamily hκ ν j) (1 / 4) S
  let Yp := fun j => Z false j ^ 16
  let Ym := fun j => Z true j ^ 16
  have hM' := hmoment γ hγ hγle P hP ν r
  have hp : Integrable Yp P.toMeasure ∧ (∫ j, Yp j ∂P.toMeasure) ≤ M := hM' false
  have hm : Integrable Ym P.toMeasure ∧ (∫ j, Ym j ∂P.toMeasure) ≤ M := hM' true
  have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  have hscore : ∀ᵐ j ∂P.toMeasure,
      localPairingRandomScore hP Creg r ν 0 j ^ (4 : ℕ) ≤
        ENNReal.ofReal (C ^ 4 * (Yp j + Ym j)) := by
    filter_upwards [hreg] with j hj
    have he : localPairingRandomScore hP Creg r ν 0 j ≤
        ENNReal.ofReal (C * Z false j ^ 2 * Z true j ^ 2) := by
      refine iSup_le fun φ => iSup_le fun u => iSup_le fun v => ?_
      exact rate_pairingObjective_of_energy r ν.2 S.2 hC.le u.1.1 v.1.1 φ
        (hEnergy hP hγ r ν ⟨j, hj⟩ hβ₀ hβ false u.2)
        (hEnergy hP hγ r ν ⟨j, hj⟩ hβ₀ hβ true v.2)
    exact (pow_le_pow_left' he 4).trans (rate_pairingPower_le hC.le)
  have hsum : Integrable (fun j => C ^ 4 * (Yp j + Ym j)) P.toMeasure :=
    (hp.1.add hm.1).const_mul _
  have hn : ∀ᵐ j ∂P.toMeasure, 0 ≤ C ^ 4 * (Yp j + Ym j) :=
    Eventually.of_forall fun j => by dsimp only [Yp, Ym]; positivity
  have hI : (∫⁻ j, localPairingRandomScore hP Creg r ν 0 j ^ (4 : ℕ) ∂P.toMeasure) ≤
      ENNReal.ofReal K := by
    refine (lintegral_mono_ae hscore).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hsum hn, integral_const_mul, integral_add hp.1 hm.1]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add hp.2 hm.2) (by positivity))
  rw [← ENNReal.ofReal_rpow_of_nonneg hK.le (by norm_num)]
  exact ENNReal.rpow_le_rpow hI (by norm_num)

end SpontaneousStochasticity.Iterate
