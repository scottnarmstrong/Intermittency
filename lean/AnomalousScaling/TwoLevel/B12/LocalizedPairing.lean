module

public import AnomalousScaling.TwoLevel.B12.ShellCentering
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Common.SubGaussian.Lemma
import AnomalousScaling.TwoLevel.Dipole.Representer
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# Conditional concentration for a localized dipole pairing

Freeze the forcing vector above the lower band. On one cell the absolute
pairing is bounded by the local shell size times the spatial (L^1) mass
of the product of the two vector norms, as in AZ 09:514 and 09:518.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem shellSize_toReal_subgaussian (M : ABKModel d) (k : ℤ) (z : Vec d) :
    psi2Norm (fun ω : ℤ → ShellField d ↦ (shellSize M.gamma k (cube z k) (ω k)).toReal)
      M.P.toMeasure ≤ 2 := by
  let S := cube z k
  let Z (ω : ℤ → ShellField d) := shellSize M.gamma k S (ω k)
  have hm : Measurable Z :=
    (measurable_shellSize M.gamma k S).comp (ShellField.measurable_shellCoordinate k)
  have hfin (ω : ℤ → ShellField d) : Z ω ≠ ⊤ := by
    have hz : Z ω = ENNReal.ofReal ((3 : ℝ) ^ (-(M.gamma * k))) * shellSize 0 k S (ω k) := by
      simp only [Z, shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [hz]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (chain_shellSize_ne_top k _ (cube_isDomain z k).2.1)
  refine psi2Norm_le_two_of_gaussian_tail hm.ennreal_toReal.aestronglyMeasurable fun t ht ↦ ?_
  have he : {ω | t < ‖(Z ω).toReal‖} = {ω | ENNReal.ofReal t < Z ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hfin ω),
      ENNReal.toReal_ofReal (zero_le_one.trans ht)]
  have hcover : S ⊆ ⋃ j : Fin 1, closure (cube ((fun _ : Fin 1 ↦ z) j) k) :=
    fun x hx ↦ Set.mem_iUnion.2 ⟨0, subset_closure hx⟩
  rw [he]
  simpa only [Nat.cast_one, one_mul] using measure_lt_shellSize_le M k (fun _ : Fin 1 ↦ z) hcover ht

/-- The value of a shell at a point has a uniform sub-Gaussian bound. -/
theorem psi2Norm_twoLevel_shellValue_le (M : ABKModel d) (k : ℤ) (x : Vec d) :
    psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm (ω k x)) M.P.toMeasure ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (M.gamma * k)) := by
  let a := (3 : ℝ) ^ (M.gamma * k)
  let Z (ω : ℤ → ShellField d) := (shellSize M.gamma k (cube x k) (ω k)).toReal
  have ha : 0 < a := by dsimp only [a]; positivity
  have hx : x ∈ cube x k := by
    rw [cube, azDipole_cube_eq_ball]
    exact Metric.mem_ball_self (by positivity)
  have hpoint (j : ShellField d) : matrixOperatorNorm (j x) ≤ a * (shellSize M.gamma k (cube x k) j).toReal := by
    have hz : (shellSize M.gamma k (cube x k) j).toReal =
        a⁻¹ * (shellSize 0 k (cube x k) j).toReal := by
      simp only [shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
        ENNReal.toReal_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), a]
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 ha.le)]
    rw [hz, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    exact (le_add_of_nonneg_right (show 0 ≤ (3 : ℝ) ^ k *
      ShellField.matrixDerivativeNorm (ShellField.deriv j x) from mul_nonneg (by positivity)
        (ShellField.matrixDerivativeNorm_nonneg _))).trans
      ((le_add_of_nonneg_right (show 0 ≤ (3 : ℝ) ^ (2 * k) *
        ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x) from mul_nonneg (by positivity)
          (ShellField.matrixSecondDerivativeNorm_nonneg _))).trans
        (chain_shellWeight_le k j (cube_isDomain x k).2.1 hx))
  have h := psi2Norm_mono_ae (μ := M.P.toMeasure) (X := fun ω ↦ matrixOperatorNorm (ω k x))
      (Y := a • Z) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), Pi.smul_apply, smul_eq_mul,
          Real.norm_of_nonneg (mul_nonneg ha.le ENNReal.toReal_nonneg)]
        exact hpoint (ω k))
  change _ ≤ psi2Norm (fun ω ↦ a • Z ω) M.P.toMeasure at h
  rw [psi2Norm_const_smul, abs_of_nonneg ha.le] at h
  refine h.trans ((mul_le_mul_right (shellSize_toReal_subgaussian M k x) _).trans_eq ?_)
  rw [mul_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]

private theorem abs_local_shellPairing_le (M : ABKModel d) (k : ℤ) (z : Vec d)
    {A : Set (Vec d)} (hA : A ⊆ cube z k) (hAm : MeasurableSet A)
    (g F : Vec d → Vec d) (hint : IntegrableOn (fun x ↦ vecNorm (g x) * vecNorm (F x)) A)
    (j : ShellField d) :
    |∫ x in A, vecDot (g x) (matVecMul (j x) (F x))| ≤
      ((3 : ℝ) ^ (M.gamma * k) * ∫ x in A, vecNorm (g x) * vecNorm (F x)) *
        (shellSize M.gamma k (cube z k) j).toReal := by
  let Z := shellSize 0 k (cube z k) j
  let a := (3 : ℝ) ^ (M.gamma * k)
  have ha : 0 < a := by positivity
  have hz : (shellSize M.gamma k (cube z k) j).toReal = a⁻¹ * Z.toReal := by
    simp only [shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Z, a]
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 ha.le)]
  rw [hz, mul_comm a, mul_assoc, ← mul_assoc a, mul_inv_cancel₀ ha.ne', one_mul, mul_comm,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hint.const_mul Z.toReal) ?_
  filter_upwards [ae_restrict_mem hAm] with x hx
  have hJ : matrixOperatorNorm (j x) ≤ Z.toReal := by
    refine le_trans ?_ (chain_shellWeight_le k j (cube_isDomain z k).2.1 (hA hx))
    unfold shellWeight
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (ShellField.matrixDerivativeNorm_nonneg _))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (ShellField.matrixSecondDerivativeNorm_nonneg _)))
  have h := (abs_vecDot_le_vecNorm_mul_vecNorm (g x) _).trans
    (mul_le_mul_of_nonneg_left (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (j x) (F x))
      (vecNorm_nonneg _))
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  rw [← mul_assoc, mul_comm (vecNorm (g x)), mul_assoc]
  exact mul_le_mul_of_nonneg_right hJ (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))

/-- Conditional `ψ₂` bound for the dipole pairing on one cube of the shell scale. -/
theorem condPsi2Le_twoLevel_local_shell_pairing (M : ABKModel d) (k : ℤ) (z : Vec d)
    (G : MeasurableSpace (ℤ → ShellField d)) (hG : G ≤ MeasurableSpace.pi)
    (hind : Indep (_mΩ := MeasurableSpace.pi) G
      (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
      (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P))
    {A : Set (Vec d)} (hA : A ⊆ cube z k) (hAm : MeasurableSet A)
    {g : Vec d → Vec d} (hg : Measurable g)
    {F : (ℤ → ShellField d) × Vec d → Vec d} (hF : Measurable[G.prod inferInstance] F)
    (hi : ∀ ω, IntegrableOn (fun x ↦ vecNorm (g x) * vecNorm (F (ω, x))) A) :
    CondPsi2Le (mΩ := MeasurableSpace.pi)
      (fun ω ↦ ∫ x in A, vecDot (g x) (matVecMul (ω k x) (F (ω, x))))
      (fun ω ↦ 2 * (3 : ℝ) ^ (M.gamma * k) * ∫ x in A, vecNorm (g x) * vecNorm (F (ω, x)))
      G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
  let Ω := ℤ → ShellField d
  let μ : @Measure Ω MeasurableSpace.pi := @ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P
  let Φ (p : Ω × ShellField d) :=
    ∫ x in A, vecDot (g x) (matVecMul (p.2 x) (F (p.1, x)))
  have hΦ : Measurable[G.prod inferInstance] Φ :=
    measurable_twoLevel_shell_pairing hg.aestronglyMeasurable hF
  have hk : Measurable[MeasurableSpace.pi] fun ω : Ω ↦ ω k := measurable_pi_apply k
  let a (ω : Ω) := (3 : ℝ) ^ (M.gamma * k) * ∫ x in A, vecNorm (g x) * vecNorm (F (ω, x))
  have ha (ω : Ω) : 0 ≤ a ω := mul_nonneg (by positivity)
    (integral_nonneg fun x ↦ mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
  have hmeas : Measurable[G] a := by
    have hv : Measurable (vecNorm : Vec d → ℝ) := by
      exact Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.measurable
    have hm : Measurable[G.prod inferInstance] fun p : Ω × Vec d ↦ vecNorm (g p.2) * vecNorm (F p) :=
      (hv.comp (hg.comp measurable_snd)).mul (hv.comp hF)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable.const_mul _
  have hb (ω : Ω) : psi2Norm (fun η ↦ Φ (ω, η k)) μ ≤ ENNReal.ofReal (2 * a ω) := by
    let Z (η : Ω) := (shellSize M.gamma k (cube z k) (η k)).toReal
    have hx : psi2Norm (fun η ↦ Φ (ω, η k)) μ ≤ psi2Norm (fun η ↦ a ω • Z η) μ := by
      refine psi2Norm_mono_ae (.of_forall fun η ↦ ?_)
      rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (ha ω) ENNReal.toReal_nonneg)]
      exact abs_local_shellPairing_le M k z hA hAm g (fun x ↦ F (ω, x)) (hi ω) (η k)
    rw [psi2Norm_const_smul, abs_of_nonneg (ha ω)] at hx
    refine hx.trans ((mul_le_mul_right (shellSize_toReal_subgaussian M k z) _).trans_eq ?_)
    rw [mul_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  have h := (condPsi2Le_comp_iff (Φ := Φ) hG hk hind hΦ.stronglyMeasurable (a := fun ω ↦ 2 * a ω)).2
    ⟨hmeas.const_mul _, .of_forall fun ω ↦ ⟨mul_nonneg zero_le_two (ha ω), hb ω⟩⟩
  simpa only [a, mul_assoc] using h

end AnomalousScaling.TwoLevel
