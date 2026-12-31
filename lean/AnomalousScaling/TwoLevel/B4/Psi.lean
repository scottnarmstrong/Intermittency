module

public import AnomalousScaling.TwoLevel.B12.UpperBandGradient
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.Prelim.Shell.Gradient
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Root.Moments.Weights
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Block.Block.Matrix
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The supremum of the upper-band gradient

The variable `Ψ` in AZ 09:550 is the supremum of the operator norm of the
continuous matrix representing the gradient of the upper-band response.
The shell-gradient supremum estimate and a finite triangle inequality
control its moments.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SubGaussian
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- The nonnegative variable `Ψ` of AZ 09:550. -/
@[expose] noncomputable def upperBandGradientSup (M : ABKModel d) (b : Vec d) (L m : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨆ x : cube b m, ENNReal.ofReal (matrixOperatorNorm (upperBandGradient M b L m ω x))

private theorem twoRem_continuousOn_upperBandGradient (M : ABKModel d) (b : Vec d) (L m : ℤ)
    (ω : ℤ → ShellField d) : ContinuousOn (upperBandGradient M b L m ω) (cube b m) := by
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  simp only [upperBandGradient, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  exact (continuousOn_finsetSum (Finset.Ioc L m) fun k _ ↦
    Fresh.continuousOn_oneShellMatrix_apply (cube_isDomain b m) (ω k) i j).const_mul _

private theorem twoRem_measurable_upperBandGradient_point (M : ABKModel d) (b : Vec d)
    (L m : ℤ) (x : Vec d) :
    Measurable[sigmaIoc M L m] (fun ω : ℤ → ShellField d ↦ upperBandGradient M b L m ω x) := by
  let Ω := ℤ → ShellField d
  let : MeasurableSpace Ω := sigmaIoc M L m
  have hm (k : ℤ) (hk : k ∈ Finset.Ioc L m) : Measurable (fun ω : Ω ↦ ω k) := by
    apply measurable_iff_comap_le.2
    change MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance ≤ sigmaIoc M L m
    unfold sigmaIoc completion
    exact (le_iSup₂ (f := fun l (_ : l ∈ Set.Ioc L m) ↦
      MeasurableSpace.comap (fun ω : Ω ↦ ω l) inferInstance) k
      (Finset.mem_Ioc.1 hk : k ∈ Set.Ioc L m)).trans le_sup_left
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  simp only [upperBandGradient, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  exact (Finset.measurable_fun_sum _ fun k hk ↦
    (Fresh.measurable_uncurry_oneShellMatrix_apply (cube_isDomain b m) i j).comp
      (measurable_const.prodMk (hm k hk))).const_mul _

/-- The supremum only sees the upper band. -/
theorem measurable_upperBandGradientSup (M : ABKModel d) (b : Vec d) (L m : ℤ) :
    Measurable[sigmaIoc M L m] (upperBandGradientSup M b L m) := by
  let Ω := ℤ → ShellField d
  let : MeasurableSpace Ω := sigmaIoc M L m
  let f (x : cube b m) (ω : Ω) :=
    ENNReal.ofReal (matrixOperatorNorm (upperBandGradient M b L m ω x))
  have hm (x : cube b m) : Measurable (f x) :=
    (ShellField.continuous_matrixOperatorNorm.measurable.comp (twoRem_measurable_upperBandGradient_point M b L m x)).ennreal_ofReal
  have hc (ω : Ω) : Continuous (fun x ↦ f x ω) :=
    ENNReal.continuous_ofReal.comp (ShellField.continuous_matrixOperatorNorm.comp
      ((twoRem_continuousOn_upperBandGradient M b L m ω).domRestrict))
  have he : upperBandGradientSup M b L m = ⨆ x, f x := by
    funext ω
    rw [iSup_apply]
    rfl
  rw [he]
  exact measurable_iSup_of_lowerSemicontinuous hm (fun ω ↦ (hc ω).lowerSemicontinuous)

private theorem twoRem_oneShell_sup_majorant (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) {γ cstar : ℝ}, IsShellModel M γ cstar →
      ∀ (b : Vec d) (k m : ℤ), ∃ Z : (ℤ → ShellField d) → ℝ,
        Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧
        (∀ ω x, x ∈ cube b m → matrixOperatorNorm (Fresh.oneShellMatrix
          (cube_isDomain b m) (ω k) x) ≤ Z ω) ∧
        psi2Norm Z M.P.toMeasure ≤ ENNReal.ofReal
          (C * (3 : ℝ) ^ (γ * (k : ℝ)) * Real.sqrt (1 + max ((m - k : ℤ) : ℝ) 0)) := by
  obtain ⟨C, hC, H⟩ := AnomalousScaling.Prelim.Shell.exists_shellGradient d
  have hunit (j : Fin d) : vecNorm (basisVec j : Vec d) = 1 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).1 ?_
    rw [vecNorm_sq_eq_vecNormSq, one_pow]
    simp [vecNormSq, vecDot, basisVec_apply]
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(d : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro M γ cstar hM b k m
  let U := cube b m
  choose f G hf hG _ hbd hsupM hsup using fun j : Fin d ↦ H M γ cstar hM k m b (basisVec j) (hunit j)
  let Z (j : Fin d) (ω : ℤ → ShellField d) : ℝ := ⨆ x : U, ‖HilbertVec.ofVec (G j ω x.val)‖
  have hz0 (j : Fin d) (ω : ℤ → ShellField d) : 0 ≤ Z j ω :=
    (norm_nonneg _).trans (le_ciSup (hbd j ω) (Classical.choice (Set.nonempty_coe_sort.2 (cube_isDomain b m).2.2)))
  let W (ω : ℤ → ShellField d) := ∑ i : Fin d, ∑ j : Fin d, Z j ω
  refine ⟨W, Finset.measurable_fun_sum _ (fun i _ ↦ Finset.measurable_fun_sum _ (fun j _ ↦ hsupM j)),
    fun ω ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hz0 j ω, ?_, ?_⟩
  · intro ω x hx
    refine (Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry _).trans ?_
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hae := (hG j ω).2.trans (Fresh.solutionGrad_oneShell_ae (cube_isDomain b m) _ (ω k)
      (basisVec j) (f j ω) (hf j ω))
    have he := Fresh.oneShellMatrix_mulVec_eqOn (cube_isDomain b m) (ω k) (basisVec j) (hG j ω).1 hae hx
    have hij := congrFun he i
    change ((Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x).mulVec (basisVec j)) i = _ at hij
    change ((Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x).mulVec (Pi.single j 1)) i = _ at hij
    rw [Matrix.mulVec_single_one] at hij
    change Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x i j = G j ω x i at hij
    change |Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x i j| ≤ Z j ω
    rw [hij, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (HilbertVec.ofVec (G j ω x)) i).trans
      (le_ciSup (hbd j ω) ⟨x, hx⟩)
  · refine (psi2Norm_sum_le _ (fun i _ ↦ (Finset.measurable_fun_sum _ (fun j _ ↦ hsupM j)).aestronglyMeasurable)).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ (psi2Norm_sum_le _ (fun j _ ↦ (hsupM j).aestronglyMeasurable)).trans
      (Finset.sum_le_sum fun j _ ↦ hsup j)).trans_eq ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    congr 1
    ring

omit [NeZero d] in
private theorem twoRem_matrixOperatorNorm_sum_le {ι : Type*} (I : Finset ι) (A : ι → Mat d) :
    matrixOperatorNorm (∑ i ∈ I, A i) ≤ ∑ i ∈ I, matrixOperatorNorm (A i) := by
  unfold matrixOperatorNorm
  rw [map_sum]
  exact norm_sum_le _ _

private theorem twoRem_measurable_upperBandGradientSup_pi (M : ABKModel d) (b : Vec d) (L m : ℤ)
    :
    AEMeasurable (upperBandGradientSup M b L m) M.P.toMeasure := by
  have hG := measurable_upperBandGradientSup M b L m
  have h : sigmaIoc M L m ≤ completedSigma M := by
    unfold sigmaIoc
    exact completion_le_completedSigma M
      (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)
  exact NullMeasurable.aemeasurable (μ := M.P.toMeasure) (hG.mono h le_rfl)

private theorem twoRem_psi_weight_bound {γ σ C : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hC : 0 ≤ C) (L m : ℤ) (hLm : L ≤ m) (hγgap : γ * ((m - L : ℤ) : ℝ) ≤ 1) :
    σ⁻¹ * ∑ k ∈ Finset.Ioc L m, C * (3 : ℝ) ^ (γ * (k : ℝ)) *
      Real.sqrt (1 + max ((m - k : ℤ) : ℝ) 0) ≤
      C * 3 * (σ⁻¹ * (3 : ℝ) ^ (γ * (L : ℝ))) *
        ((m - L : ℤ) : ℝ) * Real.sqrt (1 + ((m - L : ℤ) : ℝ)) := by
  have hcard : ((Finset.Ioc L m).card : ℝ) = ((m - L : ℤ) : ℝ) := by
    rw [Int.card_Ioc]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 hLm)
  have he (k : ℤ) (hk : k ∈ Finset.Ioc L m) :
      C * (3 : ℝ) ^ (γ * (k : ℝ)) * Real.sqrt (1 + max ((m - k : ℤ) : ℝ) 0) ≤
        C * (3 * (3 : ℝ) ^ (γ * (L : ℝ))) * Real.sqrt (1 + ((m - L : ℤ) : ℝ)) := by
    have hkL := (Finset.mem_Ioc.1 hk).1
    have hkm := (Finset.mem_Ioc.1 hk).2
    have hpow : (3 : ℝ) ^ (γ * (k : ℝ)) ≤ 3 * (3 : ℝ) ^ (γ * (L : ℝ)) := by
      nth_rw 2 [← Real.rpow_one 3]
      rw [← Real.rpow_add three_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h := mul_le_mul_of_nonneg_left (show ((k - L : ℤ) : ℝ) ≤ ((m - L : ℤ) : ℝ) by
        exact_mod_cast sub_le_sub_right hkm L) hγ.le
      push_cast at h hγgap
      nlinarith only [h, hγgap]
    have hsqrt : Real.sqrt (1 + max ((m - k : ℤ) : ℝ) 0) ≤
        Real.sqrt (1 + ((m - L : ℤ) : ℝ)) :=
      Real.sqrt_le_sqrt (add_le_add_right
        (max_le (by exact_mod_cast sub_le_sub_left hkL.le m) (by exact_mod_cast sub_nonneg.2 hLm)) 1)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hsqrt (Real.sqrt_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (inv_nonneg.2 hσ.le)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, hcard]
  ring

/-- The upper-band gradient supremum has the moment estimate of AZ 09:550.
The length of the upper band is kept explicit before bounding it by `J₀h`. -/
theorem exists_twoRem_upperBandGradientSup_moment (d : ℕ) [NeZero d] {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d), IsShellModel M M.gamma cstar →
      M.gamma ≤ γ₀ → ∀ (b : Vec d) (L m : ℤ), L ≤ m →
      M.gamma * ((m - L : ℤ) : ℝ) ≤ 1 → ∀ q : ℝ, 1 ≤ q →
      eLpNorm (upperBandGradientSup M b L m) (ENNReal.ofReal q) (completedLaw M) ≤
        ENNReal.ofReal (C * Real.sqrt (q * M.gamma) *
          ((m - L : ℤ) : ℝ) * Real.sqrt (1 + ((m - L : ℤ) : ℝ))) := by
  obtain ⟨C, hC, H⟩ := twoRem_oneShell_sup_majorant d
  obtain ⟨_, γ₀, _, hγ₀, Hσ⟩ := sigmaBar_root_bounds d hcstar
  refine ⟨12 * C * (Real.sqrt cstar)⁻¹, γ₀, by positivity, hγ₀, ?_⟩
  intro M hM hγ₀' b L m hLm hγgap q hq
  choose Z hZm hZ0 hZD hZψ using fun k : ℤ ↦ H M hM b k m
  let I := Finset.Ioc L m
  let σ := sigmaBar M L
  let W (ω : ℤ → ShellField d) := ∑ k ∈ I, Z k ω
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hWm : Measurable W := Finset.measurable_fun_sum I fun k _ ↦ hZm k
  have hW0 (ω) : 0 ≤ W ω := Finset.sum_nonneg fun k _ ↦ hZ0 k ω
  have hbound (ω) : upperBandGradientSup M b L m ω ≤ ENNReal.ofReal (σ⁻¹ * W ω) := by
    apply iSup_le
    intro x
    rw [upperBandGradient, AnomalousScaling.Block.blk_matrixOperatorNorm_smul, abs_of_nonneg (inv_nonneg.2 hσ.le)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left ((twoRem_matrixOperatorNorm_sum_le I _).trans
      (Finset.sum_le_sum fun k _ ↦ hZD k ω x x.property)) (inv_nonneg.2 hσ.le)
  have hΨm := twoRem_measurable_upperBandGradientSup_pi M b L m
  rw [eLpNorm_completedLaw M hΨm]
  refine (eLpNorm_mono_enorm (g := fun ω ↦ ENNReal.ofReal (σ⁻¹ * W ω)) hΨm.aestronglyMeasurable
    (fun ω ↦ by simpa only [enorm_eq_self] using hbound ω)).trans ?_
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
  rw [rootMoment_const_mul hWm.ennreal_ofReal (zero_lt_one.trans_le hq),
    show (fun ω ↦ ENNReal.ofReal (W ω)) = ENNReal.ofReal ∘ W from rfl,
    eLpNorm_ofReal W (Filter.Eventually.of_forall hW0),
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne'
      ENNReal.ofReal_ne_top hWm.aestronglyMeasurable, ENNReal.toReal_ofReal (zero_le_one.trans hq)]
  have hmoment := (eLpNorm'_le_psi2Norm (X := W) (μ := M.P.toMeasure) hq).trans
    (mul_le_mul_right ((psi2Norm_sum_le I (fun k _ ↦ (hZm k).aestronglyMeasurable)).trans
      (Finset.sum_le_sum fun k _ ↦ hZψ k)) _)
  have hsum : ∑ k ∈ I, ENNReal.ofReal (C * (3 : ℝ) ^ (M.gamma * (k : ℝ)) *
      Real.sqrt (1 + max ((m - k : ℤ) : ℝ) 0)) = ENNReal.ofReal
        (∑ k ∈ I, C * (3 : ℝ) ^ (M.gamma * (k : ℝ)) * Real.sqrt (1 + max ((m - k : ℤ) : ℝ) 0)) :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
  rw [hsum] at hmoment
  refine (mul_le_mul_right hmoment _).trans ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.sqrt q)]
  apply ENNReal.ofReal_le_ofReal
  have hdiff := (Hσ M hM.2.1 hγ₀' L L le_rfl).1
  have hγ := M.shellPrefix.gamma_pos
  calc
    _ ≤ (2 * Real.sqrt q) * (C * 3 * (σ⁻¹ * (3 : ℝ) ^ (M.gamma * (L : ℝ))) *
        ((m - L : ℤ) : ℝ) * Real.sqrt (1 + ((m - L : ℤ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (twoRem_psi_weight_bound hγ hσ hC.le L m hLm hγgap) (by positivity)
    _ ≤ _ := by
      have hml : 0 ≤ ((m - L : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hLm
      calc
        _ ≤ (2 * Real.sqrt q) * (C * 3 * (2 * (Real.sqrt cstar)⁻¹ * Real.sqrt M.gamma) *
            ((m - L : ℤ) : ℝ) * Real.sqrt (1 + ((m - L : ℤ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by positivity)) hml)
            (Real.sqrt_nonneg _)) (by positivity)
        _ = _ := by rw [Real.sqrt_mul (zero_le_one.trans hq)]; ring


end AnomalousScaling.TwoLevel
