module

public import ScalarMultifractal.One.Diff.Moments.ClaimA
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import IntermittentField.Exponents.Projections.Tail
import QuenchedIntermittency.Moments.Window.Spatial.Det
import ScalarMultifractal.Cells.Family

/-! # The conditional Hölder inequality with independent weights (Section 14.2, Step 2f)

Source: `sections/14b-one.tex:276-280, 346-351`, (e.dif0.Aw). The weights `Y(I) ∈ [0, 1]`, one for each cell
`I` of `U = 3^L z + □_L` of scale `L - N`, are jointly independent of `𝒢_0` and
`E ∑_I Y(I) ≤ A 3^{dN} e^{-x}`. On an event `B ∈ 𝒢_0` where `Z_0 ≤ K_z` and `H̃_0 ≤ K_h`,
`E[W 1_B ∑_I τ_ν(I) Y(I)] ≤ C₁ A^{1/5} 3^{γN} e^{-x/5} K_z⁴ (1+K_h)^{18} e^{c₂ K_h²} E[W 1_B τ_ν(𝒜_0)]`
for every `W ≥ 0` measurable for `𝒢_0`. The source has `N = M H` and `x = c₄ M`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments ScalarMultifractal.Levels.Parent
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

/-- **The conditional Hölder inequality with independent weights**, with the exponents `5/4` and `5`. -/
theorem condLExp_sum_mul_le_of_indep {Ω ι : Type*} {𝒢 m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ m₀) (s : Finset ι) {X Y : ι → Ω → ℝ≥0∞}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hY : ∀ i ∈ s, Measurable[m₀] (Y i))
    (hY1 : ∀ i ∈ s, ∀ ω, Y i ω ≤ 1)
    (hind : Indep 𝒢 (⨆ i ∈ s, MeasurableSpace.comap (Y i) inferInstance) μ) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ ∑ i ∈ s, X i η * Y i η | 𝒢] ω ≤
      μ⁻[fun η ↦ ∑ i ∈ s, X i η ^ (5 / 4 : ℝ) | 𝒢] ω ^ (4 / 5 : ℝ) *
        (∫⁻ η, ∑ i ∈ s, Y i η ∂μ) ^ (1 / 5 : ℝ) := by
  let F (ω : Ω) : ℝ≥0∞ := ∑ i ∈ s, X i ω ^ (5 / 4 : ℝ)
  let G (ω : Ω) : ℝ≥0∞ := ∑ i ∈ s, Y i ω
  have hFm : AEMeasurable F μ := Finset.aemeasurable_fun_sum _ fun i hi ↦ (hX i hi).pow_const _
  have hGm : Measurable[m₀] G := Finset.measurable_fun_sum _ hY
  have hGs : Measurable[⨆ i ∈ s, MeasurableSpace.comap (Y i) inferInstance] G :=
    Finset.measurable_fun_sum _ fun i hi ↦ (comap_measurable (Y i)).mono
      (le_iSup₂ (f := fun i (_ : i ∈ s) ↦ MeasurableSpace.comap (Y i) inferInstance) i hi) le_rfl
  have hpt (ω : Ω) : ∑ i ∈ s, X i ω * Y i ω ≤ F ω ^ (4 / 5 : ℝ) * G ω ^ (1 / 5 : ℝ) := by
    have h := ENNReal.inner_le_Lp_mul_Lq s (fun i ↦ X i ω) (fun i ↦ Y i ω) (p := 5 / 4) (q := 5)
      (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    rw [show (1 / (5 / 4) : ℝ) = 4 / 5 by norm_num] at h
    refine h.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i hi ↦ ?_)
      (by norm_num)))
    calc Y i ω ^ (5 : ℝ) ≤ Y i ω ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_ge (hY1 i hi ω) (by norm_num)
      _ = Y i ω := ENNReal.rpow_one _
  have hH := wtCondLExp_holder h𝒢 (μ := μ) (f := fun ω ↦ F ω ^ (4 / 5 : ℝ))
    (g := fun ω ↦ G ω ^ (1 / 5 : ℝ)) (hFm.pow_const _) (hGm.aemeasurable.pow_const _) (p := 5 / 4) (q := 5)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
  simp only [← ENNReal.rpow_mul, show (4 / 5 * (5 / 4) : ℝ) = 1 by norm_num,
    show (1 / 5 * 5 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    show (1 / (5 / 4) : ℝ) = 4 / 5 by norm_num] at hH
  have hGi := condLExp_le_mul_of_indep (μ := μ) h𝒢 (F := G) (G := fun _ ↦ 1) (V := G) measurable_const hGm
    (indep_of_indep_of_le_right hind hGs.comap_le) (.of_forall fun ω ↦ (one_mul _).ge)
  filter_upwards [condLExp_mono (mΩ := 𝒢) (P := μ) (.of_forall hpt), hH, hGi] with ω h1 h2 h3
  rw [one_mul] at h3
  exact h1.trans (h2.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h3 (by norm_num))))

/-- **The weighted sum** (e.dif0.Aw). -/
theorem exists_lintegral_sum_viscousMeasure_mul_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ d₁ : ℕ, 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M → ∀ (z : Fin d → ℤ) (L : ℤ) (N : ℕ), L + 2 ≤ 0 →
    cube (latticePt L z) (L + 2 + d₁ + 2) ⊆ cube 0 0 →
    molecularRatio M.nu γ cstar (L - N - (2 * d * N : ℕ) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (L - N + 2) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) →
    ∀ W : (ℤ → ShellField d) → ℝ≥0∞,
    Measurable[sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) (L + 2 + d₁))ᶜ] W →
    ∀ B : Set (ℤ → ShellField d),
    MeasurableSet[sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) (L + 2 + d₁))ᶜ] B →
    ∀ Kz Kh : ℝ, (∀ ω ∈ B, qiresampleZ M (L + 2 + d₁ - 2) 0
        (fun k : Fin (exjN d + 1) ↦ exreplCentre (latticePt L z) (L + 2 + d₁) (exjIdx k)) ω ≤ Kz ∧
      exprojShellPsi γ (cube (latticePt L z) (L + 2 + d₁ + 2)) (L + 2) 0 ω ≤ Kh) →
    ∀ Y : Set (Vec d) → (ℤ → ShellField d) → ℝ≥0∞,
    (∀ I ∈ cubeCells z L (L - N) (by omega), Measurable[completedSigma M] (Y I) ∧ ∀ ω, Y I ω ≤ 1) →
    @Indep _ (sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) (L + 2 + d₁))ᶜ)
      (⨆ I ∈ cubeCells z L (L - N) (by omega), MeasurableSpace.comap (Y I) inferInstance)
      (completedSigma M) (completedLaw M) →
    ∀ A x : ℝ, 0 ≤ A → ∫⁻ ω, ∑ I ∈ cubeCells z L (L - N) (by omega), Y I ω ∂completedLaw M ≤
      ENNReal.ofReal (A * (3 : ℝ) ^ (d * N : ℝ) * Real.exp (-x)) →
    ∫⁻ ω, W ω * B.indicator 1 ω * ∑ I ∈ cubeCells z L (L - N) (by omega),
        viscousMeasure M ω none I * Y I ω ∂completedLaw M ≤
      ENNReal.ofReal (C₁ * A ^ (1 / 5 : ℝ) * (3 : ℝ) ^ (γ * N) * Real.exp (-(x / 5)) * Kz ^ 4 *
        (1 + Kh) ^ 18 * Real.exp (c₂ * Kh ^ 2)) *
      ∫⁻ ω, W ω * B.indicator 1 ω *
        viscousMeasure M ω none (exreplAnnulus (latticePt L z) (L + 2 + d₁)) ∂completedLaw M := by
  obtain ⟨γ₀, hγ₀, HA⟩ := exists_condLExp_sum_viscousMeasure_rpow_le d hd hcstar hκ
  refine ⟨min γ₀ 1, lt_min hγ₀ one_pos, fun γ hγ hle c₂ hc₂ ↦ ?_⟩
  obtain ⟨C₁, hC₁, HA⟩ := HA γ hγ (hle.trans (min_le_left _ _)) c₂ hc₂
  refine ⟨C₁, hC₁, ?_⟩
  intro d₁ hd₁ M hM hrot z L N hL hsub hmol hσ W hW B hB Kz Kh hK Y hY hind A x hA hAx
  have HA := HA d₁ hd₁ M hM hrot z L N hL hsub hmol hσ
  set c := latticePt L z
  set i := L + 2 + (d₁ : ℤ)
  set 𝒢 := sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube c i)ᶜ
  have h𝒢 : 𝒢 ≤ completedSigma M := exterior_le_completedSigma M _ _
  set H : (ℤ → ShellField d) → ℝ := exprojShellPsi γ (cube c (i + 2)) (L + 2) 0
  set Z : (ℤ → ShellField d) → ℝ := qiresampleZ M (i - 2) 0 fun k : Fin (exjN d + 1) ↦ exreplCentre c i (exjIdx k)
  have hin (I) (hI : I ∈ cubeCells z L (L - N) (by omega)) : MeasurableSet I ∧ I ⊆ cube 0 0 := by
    refine ⟨?_, (Cells.subset_of_mem_cubeCells hI).trans
      ((TwoLevel.chainA_cube_subset c (by omega : L ≤ i + 2)).trans hsub)⟩
    obtain ⟨y, -, rfl⟩ := Cells.mem_cubeCells.1 hI
    exact measurableSet_cube _ _
  have hτm (I) (hI : I ∈ cubeCells z L (L - N) (by omega)) :
      AEMeasurable (fun ω ↦ viscousMeasure M ω none I) (completedLaw M) :=
    (measurable_viscousMeasure M (hin I hI).1 (hin I hI).2).aemeasurable
  have hWB : Measurable[𝒢] fun ω ↦ W ω * B.indicator 1 ω := hW.mul (measurable_one.indicator hB)
  have hSm : AEMeasurable (fun ω ↦ ∑ I ∈ cubeCells z L (L - N) (by omega),
      viscousMeasure M ω none I * Y I ω) (completedLaw M) :=
    Finset.aemeasurable_fun_sum _ fun I hI ↦ (hτm I hI).mul (hY I hI).1.aemeasurable
  have hAm : AEMeasurable (fun ω ↦ viscousMeasure M ω none (exreplAnnulus c i)) (completedLaw M) :=
    (measurable_viscousMeasure M (isOpen_exreplAnnulus c i).measurableSet
      ((exreplAnnulus_subset c i).trans hsub)).aemeasurable
  have hH := condLExp_sum_mul_le_of_indep h𝒢 (μ := completedLaw M) (cubeCells z L (L - N) (by omega))
    (X := fun I ω ↦ viscousMeasure M ω none I) (Y := Y) hτm (fun I hI ↦ (hY I hI).1)
    (fun I hI ↦ (hY I hI).2) hind
  set κ' : ℝ := C₁ * A ^ (1 / 5 : ℝ) * (3 : ℝ) ^ (γ * N) * Real.exp (-(x / 5)) * Kz ^ 4 *
    (1 + Kh) ^ 18 * Real.exp (c₂ * Kh ^ 2)
  calc _ = ∫⁻ ω, W ω * B.indicator 1 ω * condLExp 𝒢 (completedLaw M) (fun η ↦
        ∑ I ∈ cubeCells z L (L - N) (by omega), viscousMeasure M η none I * Y I η) ω ∂completedLaw M := by
        rw [← lintegral_condLExp h𝒢]
        exact lintegral_congr_ae (wtCondLExp_mul_of_measurable h𝒢 hWB hSm)
    _ ≤ ∫⁻ ω, ENNReal.ofReal κ' * (W ω * B.indicator 1 ω * condLExp 𝒢 (completedLaw M)
          (fun η ↦ viscousMeasure M η none (exreplAnnulus c i)) ω) ∂completedLaw M := by
        refine lintegral_mono_ae ?_
        filter_upwards [HA, hH] with ω h1 h2
        by_cases hω : ω ∈ B
        · obtain ⟨hKz, hKh⟩ := hK ω hω
          have hZ0 : 0 ≤ Z ω := zero_le_one.trans (qiresampleZ_one_le M _ _ _ ω)
          have hH0 : 0 ≤ H ω := exproj_shellPsi_nonneg _ _ _ _ ω
          have hγ1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (hle.trans (min_le_right _ _))
          rw [mul_left_comm (ENNReal.ofReal κ')]
          refine mul_le_mul' le_rfl (h2.trans ((mul_le_mul' h1
            (ENNReal.rpow_le_rpow hAx (by norm_num))).trans ?_))
          rw [mul_right_comm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have e1 : (A * (3 : ℝ) ^ (d * N : ℝ) * Real.exp (-x)) ^ (1 / 5 : ℝ) =
              A ^ (1 / 5 : ℝ) * (3 : ℝ) ^ (d * N / 5 : ℝ) * Real.exp (-(x / 5)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA (by positivity),
              ← Real.rpow_mul (by norm_num), ← Real.exp_mul]
            congr 3 <;> ring
          have e2 : (3 : ℝ) ^ (-(d * N / 5 : ℝ)) * (3 : ℝ) ^ (d * N / 5 : ℝ) = 1 := by
            rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
          have h3 : Real.sqrt γ * H ω ≤ Kh := (mul_le_of_le_one_left hH0 hγ1).trans hKh
          rw [e1]
          calc _ = ((3 : ℝ) ^ (-(d * N / 5 : ℝ)) * (3 : ℝ) ^ (d * N / 5 : ℝ)) *
                (C₁ * A ^ (1 / 5 : ℝ) * (3 : ℝ) ^ (γ * N) * Real.exp (-(x / 5)) * Z ω ^ 4 *
                  (1 + Real.sqrt γ * H ω) ^ 18 * Real.exp (c₂ * H ω ^ 2)) := by ring
            _ ≤ κ' := by
                rw [e2, one_mul]
                have h4 : Real.exp (c₂ * H ω ^ 2) ≤ Real.exp (c₂ * Kh ^ 2) :=
                  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hKh 2) hc₂.le)
                have h5 : (1 + Real.sqrt γ * H ω) ^ 18 ≤ (1 + Kh) ^ 18 :=
                  pow_le_pow_left₀ (by positivity) (by linarith) 18
                have h6 : Z ω ^ 4 ≤ Kz ^ 4 := pow_le_pow_left₀ hZ0 hKz 4
                have h7 : 0 ≤ Kz ^ 4 := by positivity
                have h8 : (0 : ℝ) ≤ (1 + Kh) ^ 18 := (by positivity : (0 : ℝ) ≤ _).trans h5
                simp only [κ']
                gcongr
        · simp [Set.indicator_of_notMem hω]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_condLExp h𝒢
          (completedLaw M) fun ω ↦ W ω * B.indicator 1 ω * viscousMeasure M ω none (exreplAnnulus c i)]
        exact congrArg _ (lintegral_congr_ae (wtCondLExp_mul_of_measurable h𝒢 hWB hAm)).symm

end ScalarMultifractal.One.Diff.Moments
