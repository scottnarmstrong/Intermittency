module

public import AZCondensed.TwoLevel.Comparison.Admissibility
public import AZCondensed.Frozen.Defs.twoLevelDifference
public import AZCondensed.Frozen.Defs.twoLevelFreshDifference
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import AZCondensed.TwoLevel.Comparison.Range
import AZCondensed.TwoLevel.Comparison.Moments
import AZCondensed.Model.Solution.SlopeLinearity
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! # The oscillation of the comparison residual on the middle cube -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (continuous_vecNorm)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem moment_of_slope_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hX₀ : ∀ ω, 0 ≤ X ω) {q : ℝ} (hq : 0 < q) :
    (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ q ∂μ) ^ (1 / q) = eLpNorm X (ENNReal.ofReal q) μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq]) ENNReal.ofReal_ne_top hX,
    ENNReal.toReal_ofReal hq.le]
  congr 1
  apply lintegral_congr
  intro ω
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hX₀ ω)]

private theorem top_oscillation_sub_le {S : Set (Vec d)} [IsFiniteMeasure (volume.restrict S)]
    (j : ℤ) {u v : Vec d → ℝ} (hu : MemL2On S u) (hv : MemL2On S v) :
    oscillationScaled j S (u - v) ≤ oscillationScaled j S u + oscillationScaled j S v := by
  rw [oscillationScaled, oscillationScaled, oscillationScaled, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (oscillation_sub_le (hu.integrable one_le_two) (hv.integrable one_le_two)
      (hu.sub (memLp_const _)) (hv.sub (memLp_const _)).neg) (by positivity)

/-- Proposition 7.3 (top defect). At the middle scale, the weighted oscillation of the residual
difference is bounded by the sum of the two comparison oscillations at separation at least Jh. -/
theorem twoLevel_top_defect_of_inputs (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (fresh_moments : ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
    ∀ q : ℝ, 1 ≤ q →
    let L : ℤ := m - g
    let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
      Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
    AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g))
    (fresh_sum :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη Cζ : ℝ), 1 ≤ A → 1 ≤ Cη → 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    let μ := M.P.toMeasure.completion
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) →
      Measurable[sigmaLE M L] ζ → (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ t) →
    ∀ (z x : Vec d) (m j : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
      3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) →
      ((x ∈ cube z (m - 2) ∧ L ≤ j ∧ j < m) ∨ (x = z ∧ j = m)) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
      (∫⁻ ω, (ENNReal.ofReal (vecNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
    let w := fun ω y ↦ harmonicCubeFun M z m ω (η ω) y -
      freshSolutionFun M z m (m - L).toNat ω ξ y - vecDot (η ω - ξ) y
    let Y := fun ω ↦ ENNReal.ofReal (oscillationScaled j (cube x j) (w ω))
    AEMeasurable Y μ ∧
    (∫⁻ ω, ENNReal.ofReal (ζ ω) * (Y ω) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / J) +
        C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ Cζ : ℝ, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k' ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let μ := M.P.toMeasure.completion
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) → Measurable[sigmaLE M c] ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ (4 * p)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p → ∀ ξ : Vec d, vecNorm ξ = 1 →
    (∫⁻ ω, ENNReal.ofReal (ζ ω) *
      (ENNReal.ofReal (oscillationScaled L₁ (cube z L₁)
        (twoLevelDifference M m L₁ z ω ξ - twoLevelFreshDifference M m L₁ c z ω ξ))) ^ q
      ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (p * q)) := by
  classical
  obtain ⟨Cₐ, hCₐ, Cη, δₐ, hCη, hδₐ, _, Hₐ⟩ :=
    twoLevel_admissibility_of_inputs (d := d) J hJ cstar hcstar fresh_moments
  obtain ⟨Cₛ, hCₛ, Hₛ⟩ := fresh_sum
  obtain ⟨δ, hδ, Hδ⟩ := exists_twoLevel_scale_bounds J (by omega)
  let C₀ := max Cₐ Cₛ
  have hc : max 256 (3 * (J : ℝ)) ≤ C₀ := hCₐ.trans (le_max_left ..)
  have hc256 := (le_max_left 256 (3 * (J : ℝ))).trans hc
  have hc₀ : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le hc256
  have heₐ : C₀⁻¹ ≤ Cₐ⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans hCₐ))
    (le_max_left ..)
  have heₛ : C₀⁻¹ ≤ Cₛ⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans hCₛ))
    (le_max_right ..)
  refine ⟨C₀, hc, ?_⟩
  intro Cζ hCζ
  obtain ⟨D, δₛ, hD, hδₛ, _, Hₛ⟩ := Hₛ 4 Cη Cζ (by norm_num) hCη hCζ
  let δ₀ := min (min δₐ δₛ) (min δ (1 / 4))
  refine ⟨8 * D, min δ₀ C₀⁻¹, by linarith only [hD],
    lt_min (lt_min (lt_min hδₐ hδₛ) (lt_min hδ (by norm_num))) (inv_pos.mpr hc₀),
    min_le_right .., ?_⟩
  intro γ hγ hγmax p hp hpγ M hs hr n m L c hc hmL hLc hmc k hk k' hk' z μ ζ hζ hζm hζ₁ hζ₂ q hq hqt ξ hξ
  have hγ₀ : γ ≤ δ₀ := hγmax.trans (min_le_left ..)
  obtain ⟨hh, _, _, hdec⟩ := Hδ γ hγ (hγ₀.trans (min_le_right ..)) p hp
    (hpγ.trans (inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 256).trans hc256)))
  have hh' : (1 : ℝ) ≤ blockLength γ := by exact_mod_cast hh
  have hγₐ : γ ≤ δₐ := hγ₀.trans ((min_le_left ..).trans (min_le_left ..))
  have hγₛ : γ ≤ δₛ := hγ₀.trans ((min_le_left ..).trans (min_le_right ..))
  obtain ⟨hη, hdev, hzero, hmc₁, hLc₁, hLc₃, hgap, hz, _, _, hS, _⟩ :=
    Hₐ γ hγ hγₐ p hp (hpγ.trans heₐ) M hs hr n m L c hc hmL hLc hmc k hk k' hk' ξ hξ
  let η := fun ω ↦ matVecMul (freshPairMatrix M 0 z m L ω) ξ
  let t := 4 * p
  have ht : 0 < t := by dsimp [t]; positivity
  have hζ₂' : (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ t) := by
    simpa only [ENNReal.rpow_ofNat] using hζ₂
  let S := cube z L
  let u := fun ω y ↦ harmonicCubeFun M 0 m ω ξ y -
    freshSolutionFun M 0 m (m - c).toNat ω ξ y - vecDot (ξ - ξ) y
  let v := fun ω y ↦ harmonicCubeFun M z L ω (η ω) y -
    freshSolutionFun M z L (L - c).toNat ω ξ y - vecDot (η ω - ξ) y
  have hmη : AEStronglyMeasurable η M.P.toMeasure := hη
  have hmdev : AEStronglyMeasurable (fun ω ↦ vecNorm (η ω - ξ)) M.P.toMeasure :=
    continuous_vecNorm.comp_aestronglyMeasurable (hmη.sub aestronglyMeasurable_const)
  have hdev' :
      (∫⁻ ω, (ENNReal.ofReal (vecNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) := by
    rw [moment_of_slope_le hmdev (fun _ ↦ vecNorm_nonneg _) (q := 32 * t) (mul_pos (by norm_num) ht)]
    rw [show 32 * t = 128 * p from by dsimp [t]; ring]
    exact hdev.trans (ENNReal.ofReal_le_ofReal (by dsimp [t]; gcongr; linarith only [hp]))
  have hdev₀ :
      (∫⁻ ω, (ENNReal.ofReal (vecNorm (ξ - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) := by
    rw [moment_of_slope_le aestronglyMeasurable_const (fun _ ↦ vecNorm_nonneg _)
      (mul_pos (by norm_num) ht), show 32 * t = 128 * p from by dsimp [t]; ring, hzero]
    exact zero_le
  have H := Hₛ γ hγ hγₛ p hp (hpγ.trans heₛ) M hs hr c q t hq hqt le_rfl ζ hζ hζm hζ₁ hζ₂'
  obtain ⟨huₘ, hu⟩ := H 0 z m L hmc₁ hmc hgap (Or.inl ⟨hz, by omega, by omega⟩)
    (fun _ ↦ ξ) aemeasurable_const ξ hξ hdev₀
  obtain ⟨hvₘ, hv⟩ := H z z L L hLc₁ hLc₃ hgap (Or.inr ⟨rfl, rfl⟩) η hη.aemeasurable ξ hξ hdev'
  let Y : Fin 2 → (ℤ → ShellField d) → ℝ≥0∞ :=
    ![fun ω ↦ ENNReal.ofReal (oscillationScaled L S (u ω)),
      fun ω ↦ ENNReal.ofReal (oscillationScaled L S (v ω))]
  let f := fun ω ↦ twoLevelDifference M m L z ω ξ - twoLevelFreshDifference M m L c z ω ξ
  have he (ω : ℤ → ShellField d) : f ω = u ω - v ω := by
    funext x
    change harmonicCubeFun M 0 m ω ξ x - harmonicCubeFun M z L ω (η ω) x -
      (freshSolutionFun M 0 m (m - c).toNat ω ξ x - freshSolutionFun M z L (L - c).toNat ω ξ x -
        vecDot (η ω - ξ) x) = u ω x - v ω x
    dsimp only [u, v, Pi.sub_apply]
    rw [sub_self, vecDot_zero_left]
    ring
  have huL (ω : ℤ → ShellField d) : MemL2On S (u ω) :=
    memL2On_mono hS (((harmonicCubeFun_memLp M 0 m ω ξ).sub
      ((vecDot_memLp_cube ξ 0 m).add (Lp.memLp _))).sub (vecDot_memLp_cube _ 0 m))
  have hvL (ω : ℤ → ShellField d) : MemL2On S (v ω) :=
    ((harmonicCubeFun_memLp M z L ω (η ω)).sub
      ((vecDot_memLp_cube ξ z L).add (Lp.memLp _))).sub (vecDot_memLp_cube _ z L)
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z L).2.1.measure_lt_top.ne
  have hpoint ω : ENNReal.ofReal (oscillationScaled L S (f ω)) ≤ ∑ j : Fin 2, Y j ω := by
    rw [he, Fin.sum_univ_two]
    change _ ≤ ENNReal.ofReal (oscillationScaled L S (u ω)) + ENNReal.ofReal (oscillationScaled L S (v ω))
    rw [← ENNReal.ofReal_add (oscillationScaled_nonneg _ _ _) (oscillationScaled_nonneg _ _ _)]
    exact ENNReal.ofReal_le_ofReal (top_oscillation_sub_le L (huL ω) (hvL ω))
  have hζm' : AEMeasurable (fun ω ↦ ENNReal.ofReal (ζ ω)) μ := by
    apply Measurable.aemeasurable
    apply Measurable.ennreal_ofReal
    refine hζm.mono (sup_le ?_ ?_) le_rfl
    · exact fun E hE ↦ (Cutoff.shellIndexSigma_le_borel _ E hE).nullMeasurableSet
    · exact MeasurableSpace.generateFrom_le fun E hE ↦ NullMeasurableSet.of_null hE
  have hTri := weightedMoment_le_finset_sum
    (Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure) (μ := μ) hζm' (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    hq Finset.univ Y (fun j _ ↦ by fin_cases j <;> first | exact huₘ | exact hvₘ) hpoint
  rw [Fin.sum_univ_two] at hTri
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hsep : (blockLength γ : ℝ) ≤ ((L - c : ℤ) : ℝ) / J := by
    rw [le_div_iff₀ hJp]
    exact_mod_cast (show blockLength γ * (J : ℤ) ≤ L - c by simpa only [mul_comm] using hLc)
  have hdecay : (3 : ℝ) ^ (-((L - c : ℤ) : ℝ) / J) ≤ Real.sqrt γ := by
    calc
      _ ≤ (3 : ℝ) ^ (-(blockLength γ : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [neg_div]
        linarith only [hsep]
      _ = (3 : ℝ) ^ (-blockLength γ) := by rw [← Real.rpow_intCast, Int.cast_neg]
      _ ≤ _ := hdec
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  let E := (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (p * q)
  have hlead : Real.sqrt (t * γ) * (3 : ℝ) ^ (-((L - c : ℤ) : ℝ) / J) ≤ 2 * E := by
    refine (mul_le_mul_of_nonneg_left hdecay (Real.sqrt_nonneg _)).trans ?_
    have heq : Real.sqrt (t * γ) * Real.sqrt γ = 2 * γ * Real.sqrt p := by
      calc
        _ = 2 * Real.sqrt p * (Real.sqrt γ * Real.sqrt γ) := by
          dsimp [t]
          rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4,
            Real.sqrt_mul (by linarith only [hp])]
          ring
        _ = _ := by rw [Real.mul_self_sqrt hγ.le]; ring
    rw [heq]
    have hpow : 1 ≤ (blockLength γ : ℝ) ^ 4 := one_le_pow₀ hh'
    have hroot : Real.sqrt p ≤ Real.sqrt (p * q) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (by linarith only [hp]) hq)
    dsimp only [E]
    calc
      _ ≤ 2 * γ * Real.sqrt (p * q) := by gcongr
      _ ≤ _ := by
        simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_right hpow (show 0 ≤ 2 * γ * Real.sqrt (p * q) by positivity)
  have htail : Real.sqrt (t * q) = 2 * Real.sqrt (p * q) := by
    dsimp [t]
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hb : D * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((L - c : ℤ) : ℝ) / J) +
      D * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q) ≤ 4 * D * E := by
    rw [mul_assoc D, htail]
    have h := mul_le_mul_of_nonneg_left hlead (show 0 ≤ D by linarith only [hD])
    dsimp only [E] at h ⊢
    linarith only [h]
  refine hTri.trans ((add_le_add (hu.trans (ENNReal.ofReal_le_ofReal hb))
    (hv.trans (ENNReal.ofReal_le_ofReal hb))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [E]
  ring

end AZCondensed.TwoLevel
