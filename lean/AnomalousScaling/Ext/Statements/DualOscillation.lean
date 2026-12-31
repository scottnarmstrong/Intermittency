module

public import AnomalousScaling.Ext.Statements.BesovProduct
public import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLp
public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDual
import AnomalousScaling.Ext.Statements.GradientProduct
import AnomalousScaling.Ext.Statements.PoissonGradient
import AnomalousScaling.Ext.Statements.ScaleData
import AnomalousScaling.Ext.Statements.ScalePairing
import AnomalousScaling.Ext.Statements.TruncatedPower
import Homogenization.Sobolev.Fractional.ShellGeometry

/-!
# Zero-trace functions and the negative fractional norm of the gradient

For `1 < p < ∞`, `0 < s ≤ 1/2` and `u ∈ H¹₀(□_m)`, the norm of `u` in `L^p` and its seminorm in
`B^{1-s}_{p,p}(□_m)` are at most `C(p, d) s⁻¹ ‖∇u‖_{W^{-s,p}(□_m)}`, with the power
`3^{(1-s)m}` for the first. The proof tests with the dual functions of the truncated oscillations at all scales.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- Removing the truncation. -/
private theorem tendsto_lintegral_min {α : Type*} [MeasurableSpace α] {ν : Measure α} {v : α → ℝ}
    (hv : AEStronglyMeasurable v ν) {r : ℝ} (hr : 0 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (min |v x| n) ^ r ∂ν) Filter.atTop
      (nhds (∫⁻ x, ‖v x‖ₑ ^ r ∂ν)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_) (Filter.Eventually.of_forall
    fun x n k hnk ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((continuous_abs.measurable.comp_aemeasurable hv.aemeasurable).min
      aemeasurable_const).ennreal_ofReal.pow_const _
  · exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (min_le_min le_rfl (Nat.cast_le.2 hnk))) hr
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge |v x|
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    rw [min_eq_left (hn₀.trans (Nat.cast_le.2 hn)), Real.enorm_eq_ofReal_abs]

private theorem memLp_two (Q : TriadicCube d) (u : H1Function (openCubeSet Q)) :
    MemLp (fun x ↦ u x) 2 (normalizedCubeMeasure Q) := by
  rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  exact u.memL2.smul_measure ENNReal.ofReal_ne_top

/-- The norm of a zero-trace function in `L^p`. -/
theorem exists_eLpNorm_zeroTrace_le_smoothDual (d : ℕ) [NeZero d] (p : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (s : FractionalOrder), s.1 ≤ 1 / 2 →
      ∀ (u : H10Function (openCubeSet (originCube d m)))
        (G : CubeEuclideanLpField (originCube d m) FiniteLpExponent.two),
        G.toField = u.toH1Function.grad →
        cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G ≠ ∞ →
        eLpNorm (fun x ↦ u.toH1Function x) p.exponent (normalizedCubeMeasure (originCube d m)) ≤
          ENNReal.ofReal (C / s.1 * cubeScaleFactor (originCube d m) ^ (1 - s.1)) *
            cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ofReal_abs_sum_integral_mul_le d p
  obtain ⟨C₂, hC₂, h₂⟩ := exists_eLpNorm_zeroTrace_le_grad d p
  refine ⟨C₁ * (1 + C₂), by positivity, fun m s hs2 u G hG hD ↦ ?_⟩
  have hs := s.2.1
  have hconj := holderConjugate_toReal p
  set r := p.exponent.toReal with hr
  set r' := p.conjugate.exponent.toReal with hr'
  have hL := Gagliardo.cubeScaleFactor_pos' (originCube d m)
  set L := cubeScaleFactor (originCube d m) with hLdef
  set μ := normalizedCubeMeasure (originCube d m) with hμ
  set D := cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G
  have hprob : IsProbabilityMeasure μ := ⟨normalizedCubeMeasure_apply_univ _⟩
  have hum : AEStronglyMeasurable (fun x ↦ u.toH1Function x) μ :=
    (memLp_two _ u.toH1Function).aestronglyMeasurable
  have hlim := (ENNReal.continuous_rpow_const (y := r⁻¹)).tendsto _ |>.comp
    (tendsto_lintegral_min hum hconj.nonneg)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans p.one_lt).ne' p.lt_top.ne hum,
    one_div]
  refine le_of_tendsto' hlim fun n ↦ ?_
  simp only [Function.comp_apply]
  set A := ∫⁻ x, ENNReal.ofReal (min |u.toH1Function x| n) ^ r ∂μ with hA
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAtop : A ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal n ^ r)
      (ENNReal.rpow_ne_top_of_nonneg hconj.nonneg ENNReal.ofReal_ne_top) ?_
    refine (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hconj.nonneg).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  set f : Vec d → ℝ := fun x ↦ truncatedPower r n (u.toH1Function x) with hf
  have hfm : AEStronglyMeasurable f μ :=
    ((measurable_truncatedPower r n).comp_aemeasurable hum.aemeasurable).aestronglyMeasurable
  have hfb : ∀ t, MemLp f t μ := fun t ↦ MemLp.of_bound hfm ((n : ℝ) ^ (r - 1))
    (Filter.Eventually.of_forall fun x ↦ abs_truncatedPower_le hconj.lt hn _)
  have hfn : eLpNorm f p.conjugate.exponent μ = A ^ r'⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans p.conjugate.one_lt).ne'
      p.conjugate.lt_top.ne hfm, one_div]
    refine congrArg (· ^ r'⁻¹) (lintegral_congr fun x ↦ ?_)
    exact enorm_truncatedPower_rpow hconj hn _
  have hAr : A ^ r'⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hconj.symm.nonneg) hAtop
  have hpos : ∀ x, 0 ≤ f x * u.toH1Function x := fun x ↦
    (Real.rpow_nonneg (le_min (abs_nonneg _) hn) _).trans
      (rpow_min_le_truncatedPower_mul hconj.lt hn _)
  have hAle : A ≤ ENNReal.ofReal |∫ x, f x * u.toH1Function x ∂μ| := by
    have hint : Integrable (fun x ↦ f x * u.toH1Function x) μ :=
      ((memLp_two _ u.toH1Function).integrable (by norm_num)).bdd_mul (c := (n : ℝ) ^ (r - 1)) hfm
        (Filter.Eventually.of_forall fun x ↦ abs_truncatedPower_le hconj.lt hn _)
    rw [abs_of_nonneg (integral_nonneg hpos), ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall hpos)]
    refine lintegral_mono fun x ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (le_min (abs_nonneg _) hn) hconj.nonneg]
    exact ENNReal.ofReal_le_ofReal (rpow_min_le_truncatedPower_mul hconj.lt hn _)
  set K := ENNReal.ofReal ((1 + C₂) * L ^ (1 - s.1)) with hK
  have hLs : L ^ (s.1 - 1) * L ^ (1 - s.1) = 1 := by
    rw [← Real.rpow_add hL, sub_add_sub_cancel, sub_self, Real.rpow_zero]
  have hLs' : L ^ s.1 * L ^ (1 - s.1) = L := by
    rw [← Real.rpow_add hL, add_sub_cancel, Real.rpow_one]
  have h3 := h₁ m s hs2 u G hG hD 1 (fun _ ↦ f) (fun _ ↦ K * A ^ r'⁻¹)
    (fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAr) (fun _ _ ↦ hfb 2) (fun _ _ ↦ hfb _)
    (fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      rw [pow_zero, div_one, hfn, ← mul_assoc, hK, ← ENNReal.ofReal_mul (by positivity)]
      refine le_mul_of_one_le_left bot_le ?_
      rw [ENNReal.one_le_ofReal]
      calc (1 : ℝ) ≤ (1 + C₂) * (L ^ (s.1 - 1) * L ^ (1 - s.1)) := by rw [hLs]; linarith
        _ = _ := by ring)
    (fun k hk z ↦ by
      obtain rfl : k = 0 := by omega
      have : ENNReal.HolderConjugate p.conjugate.exponent p.exponent := p.holderConjugate.symm
      have hzm : AEStronglyMeasurable (fun x ↦ z.toH1Function x) μ :=
        (memLp_two _ z.toH1Function).aestronglyMeasurable
      have h4 : ENNReal.ofReal |∫ x, f x * z.toH1Function x ∂μ| ≤
          A ^ r'⁻¹ * eLpNorm (fun x ↦ z.toH1Function x) p.exponent μ := by
        rw [← hfn, ← Real.enorm_eq_ofReal_abs]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        refine (eLpNorm_one_eq_lintegral_enorm (hfm.mul hzm)).ge.trans ?_
        exact eLpNorm_smul_le_mul_eLpNorm (p := p.conjugate.exponent) (q := p.exponent) (r := 1)
          hfm hzm
      refine h4.trans ((mul_le_mul_right (h₂ m z) _).trans ?_)
      rw [pow_zero, div_one, ← mul_assoc, ← mul_assoc, hK, ← ENNReal.ofReal_mul (by positivity),
        mul_comm (A ^ r'⁻¹)]
      refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
      calc C₂ * L ≤ (1 + C₂) * (L ^ s.1 * L ^ (1 - s.1)) := by
            rw [hLs']
            gcongr
            linarith
        _ = _ := by ring)
  simp only [Finset.sum_range_one] at h3
  rw [ENNReal.rpow_rpow_inv hconj.symm.ne_zero] at h3
  refine (rpow_inv_le_of_le_mul_rpow hconj hAtop ((hAle.trans h3).trans_eq
    (mul_assoc _ _ _).symm)).trans (le_of_eq ?_)
  rw [hK, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The truncated oscillations at the first `J` scales. -/
private theorem exists_sum_truncatedOscillationMean_le (d : ℕ) [NeZero d] (p : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (s : FractionalOrder), s.1 ≤ 1 / 2 →
      ∀ (u : H10Function (openCubeSet (originCube d m)))
        (G : CubeEuclideanLpField (originCube d m) FiniteLpExponent.two),
        G.toField = u.toH1Function.grad →
        cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G ≠ ∞ →
        ∀ (J : ℕ) (M : ℝ), 0 ≤ M →
          ∑ j ∈ Finset.range J,
              ENNReal.ofReal ((cubeScaleFactor (originCube d m) / 3 ^ j) ^ (-(1 - s.1))) ^
                  p.exponent.toReal *
                truncatedOscillationMean (originCube d m) j p.exponent.toReal M
                  (fun x ↦ u.toH1Function x) ≤
            (ENNReal.ofReal (C / s.1) *
              cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G) ^
                p.exponent.toReal := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ofReal_abs_sum_integral_mul_le d p
  obtain ⟨C₂, hC₂, h₂⟩ := exists_scaleDatum d p
  refine ⟨C₁ * C₂, by positivity, fun m s hs2 u G hG hD J M hM ↦ ?_⟩
  have hs := s.2.1
  have hconj := holderConjugate_toReal p
  have hL := Gagliardo.cubeScaleFactor_pos' (originCube d m)
  choose f hfb hfA hf0 hfn hfz using fun j ↦ h₂ m j u.toH1Function M hM
  set r := p.exponent.toReal with hr
  set r' := p.conjugate.exponent.toReal with hr'
  set L := cubeScaleFactor (originCube d m) with hLdef
  set μ := normalizedCubeMeasure (originCube d m) with hμ
  set D := cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G
  set A : ℕ → ℝ≥0∞ := fun j ↦ truncatedOscillationMean (originCube d m) j r M
    (fun x ↦ u.toH1Function x) with hA
  have hAtop : ∀ j, A j ≠ ∞ := fun j ↦ truncatedOscillationMean_ne_top _ j hconj.nonneg M _
  have hr0' : 0 ≤ r'⁻¹ := inv_nonneg.2 hconj.symm.nonneg
  have hl : ∀ j : ℕ, 0 < L / 3 ^ j := fun j ↦ by positivity
  -- the weights
  set κ : ℕ → ℝ := fun j ↦ ((L / 3 ^ j) ^ (-(1 - s.1))) ^ r with hκ
  have hκ0 : ∀ j, 0 < κ j := fun j ↦ Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hl j) _) _
  have hκ' : ∀ j, ENNReal.ofReal ((L / 3 ^ j) ^ (-(1 - s.1))) ^ r = ENNReal.ofReal (κ j) :=
    fun j ↦ ENNReal.ofReal_rpow_of_nonneg (Real.rpow_pos_of_pos (hl j) _).le hconj.nonneg
  have hκr : ∀ j, ((L / 3 ^ j) ^ (1 - s.1) * κ j) ^ r' = κ j := by
    intro j
    simp only [hκ]
    rw [← Real.rpow_mul (hl j).le, ← Real.rpow_add (hl j), ← Real.rpow_mul (hl j).le]
    congr 1
    have h3 : r * r' = r + r' := hconj.mul_eq_add
    linear_combination -(1 - s.1) * h3
  set b : ℕ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal C₂ * (ENNReal.ofReal ((L / 3 ^ j) ^ (1 - s.1) * κ j) * A j ^ r'⁻¹) with hb
  have hbtop : ∀ j, b j ≠ ∞ := fun j ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0' (hAtop j)))
  have hbr : ∀ j, b j ^ r' = ENNReal.ofReal C₂ ^ r' * (ENNReal.ofReal (κ j) * A j) := by
    intro j
    have h3 : 0 ≤ (L / 3 ^ j) ^ (1 - s.1) * κ j :=
      mul_nonneg (Real.rpow_pos_of_pos (hl j) _).le (hκ0 j).le
    simp only [hb]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hconj.symm.nonneg,
      ENNReal.mul_rpow_of_nonneg _ _ hconj.symm.nonneg, ENNReal.rpow_inv_rpow hconj.symm.ne_zero,
      ENNReal.ofReal_rpow_of_nonneg h3 hconj.symm.nonneg, hκr]
  -- the functional
  have h3 := h₁ m s hs2 u G hG hD J (fun j x ↦ κ j * f j x) b hbtop
    (fun j _ ↦ (hfb j 2).const_mul _) (fun j _ ↦ (hfb j _).const_mul _)
    (fun j _ ↦ by
      have h4 : eLpNorm (fun x ↦ κ j * f j x) p.conjugate.exponent μ =
          ENNReal.ofReal (κ j) * eLpNorm (f j) p.conjugate.exponent μ := by
        have := eLpNorm_const_smul (κ j) (f j) p.conjugate.exponent μ
        rwa [Real.enorm_eq_ofReal (hκ0 j).le] at this
      rw [h4]
      refine (mul_le_mul_right (hfn j) _).trans (le_of_eq ?_)
      have h5 : (L / 3 ^ j) ^ (s.1 - 1) * ((L / 3 ^ j) ^ (1 - s.1) * κ j) = κ j := by
        rw [← mul_assoc, ← Real.rpow_add (hl j), sub_add_sub_cancel, sub_self, Real.rpow_zero,
          one_mul]
      simp only [hb]
      conv_lhs => rw [← h5]
      rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hl j) _).le]
      ring)
    (fun j _ z ↦ by
      have h4 : ∫ x, κ j * f j x * z.toH1Function x ∂μ =
          κ j * ∫ x, f j x * z.toH1Function x ∂μ := by
        simp only [mul_assoc]
        exact integral_const_mul _ _
      rw [h4, abs_mul, abs_of_pos (hκ0 j), ENNReal.ofReal_mul (hκ0 j).le]
      refine (mul_le_mul_right (hfz j z) _).trans (le_of_eq ?_)
      have h5 : (L / 3 ^ j) ^ s.1 * ((L / 3 ^ j) ^ (1 - s.1) * κ j) = (L / 3 ^ j) * κ j := by
        rw [← mul_assoc, ← Real.rpow_add (hl j), add_sub_cancel, Real.rpow_one]
      simp only [hb]
      rw [ENNReal.ofReal_mul hC₂.le]
      calc _ = ENNReal.ofReal C₂ * (ENNReal.ofReal (L / 3 ^ j) * ENNReal.ofReal (κ j)) *
            A j ^ r'⁻¹ * eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x))
              p.exponent μ := by ring
        _ = _ := by
            rw [← ENNReal.ofReal_mul (hl j).le, ← h5,
              ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hl j) _).le]
            ring)
  simp only [hκ']
  set X := ∑ j ∈ Finset.range J, ENNReal.ofReal (κ j) * A j with hX
  have hXtop : X ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hAtop j)
  have hXle : X ≤ ENNReal.ofReal |∑ j ∈ Finset.range J,
      ∫ x, κ j * f j x * u.toH1Function x ∂μ| := by
    have h4 : ∀ j, ∫ x, κ j * f j x * u.toH1Function x ∂μ =
        κ j * ∫ x, f j x * u.toH1Function x ∂μ := fun j ↦ by
      simp only [mul_assoc]
      exact integral_const_mul _ _
    have h5 : ∀ j ∈ Finset.range J, 0 ≤ κ j * ∫ x, f j x * u.toH1Function x ∂μ := fun j _ ↦
      mul_nonneg (hκ0 j).le (hf0 j)
    simp only [h4]
    rw [abs_of_nonneg (Finset.sum_nonneg h5), ENNReal.ofReal_sum_of_nonneg h5]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [ENNReal.ofReal_mul (hκ0 j).le]
    exact mul_le_mul_right (hfA j) _
  have hroot : (∑ j ∈ Finset.range J, b j ^ r') ^ r'⁻¹ = ENNReal.ofReal C₂ * X ^ r'⁻¹ := by
    simp only [hbr]
    rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hr0',
      ENNReal.rpow_rpow_inv hconj.symm.ne_zero]
  rw [hroot, ← mul_assoc] at h3
  have h6 := rpow_inv_le_of_le_mul_rpow hconj hXtop (hXle.trans h3)
  rw [ENNReal.rpow_inv_le_iff hconj.pos] at h6
  refine h6.trans (le_of_eq (congrArg (· ^ r) ?_))
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The seminorm of a zero-trace function in `B^{1-s}_{p,p}`. -/
theorem exists_overlapBesovSeminorm_zeroTrace_le_smoothDual (d : ℕ) [NeZero d]
    (p : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (s : FractionalOrder), s.1 ≤ 1 / 2 →
      ∀ (u : H10Function (openCubeSet (originCube d m)))
        (G : CubeEuclideanLpField (originCube d m) FiniteLpExponent.two),
        G.toField = u.toH1Function.grad →
        cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G ≠ ∞ →
        overlapBesovSeminorm (originCube d m) (1 - s.1) p.exponent p.exponent
            (fun x ↦ u.toH1Function x) ≤
          ENNReal.ofReal (C / s.1) *
            cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G := by
  obtain ⟨C, hC, h⟩ := exists_sum_truncatedOscillationMean_le d p
  refine ⟨C, hC, fun m s hs2 u G hG hD ↦ ?_⟩
  have hconj := holderConjugate_toReal p
  have h0 : p.exponent ≠ 0 := (zero_lt_one.trans p.one_lt).ne'
  rw [overlapBesovSeminorm, seqNorm, ite_eq_right p.lt_top.ne, ENNReal.rpow_inv_le_iff hconj.pos]
  refine ENNReal.tsum_le_of_sum_range_le fun J ↦ ?_
  have hum : ∀ j, ∀ S ∈ ScalarOverlap.centersAtDepth (originCube d m) j,
      AEStronglyMeasurable (fun x ↦ u.toH1Function x -
        ∫ y, u.toH1Function y ∂ScalarOverlap.normalizedCubeMeasure S)
        (ScalarOverlap.normalizedCubeMeasure S) := by
    intro j S hS
    have h1 := u.toH1Function.memL2.aestronglyMeasurable
    rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet] at h1
    exact ((h1.mono_measure (Measure.restrict_mono
      (ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS) le_rfl)).smul_measure _).sub
        aestronglyMeasurable_const
  have hlim : ∀ j ∈ Finset.range J, Filter.Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((cubeScaleFactor (originCube d m) / 3 ^ j) ^ (-(1 - s.1))) ^
          p.exponent.toReal *
        truncatedOscillationMean (originCube d m) j p.exponent.toReal n
          (fun x ↦ u.toH1Function x)) Filter.atTop
      (nhds ((exactOverlapDepthWeight (originCube d m) (1 - s.1) j *
        finsetMeanNorm (ScalarOverlap.centersAtDepth (originCube d m) j) p.exponent
          fun S ↦ overlapOscillation S p.exponent fun x ↦ u.toH1Function x) ^
            p.exponent.toReal)) := by
    intro j _
    rw [exactOverlapDepthWeight_eq, ENNReal.mul_rpow_of_nonneg _ _ hconj.nonneg]
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg hconj.nonneg ENNReal.ofReal_ne_top))
    rw [finsetMeanNorm, ite_eq_right p.lt_top.ne, ENNReal.rpow_inv_rpow hconj.ne_zero]
    refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun S hS ↦ ?_) (Or.inr ?_)
    · rw [overlapOscillation, eLpNorm_eq_lintegral_rpow_enorm_toReal h0 p.lt_top.ne (hum j S hS),
        one_div, ENNReal.rpow_inv_rpow hconj.ne_zero]
      exact tendsto_lintegral_min (hum j S hS) hconj.nonneg
    · exact ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2
        (Finset.card_pos.2 (ScalarOverlap.centersAtDepth_nonempty _ j)).ne')
  exact le_of_tendsto' (tendsto_finsetSum _ hlim) fun n ↦
    h m s hs2 u G hG hD J n (Nat.cast_nonneg n)

end AnomalousScaling
