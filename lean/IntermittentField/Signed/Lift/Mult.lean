module

public import IntermittentField.Signed.Lift.NormSq
public import MatrixChaos.Frozen.Defs.sobolevNormSq
public import MatrixChaos.Frozen.Defs.testSmul
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
import IntermittentField.Signed.Lift.Young
import MatrixChaos.Common.Sobolev.Basic.Test
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Multiplication by a test function on the `H^s` test norm (`s ≥ 0`)

`sobolevNormSq s (χ Φ) ≤ K_{χ,s}² sobolevNormSq s Φ`: the Fourier transform of `χ Φ_{ij}` is the
convolution `𝓕χ * 𝓕Φ_{ij}`, Peetre's inequality `w(ξ)^s ≤ 2^s w(ξ-η)^s w(η)^s` for `w = 1+4π²|ξ|²`,
and Young's inequality `L¹ * L² ⊆ L²` with `w^{s/2} 𝓕χ ∈ L¹` (it is a Schwartz function).
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform MatrixChaos
open scoped ENNReal SchwartzMap

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- Peetre's inequality for the weight `1 + 4π²|ξ|²`. -/
private theorem sglift_peetre {r : ℝ} (hr : 0 ≤ r) (ξ η : E) :
    sglift_w ξ ^ r ≤ 2 ^ r * (sglift_w (ξ - η) ^ r * sglift_w η ^ r) := by
  have h1 : sglift_w ξ ≤ 2 * (sglift_w (ξ - η) * sglift_w η) := by
    have h3 : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by simpa using norm_add_le (ξ - η) η
    have h2 : ‖ξ‖ ^ 2 ≤ 2 * ‖ξ - η‖ ^ 2 + 2 * ‖η‖ ^ 2 := by
      nlinarith [sq_nonneg (‖ξ - η‖ - ‖η‖), norm_nonneg ξ, norm_nonneg (ξ - η), norm_nonneg η]
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg Real.pi)
    have h5 : 0 ≤ Real.pi ^ 2 * Real.pi ^ 2 * (‖ξ - η‖ ^ 2 * ‖η‖ ^ 2) := by positivity
    unfold sglift_w
    nlinarith
  calc _ ≤ (2 * (sglift_w (ξ - η) * sglift_w η)) ^ r := Real.rpow_le_rpow (sglift_w_pos ξ).le h1 hr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (mul_nonneg (sglift_w_pos _).le (sglift_w_pos _).le),
        Real.mul_rpow (sglift_w_pos _).le (sglift_w_pos _).le]

private theorem sglift_W_sq (r : ℝ) (ξ : E) : sglift_W r ξ ^ 2 = sglift_W (2 * r) ξ := by
  unfold sglift_W
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (sglift_w_pos ξ).le _), ← Real.rpow_natCast,
    ← Real.rpow_mul (sglift_w_pos ξ).le]
  norm_num [mul_comm]

private theorem sglift_enorm_mul_le (χ φ : TF d) (ξ : E) :
    ‖𝓕 (fun x : E => ((χ x * φ x : ℝ) : ℂ)) ξ‖ₑ ≤
      ∫⁻ η, ‖𝓕 (fun x : E => (χ x : ℂ)) (ξ - η)‖ₑ * ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ := by
  rw [sglift_fourier_mul]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun η => ?_)
  rw [enorm_mul]

private theorem sglift_pointwise {s : ℝ} (hs : 0 ≤ s) (χ φ : TF d) (ξ : E) :
    sglift_W s ξ * ‖𝓕 (fun x : E => ((χ x * φ x : ℝ) : ℂ)) ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (2 ^ s) *
      (∫⁻ η, sglift_W (s / 2) (ξ - η) * ‖𝓕 (fun x : E => (χ x : ℂ)) (ξ - η)‖ₑ *
        (sglift_W (s / 2) η * ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ)) ^ 2 := by
  have h1 : sglift_W (s / 2) ξ * ‖𝓕 (fun x : E => ((χ x * φ x : ℝ) : ℂ)) ξ‖ₑ ≤
      ENNReal.ofReal (2 ^ (s / 2)) * ∫⁻ η, sglift_W (s / 2) (ξ - η) * ‖𝓕 (fun x : E => (χ x : ℂ)) (ξ - η)‖ₑ *
        (sglift_W (s / 2) η * ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ sglift_W (s / 2) ξ * ∫⁻ η, ‖𝓕 (fun x : E => (χ x : ℂ)) (ξ - η)‖ₑ *
          ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ := mul_le_mul' le_rfl (sglift_enorm_mul_le χ φ ξ)
      _ = ∫⁻ η, sglift_W (s / 2) ξ * (‖𝓕 (fun x : E => (χ x : ℂ)) (ξ - η)‖ₑ *
          ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by
        refine lintegral_mono fun η => ?_
        have hP := sglift_peetre (r := s / 2) (by positivity) ξ η
        have hP' : sglift_W (s / 2) ξ ≤ ENNReal.ofReal (2 ^ (s / 2)) *
            (sglift_W (s / 2) (ξ - η) * sglift_W (s / 2) η) := by
          unfold sglift_W
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sglift_w_pos _).le _),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hP
        calc _ ≤ ENNReal.ofReal (2 ^ (s / 2)) * (sglift_W (s / 2) (ξ - η) * sglift_W (s / 2) η) *
              (‖𝓕 (fun x : E => (χ x : ℂ)) (ξ - η)‖ₑ * ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ) :=
              mul_le_mul' hP' le_rfl
          _ = _ := by ring
  calc _ = (sglift_W (s / 2) ξ * ‖𝓕 (fun x : E => ((χ x * φ x : ℝ) : ℂ)) ξ‖ₑ) ^ 2 := by
        rw [mul_pow, sglift_W_sq]; congr 2; ring
    _ ≤ (ENNReal.ofReal (2 ^ (s / 2)) * _) ^ 2 := pow_le_pow_left' h1 2
    _ = _ := by
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num

private theorem sglift_temperate (r : ℝ) : (fun ξ : E => sglift_w ξ ^ r).HasTemperateGrowth := by
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E r).comp
    (show (fun x : E => (2 * Real.pi) • x).HasTemperateGrowth by fun_prop)
  convert h using 1
  funext x
  dsimp [sglift_w]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  congr 1
  ring

private theorem sglift_a_lt_top {s : ℝ} (χ : TF d) :
    ∫⁻ ζ : E, sglift_W (s / 2) ζ * ‖𝓕 (fun x : E => (χ x : ℂ)) ζ‖ₑ < ⊤ := by
  set S := SchwartzMap.smulLeftCLM ℂ (fun ξ : E => sglift_w ξ ^ (s / 2)) (𝓕 (testSchwartz χ))
  have h := (S.integrable (μ := volume)).2
  refine lt_of_eq_of_lt (lintegral_congr fun ζ => ?_) h
  rw [SchwartzMap.smulLeftCLM_apply_apply (sglift_temperate (s / 2)), enorm_smul, SchwartzMap.fourier_coe,
    testSchwartz_coe]
  rw [Real.enorm_of_nonneg (Real.rpow_nonneg (sglift_w_pos ζ).le _)]

private theorem sglift_entry_le {s : ℝ} (hs : 0 ≤ s) (χ φ : TF d) :
    ∫⁻ ξ, sglift_W s ξ * ‖𝓕 (fun x : E => ((χ x * φ x : ℝ) : ℂ)) ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (2 ^ s) *
      ((∫⁻ ζ : E, sglift_W (s / 2) ζ * ‖𝓕 (fun x : E => (χ x : ℂ)) ζ‖ₑ) ^ 2 *
        ∫⁻ η, sglift_W s η * ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ ^ 2) := by
  have ha : Measurable fun ζ : E => sglift_W (s / 2) ζ * ‖𝓕 (fun x : E => (χ x : ℂ)) ζ‖ₑ :=
    ((sglift_W_cont _).measurable.mul (sglift_fourier_cont χ).enorm.measurable)
  have hb : Measurable fun η : E => sglift_W (s / 2) η * ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ :=
    ((sglift_W_cont _).measurable.mul (sglift_fourier_cont φ).enorm.measurable)
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (2 ^ s) *
        (∫⁻ η, sglift_W (s / 2) (ξ - η) * ‖𝓕 (fun x : E => (χ x : ℂ)) (ξ - η)‖ₑ *
          (sglift_W (s / 2) η * ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ)) ^ 2 :=
        lintegral_mono fun ξ => sglift_pointwise hs χ φ ξ
    _ = ENNReal.ofReal (2 ^ s) * ∫⁻ ξ, (∫⁻ η, sglift_W (s / 2) (ξ - η) *
          ‖𝓕 (fun x : E => (χ x : ℂ)) (ξ - η)‖ₑ *
          (sglift_W (s / 2) η * ‖𝓕 (fun x : E => (φ x : ℂ)) η‖ₑ)) ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ((sglift_young _ _ ha hb).trans_eq ?_)
        congr 1
        refine lintegral_congr fun η => ?_
        rw [mul_pow, sglift_W_sq]
        congr 2
        ring

/-- **Multiplication by a test function** is bounded on the `H^s` test norm, `s ≥ 0`. -/
theorem sglift_normSq_testSmul_le {s : ℝ} (hs : 0 ≤ s) (χ : TF d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Φ : Fin d → Fin d → TF d,
      sobolevNormSq s (testSmul χ Φ) ≤ ENNReal.ofReal K ^ 2 * sobolevNormSq s Φ := by
  refine ⟨Real.sqrt (2 ^ s) * (∫⁻ ζ : E, sglift_W (s / 2) ζ * ‖𝓕 (fun x : E => (χ x : ℂ)) ζ‖ₑ).toReal,
    by positivity, fun Φ => ?_⟩
  have hK : ENNReal.ofReal (Real.sqrt (2 ^ s) * (∫⁻ ζ : E, sglift_W (s / 2) ζ *
      ‖𝓕 (fun x : E => (χ x : ℂ)) ζ‖ₑ).toReal) ^ 2 = ENNReal.ofReal (2 ^ s) *
        (∫⁻ ζ : E, sglift_W (s / 2) ζ * ‖𝓕 (fun x : E => (χ x : ℂ)) ζ‖ₑ) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (sglift_a_lt_top χ).ne]
  rw [hK, sglift_normSq_eq, sglift_normSq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : (fun x : E => ((testSmul χ Φ i j x : ℝ) : ℂ)) = fun x : E => ((χ x * Φ i j x : ℝ) : ℂ) := by
    funext x
    simp [testSmul, mul_comm]
  rw [e]
  exact (sglift_entry_le hs χ (Φ i j)).trans_eq (by ring)

/-- **The multiplier bound** (`sections/07-inviscid.tex:157` and 246–247): for `s ≥ 0` and a test
function `χ` there is `C ≥ 0` with `‖L ∘ (χ ·)‖_{H^{-s}} ≤ C ‖L‖_{H^{-s}}` for every linear
functional `L` on matrix test functions. -/
theorem sglift_testSmul_le {s : ℝ} (hs : 0 ≤ s) (χ : TF d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : (Fin d → Fin d → TF d) → ℝ, IsLinearMap ℝ L →
      sobolevNegNorm s (fun Φ => L (testSmul χ Φ)) ≤ ENNReal.ofReal C * sobolevNegNorm s L := by
  obtain ⟨K, hK, hΦ⟩ := sglift_normSq_testSmul_le hs χ
  refine ⟨K, hK, fun L hL => iSup₂_le fun Φ hΦ1 => ?_⟩
  refine (enorm_le_sobolevNegNorm (s := s) (fun c Φ => by simpa using hL.map_smul c Φ) _).trans ?_
  refine mul_le_mul' ?_ le_rfl
  calc _ ≤ (ENNReal.ofReal K ^ 2 * sobolevNormSq s Φ) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hΦ Φ) (by norm_num)
    _ = ENNReal.ofReal K * sobolevNormSq s Φ ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ ENNReal.ofReal K * 1 := mul_le_mul' le_rfl (ENNReal.rpow_le_one hΦ1 (by norm_num))
    _ = _ := mul_one _

end IntermittentField
