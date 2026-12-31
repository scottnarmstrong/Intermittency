module

public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.sigmaLE
import AZCondensed.Slopes.Conditional.Density
public import AZCondensed.Frozen.Defs.twoLevelSigma
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.maximalHistory
import AZCondensed.Prelim.Grid.Partition
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Slopes.Conditional.Absorption
import AZCondensed.Slopes.Conditional.Ladder
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The slope defect under the observation weight -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

/-- Equation (8.19).
The tilted two-level estimate, with the density from the observation weight,
and the absorption of the logarithmic error. The two-level input is the
statement. The two observation inputs are the Section 7 normalization and second moment. -/
theorem observationTilt_slope_error_of_inputs (d : ℕ) (_hd : 2 ≤ d)
    (p_two_level :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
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
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    let μ := M.P.toMeasure.completion
    let D := fun ω : ℤ → ShellField d ↦
      twoLevelSigma M m L₁ c z z' ω - twoLevelSigmaLin M m L₁ c z z' ω
    AEMeasurable D M.P.toMeasure ∧
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) → Measurable[sigmaLE M c] ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ (4 * p)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))))
    (e_mean_insert : ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (J k : ℕ), 64 ≤ J → 3 * J ≤ k →
      ∀ (n g₀ m L c : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      (∃ i : ℕ, (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m ∧
        (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L ∧
        (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c) →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ (obs : Observation d n),
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ (blockLength γ) (k - 1) →
      ∀ a : Fin d → ℤ,
      let z : Vec d := (3 : ℝ) ^ (c - 2) • fun j ↦ (a j : ℝ)
      (∫⁻ ω, (ENNReal.ofReal (observationTilt M n e' obs p z c ω)) ^ (2 : ℕ) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p)) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let S := fun j ↦ observationMoment M n e' obs p j 0
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    ∀ m L₁ c : ℤ,
    (∃ i : ℕ, scales[i]? = some m ∧ scales[i + 1]? = some L₁ ∧ scales[i + 2]? = some c) →
    ∀ k₁ ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k₂ ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k₁ i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k₂ i : ℝ)
    let P := M.P.toMeasure
    let D := fun ω : ℤ → ShellField d ↦
      twoLevelSigma M m L₁ c z z' ω - twoLevelSigmaLin M m L₁ c z z' ω
    let Z := observationTilt M n e' obs p z' c
    (maximalHistory S n g₀ (blockLength γ) (k - 1) →
      Measurable[sigmaLE M c] Z ∧ Integrable Z P ∧ (∫ ω, Z ω ∂P) = 1) →
    maximalHistory S n g₀ (blockLength γ) (k - 1) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      let f := fun ω ↦ (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q
      let A := (∫⁻ ω, ENNReal.ofReal (1 + Z ω) * f ω ∂P) ^ (1 / q)
      A = (2 : ℝ≥0∞) ^ (1 / q) *
        (∫⁻ ω, ENNReal.ofReal ((1 + Z ω) / 2) * f ω ∂P.completion) ^ (1 / q) ∧
      A ≤ ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))) ∧
      C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q)) ≤
        C * Real.sqrt (q * γ / blockLength γ) := by
  obtain ⟨J₀, hJ₀, hJ⟩ := p_two_level
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ' cstar hcstar
  have hJ64 := hJ₀.trans hJ'
  obtain ⟨Cmom, hCmom, γ₁, hγ₁, hmoment⟩ := e_mean_insert cstar hcstar
  let Cζ : ℝ := max 1 Cmom
  have hCζ : 1 ≤ Cζ := le_max_left _ _
  obtain ⟨C₀, hC₀, H⟩ := hJ J hJ' cstar hcstar
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', H⟩ := H Cζ hCζ
  obtain ⟨δ, hδ, hδ₄, hsmall⟩ := exists_slope_error_absorption
  refine ⟨C₀, hC₀, 2 * C, min δ (min γ₀ γ₁), by linarith,
    lt_min hδ (lt_min hγ₀ hγ₁), ((min_le_right _ _).trans (min_le_left _ _)).trans hγ₀', ?_⟩
  intro γ hγ hγmax p hp hpγ M hM hR n e' he obs g₀ hg₀ hg₁ k hk
  dsimp only
  intro m L₁ c htriple k₁ hk₁ k₂ hk₂ e_slopes_tilt
  have hscales := htriple
  obtain ⟨i, hm, hL, hc⟩ := hscales
  have hγ₄ := (hγmax.trans (min_le_left _ _)).trans hδ₄
  obtain ⟨hcn, hml, hlc, hmc⟩ :=
    threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁ J k hJ64 hk i hm hL hc
  let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k₁ i : ℝ)
  let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k₂ i : ℝ)
  let P := M.P.toMeasure
  let D := fun ω : ℤ → ShellField d ↦
    twoLevelSigma M m L₁ c z z' ω - twoLevelSigmaLin M m L₁ c z z' ω
  let Z := observationTilt M n e' obs p z' c
  let ζ := fun ω ↦ (1 + Z ω) / 2
  obtain ⟨hD, hweighted⟩ := H γ hγ (hγmax.trans
    ((min_le_right _ _).trans (min_le_left _ _))) p hp hpγ M hM hR
    n m L₁ c hcn hml hlc hmc k₁ hk₁ k₂ hk₂
  intro hhistory q hq hqp
  have hh : 0 < blockLength γ := by
    unfold blockLength
    exact Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hC₀' : 256 ≤ C₀ := (le_max_left _ _).trans hC₀
  have hprodγ : 0 < γ * (blockLength γ : ℝ) := mul_pos hγ (Int.cast_pos.2 hh)
  have hpmax : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hprodγ.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hprodγ)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hprodγ.le, ← mul_assoc, one_pow]
    exact hpγ.trans (inv_le_one_of_one_le₀ (by linarith only [hC₀']))
  have hcl : c - 2 ≤ L₁ - 2 := by
    have H := mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le
    omega
  have hz' : z' ∈ Set.range (fun b : Fin d → ℤ ↦
      triadicLatticePoint (L₁ - 2) k₁ + triadicLatticePoint (c - 2) b) :=
    ⟨k₂, rfl⟩
  rw [Prelim.range_latticePoint_add_eq hcl k₁] at hz'
  obtain ⟨a, ha⟩ := hz'
  have hmoment' := hmoment γ M hM hR hγ (hγmax.trans
    ((min_le_right _ _).trans (min_le_right _ _))) p hp hpmax J k hJ64 hk
    n g₀ m L₁ c hg₀ hg₁ htriple e' he obs hhistory a
  have hZ₂ : (∫⁻ ω, (ENNReal.ofReal (Z ω)) ^ (2 : ℕ) ∂P) ≤ ENNReal.ofReal (Cζ ^ p) := by
    have ha' : (3 : ℝ) ^ (c - 2) • (fun j ↦ (a j : ℝ)) = z' := ha
    calc
      _ ≤ ENNReal.ofReal (Cmom ^ p) := by simpa only [ha', Z, P] using hmoment'
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hCmom.le (le_max_right _ _)
        (by linarith only [hp]))
  obtain ⟨hZm, hZi, hZ₁⟩ := e_slopes_tilt hhistory
  have hmass : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) = 1 := by
    have hZnonneg := observationTilt_nonneg M n e' obs p z' c
    rw [← ofReal_integral_eq_lintegral_ofReal hZi (ae_of_all _ hZnonneg), hZ₁, ENNReal.ofReal_one]
  obtain ⟨hζ, hζm, hζ₁, hζ₂, hζ₄⟩ :=
    observationTilt_density_of_inputs Cζ hCζ M n e' obs p hp z' c ⟨hZm, hmass⟩ hZ₂
  have hq0 : 0 < q := by linarith
  have hζae : AEMeasurable ζ P := (show NullMeasurable ζ P from
    hζm.mono (sigmaLE_le_completed M c) le_rfl).aemeasurable
  have hDae : AEMeasurable (fun ω ↦ Book.Ch02.matrixOperatorNorm (D ω)) P :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable hD
  have hf : AEMeasurable (fun ω ↦ ENNReal.ofReal (ζ ω) *
      (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q) P :=
    hζae.ennreal_ofReal.mul (hDae.ennreal_ofReal.pow_const q)
  have hζbound := hweighted ζ (Filter.Eventually.of_forall hζ) hζm hζ₁ (hζ₂.trans hζ₄) q hq hqp
  have he (ω : ℤ → ShellField d) : ENNReal.ofReal (1 + Z ω) *
      (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q =
      2 * (ENNReal.ofReal (ζ ω) * (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q) := by
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    dsimp [ζ]
    ring
  have htwo :
      ∫⁻ ω, ENNReal.ofReal (1 + Z ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂P =
      2 * (∫⁻ ω, ENNReal.ofReal (ζ ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂P.completion) := by
    simp_rw [he]
    rw [lintegral_const_mul' _ _ (by norm_num), conditional_lintegral_completion P _ hf]
  have hsmall' := hsmall γ hγ (hγmax.trans (min_le_left _ _)) p hp
    (hpγ.trans (by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 256) hC₀')) q hq
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · change (∫⁻ ω, ENNReal.ofReal (1 + Z ω) *
      (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂P) ^ (1 / q) = _
    rw [htwo, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  · change (∫⁻ ω, ENNReal.ofReal (1 + Z ω) *
      (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂P) ^ (1 / q) ≤ _
    rw [htwo, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    calc
      _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (C * γ *
        (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))) := by
        apply mul_le_mul' _ hζbound
        exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
          ((div_le_iff₀ hq0).2 (by simpa using hq))).trans_eq (ENNReal.rpow_one _)
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  · have hh : 0 ≤ 2 * C := by linarith
    calc
      _ = (2 * C) * (γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall' hh

end AZCondensed.Slopes
