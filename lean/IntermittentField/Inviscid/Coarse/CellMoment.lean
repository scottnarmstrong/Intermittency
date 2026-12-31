module

public import IntermittentField.Inviscid.Coarse.Defs
public import IntermittentField.Inviscid.Coarse.Arith
public import IntermittentField.Inviscid.Coarse.Upper
public import IntermittentField.Inviscid.Coarse.Sens
public import IntermittentField.Inviscid.Coarse.ErrorMoment
import AnomalousScaling.Exports.Ellipticity
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Moments of `σ̄_n λ^{-1}(Q; a_0)` on one cell (Lemma 7.2)

For a cell `Q = x + □_n`, `n ≤ 0`: `σ̄_n λ^{-1}(Q; a_0) ≤ 6 (1 + C B Λ) Λ` with
`Λ = σ̄_n λ^{-1}(Q; a_n) ≤ 1 + √2 ℰ + 2ℰ²` (ABK (2.63)), `B = ‖a_0 - a_n‖_{(n)}/σ̄_n` the size of
(e.inv.upper) and `ℰ = ℰ_{1/4}(Q; a_n, σ̄_n)` (ABK Lemma 2.20 and (2.63), AZ Lemma 5.2(a)).
The measurable majorants of `B` and `ℰ` have all moments, hence so does a measurable majorant of
`σ̄_n λ^{-1}(Q; a_0)`: `≤ c · T^6` with `T = 1 + X + g`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The pointwise comparison, in `ℝ≥0∞`. -/
private theorem ivcoarse_pointwise {σ l l0 C1 B E X : ℝ} {g : ℝ≥0∞} (hσ : 0 < σ) (hl : 0 < l)
    (hC1 : 0 < C1) (hB : 0 ≤ B) (hE : 0 ≤ E) (h1 : l0⁻¹ ≤ 6 * (1 + C1 * (σ * B) * l⁻¹) * l⁻¹)
    (h2 : σ * l⁻¹ ≤ 1 + Real.sqrt 2 * E + 2 * E ^ 2) (hEX : E ≤ X) (hBg : ENNReal.ofReal B ≤ g) :
    ENNReal.ofReal (σ * l0⁻¹) ≤
      ENNReal.ofReal (36 + 216 * C1) * (1 + ENNReal.ofReal X + g) ^ 6 := by
  set Λ : ℝ := σ * l⁻¹ with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hX0 : 0 ≤ X := hE.trans hEX
  have hsq : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hΛX : Λ ≤ 3 * (1 + X ^ 2) := by
    refine h2.trans ?_
    nlinarith [mul_le_mul hsq hEX hE (by norm_num), mul_le_mul hEX hEX hE hX0, sq_nonneg (X - 1)]
  have h3 : σ * l0⁻¹ ≤ 6 * (1 + C1 * B * Λ) * Λ := by
    calc σ * l0⁻¹ ≤ σ * (6 * (1 + C1 * (σ * B) * l⁻¹) * l⁻¹) :=
          mul_le_mul_of_nonneg_left h1 hσ.le
      _ = _ := by rw [hΛ]; ring
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  set T : ℝ≥0∞ := 1 + ENNReal.ofReal X + g with hT
  have hT1 : 1 ≤ T := le_add_right (le_add_right le_rfl)
  have hXT : ENNReal.ofReal X ≤ T := le_add_right (le_add_left le_rfl)
  have hgT : g ≤ T := le_add_left le_rfl
  have hΛT : ENNReal.ofReal Λ ≤ 6 * T ^ 2 := by
    calc ENNReal.ofReal Λ ≤ ENNReal.ofReal (3 * (1 + X ^ 2)) := ENNReal.ofReal_le_ofReal hΛX
      _ = 3 * (1 + ENNReal.ofReal X ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one (by positivity),
            ENNReal.ofReal_pow hX0]
          simp
      _ ≤ 3 * (T ^ 2 + T ^ 2) := by
          gcongr
          exact one_le_pow₀ hT1
      _ = 6 * T ^ 2 := by ring
  have hC : ENNReal.ofReal (36 + 216 * C1) = 36 + 216 * ENNReal.ofReal C1 := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  have hexp : ENNReal.ofReal (6 * (1 + C1 * B * Λ) * Λ) =
      6 * ((1 + ENNReal.ofReal C1 * ENNReal.ofReal B * ENNReal.ofReal Λ) * ENNReal.ofReal Λ) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hC1.le]
    simp
    ring
  rw [hexp, hC]
  calc 6 * ((1 + ENNReal.ofReal C1 * ENNReal.ofReal B * ENNReal.ofReal Λ) * ENNReal.ofReal Λ)
      ≤ 6 * ((1 + ENNReal.ofReal C1 * T * (6 * T ^ 2)) * (6 * T ^ 2)) := by
        gcongr
        exact hBg.trans hgT
    _ = 36 * T ^ 2 + 216 * ENNReal.ofReal C1 * T ^ 5 := by ring
    _ ≤ 36 * T ^ 6 + 216 * ENNReal.ofReal C1 * T ^ 6 := by
        gcongr <;> first | exact hT1 | norm_num
    _ = _ := by ring

private theorem ivcoarse_cube_convex (x : Vec d) (n : ℤ) : Convex ℝ (cube x n) := by
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have := (isOpenBoundedConvexDomain_rotCube hR x n).2.2
  rwa [compare_rotCube_one] at this

/-- The pointwise (a.e.) comparison on one cell. -/
private theorem ivcoarse_cell_ae {d : ℕ} [NeZero d] {C1 : ℝ} (hC1 : 0 < C1)
    (hS : ∀ {x : Vec d} {n : ℤ} {a : CoeffField d},
      IsUniformlyElliptic (cube x n) a → ∀ {K : Vec d → Mat d}, IsSkewW2Infty (cube x n) K →
      ∀ {σ : ℝ}, 0 < σ → 0 < lowerEllipticity (1 / 4) (.finite 2) 1 x n a ∧
      (lowerEllipticity (1 / 4) (.finite 2) 1 x n (fun y ↦ a y + K y))⁻¹ ≤
        6 * (1 + C1 * (σ * (skewSize σ n (cube x n) K).toReal) *
          (lowerEllipticity (1 / 4) (.finite 2) 1 x n a)⁻¹) *
          (lowerEllipticity (1 / 4) (.finite 2) 1 x n a)⁻¹)
    (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (n : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) {X : ℝ} {g : ℝ≥0∞}
    (hE : homogErrorS (1 / 4) 1 x n (coeffField ν.1 n ω).toFun
      (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n) ≤ X)
    (hg : skewSize (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n) n (cube x n)
            (fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y) ≤ g) :
    ENNReal.ofReal (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n *
      (lowerEllipticity (1 / 4) (.finite 2) 1 x n (coeffField ν.1 0 ω).toFun)⁻¹) ≤
      ENNReal.ofReal (36 + 216 * C1) * (1 + ENNReal.ofReal X + g) ^ 6 := by
  have hR1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hQ1 : rotCube (1 : Mat d) x n = cube x n := compare_rotCube_one x n
  have hdom := cube_isDomain x n
  have hell : IsUniformlyElliptic (cube x n) (coeffField ν.1 n ω).toFun :=
    coeffField_isUniformlyElliptic ν.2 n ω hdom.2.1
  have hK := Root.rootNear_isSkewW2Infty ν.1 0 n ω (ivcoarse_cube_convex x n) hdom.2.1
  have hσ : 0 < sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n := (Annealed.sigmaBar _ _).2
  obtain ⟨hl, h1⟩ := hS hell hK hσ
  have heq : (fun y ↦ (coeffField ν.1 n ω).toFun y + (coeffField ν.1 0 ω y - coeffField ν.1 n ω y)) =
      (coeffField ν.1 0 ω).toFun := funext fun y ↦ add_sub_cancel _ _
  rw [heq] at h1
  have h2 := (AnomalousScaling.Exports.ellipticity_le_homogErrorS hR1 (hQ1 ▸ hell) hσ
    (by norm_num : (0 : ℝ) < 1 / 4)).2.2
  exact ivcoarse_pointwise hσ hl hC1 ENNReal.toReal_nonneg
    (homogErrorS_nonneg (by norm_num) _ _ _ _ _) h1 h2 hE (ENNReal.ofReal_toReal_le.trans hg)

/-- The all-moment majorant of `σ̄_n λ^{-1}(Q; a_0)` on a cell. -/
theorem ivcoarse_cell_majorant (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ν : {v : ℝ // 0 < v}) (n : ℤ), n ≤ 0 → ∀ x : Vec d,
        ∃ G : (ℤ → ShellField d) → ℝ≥0∞, Measurable G ∧
          (∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n *
            (lowerEllipticity (1 / 4) (.finite 2) 1 x n (coeffField ν.1 0 ω).toFun)⁻¹) ≤ G ω) ∧
          ∫⁻ ω, G ω ^ b ∂M.P.toMeasure ≤ ENNReal.ofReal C := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C1, hC1, hS⟩ := ivcoarse_lambda_perturb hd
  obtain ⟨Cu, γu, hCu, hγu, hup⟩ := ivcoarse_upper_majorant d hd cstar hc
  obtain ⟨γe, hγe, herr⟩ := ivcoarse_error_majorant d cstar hc
  refine ⟨min γu γe, lt_min hγu hγe, fun γ hγ hγle b hb ↦ ?_⟩
  obtain ⟨R, hR⟩ := herr γ hγ (hγle.trans (min_le_right _ _)) (6 * b) (by linarith)
  have hb0 : 0 < b := by linarith
  have hq1 : (1 : ℝ) ≤ 6 * b := by linarith
  have hc1 : (0 : ℝ) < 36 + 216 * C1 := by positivity
  refine ⟨((ENNReal.ofReal (36 + 216 * C1)) ^ b * (2 ^ (6 * b - 1) * (2 ^ (6 * b - 1) * (1 + ENNReal.ofReal R) +
    ENNReal.ofReal (Cu * Real.sqrt (6 * b)) ^ (6 * b)))).toReal, fun M hM hrot ν n hn x ↦ ?_⟩
  have hM' : IsShellModel { M with nu := ν.1, nu_pos := ν.2 } γ cstar := hM
  have hrot' : IsRotationInvariant { M with nu := ν.1, nu_pos := ν.2 } := hrot
  obtain ⟨X, hXm, hX0, hXae, hXint⟩ := hR _ hM' hrot' n x
  obtain ⟨g, hgm, hg, hgint⟩ := hup γ hγ (hγle.trans (min_le_left _ _)) M hM ν n hn x
  have hTm : Measurable fun ω ↦ 1 + ENNReal.ofReal (X ω) + g ω :=
    (measurable_const.add (ENNReal.measurable_ofReal.comp hXm)).add hgm
  refine ⟨fun ω ↦ ENNReal.ofReal (36 + 216 * C1) * (1 + ENNReal.ofReal (X ω) + g ω) ^ 6,
    measurable_const.mul (hTm.pow_const 6), ?_, ?_⟩
  · filter_upwards [hXae] with ω hE
    exact ivcoarse_cell_ae hC1 hS M ν n x ω hE (hg ω)
  · have key := ivcoarse_moment_arith (μ := M.P.toMeasure) hXm hgm hq1 hXint (hgint (6 * b) hq1)
    have hpt : ∀ ω, (ENNReal.ofReal (36 + 216 * C1) * (1 + ENNReal.ofReal (X ω) + g ω) ^ 6) ^ b =
        ENNReal.ofReal (36 + 216 * C1) ^ b * (1 + ENNReal.ofReal (X ω) + g ω) ^ (6 * b) := by
      intro ω
      rw [ENNReal.mul_rpow_of_nonneg _ _ hb0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hfin : ENNReal.ofReal (36 + 216 * C1) ^ b * (2 ^ (6 * b - 1) * (2 ^ (6 * b - 1) *
        (1 + ENNReal.ofReal R) + ENNReal.ofReal (Cu * Real.sqrt (6 * b)) ^ (6 * b))) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hb0.le ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
          (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
            (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩),
            ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top⟩))
    rw [ENNReal.ofReal_toReal hfin]
    simp_rw [hpt]
    rw [lintegral_const_mul _ ((hTm.pow_const (6 * b)))]
    gcongr
end IntermittentField
