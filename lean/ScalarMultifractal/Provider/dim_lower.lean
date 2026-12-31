module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Existence.UnitVec
import QuenchedIntermittency.Zero.Limits.Scale
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Lower.AlmostSure
import ScalarMultifractal.Dimension.Lower.Exponent
import ScalarMultifractal.Dimension.Lower.LocalDim

/-! # The lower bound for the dimension of the energy measure (Theorem 3.1)

Source: `sections/05-dimension.tex:33-74`. Part (a) is `Dimension/Lower/Exponent`. For (b), orders `q_j ↓ 1` with
`μ_{q_j}/(q_j - 1) ≤ m + 1/(4(j+1))` and the almost sure bounds of `Dimension/Lower/AlmostSure` for these orders and an
exhaustion of `D` by closed cubes give the bound for `τ` on the closed cube, and `Dimension/Lower/LocalDim` the
other measures and part (c). -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

/-- For `γ` small, `c (γh)^{-1/2} ≥ 4`. -/
private theorem exists_four_le_range {κ : ℝ} (hκ : 2 / 3 < κ) {c : ℝ} (hc : 0 < c) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ (blockLength κ γ : ℝ) ∧
      4 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨γ₀, h0, -, H⟩ := exconv_blockLength_threshold hκ 1 (c := (4 / c) ^ (-2 : ℝ)) (by positivity)
  refine ⟨γ₀, h0, fun γ hγ hle ↦ ⟨(H γ hγ hle).1, ?_⟩⟩
  obtain ⟨h1, h2⟩ := H γ hγ hle
  have h3 := Real.rpow_le_rpow_of_nonpos (mul_pos hγ (by linarith)) h2 (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
  rw [← Real.rpow_mul (by positivity), show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, Real.rpow_one, div_le_iff₀' hc] at h3
  exact h3

/-- Theorem 3.1 (lower bound for the dimension), in the form. -/
theorem dim_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ μe : ℝ → ℝ,
        (∀ q ∈ Set.Icc 1 (pstar / 2), IsDissipationExponent M q (μe q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
        ConvexOn ℝ (Set.Icc 1 (pstar / 2)) μe ∧ MonotoneOn μe (Set.Icc 1 (pstar / 2)) ∧
        μe 1 = 0 ∧
        (∀ q : ℝ, 1 < q → q ≤ 1 + h ^ (-(1 / 2 : ℝ)) / 2 →
          μe q ≤ 2 * γ * q * (q - 1) / (d + 2) + 2 * C * γ * (q - 1) * h ^ (-(1 / 2 : ℝ))) ∧
        ∃ m : ℝ, Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
          IsGLB ((fun q ↦ μe q / (q - 1)) '' Set.Ioc 1 (pstar / 2)) m ∧
          0 ≤ m ∧ m ≤ 2 * γ / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ)) ∧
          ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            ((∀ᵐ x ∂traceMeasure (μ ω) hA,
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (traceMeasure (μ ω) hA) x) ∧
            (∀ᵐ x ∂centralTraceMeasure (μ ω) hA,
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (centralTraceMeasure (μ ω) hA) x) ∧
            ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ x ∂slopeEnergyMeasure ξ (μ ω),
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x) ∧
            (∀ E : Set (Vec d), MeasurableSet E → E ⊆ closure (cube 0 0) →
              0 < traceMeasure (μ ω) hA E → (((d : ℝ) - m : ℝ) : EReal) ≤ hausdorffDim E) ∧
            (∃ hτ : traceMeasure (μ ω) hA ≠ 0,
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerDimH (traceMeasure (μ ω) hA) hτ) ∧
            (∀ hne : centralTraceMeasure (μ ω) hA ≠ 0,
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerDimH (centralTraceMeasure (μ ω) hA) hne) ∧
            ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1) (hne : slopeEnergyMeasure ξ (μ ω) ≠ 0),
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerDimH (slopeEnergyMeasure ξ (μ ω)) hne := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, crg, C, h₁, hcrg, hC, H₁⟩ := Dimension.Lower.exists_dissipationExponents d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, h₂, hc₂, H₂⟩ := Dimension.Lower.exists_ae_tsum_restrict_le d hd cstar hcstar κ hκ
  obtain ⟨γ₃, h₃, H₃⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  obtain ⟨γ₄, h₄, H₄⟩ := exists_four_le_range hκ.1 hc₂
  refine ⟨min (min γ₁ γ₂) (min (min γ₃ γ₄) (1 / (1 + 2 * C))), crg, C, by positivity, hcrg, hC, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅⟩ := hle
  intro h pstar
  obtain ⟨h4, H₁⟩ := H₁ γ hγ hle₁
  obtain ⟨hh1, h4'⟩ := H₄ γ hγ hle₄
  have h4p : 4 ≤ pstar := h4
  refine ⟨h4, fun M hM hrot ↦ ?_⟩
  obtain ⟨μe, hμe, hconv, hmono, h1, hbd, ⟨m, hm, hglb, hm0, hmle⟩, hS⟩ := H₁ M hM hrot
  refine ⟨μe, hμe, hconv, hmono, h1, hbd, m, hm, hglb, hm0, hmle, fun μ hμ ↦ ?_⟩
  -- `d - m ≥ 0`
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : m ≤ 1 := by
    have e1 : 2 * γ / ((d : ℝ) + 2) ≤ γ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have e2 : 2 * C * γ * h ^ (-(1 / 2 : ℝ)) ≤ 2 * C * γ :=
      mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hh1 (by norm_num))
    rw [le_div_iff₀ (by positivity)] at hle₅
    linarith
  -- orders close to one
  have horder (j : ℕ) : ∃ q : ℝ, 1 < q ∧ q ≤ 2 ∧ μe q < (m + 1 / (4 * ((j : ℝ) + 1))) * (q - 1) := by
    have hj : 0 < 1 / (4 * ((j : ℝ) + 1)) := by positivity
    obtain ⟨q, hq, hq2⟩ := ((hm.eventually (gt_mem_nhds (lt_add_of_pos_right m hj))).and
      (Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num))).exists
    exact ⟨q, hq2.1, hq2.2, (div_lt_iff₀ (sub_pos.2 hq2.1)).1 hq⟩
  choose q hq1 hq2 hqμ using horder
  obtain ⟨e', he'⟩ := exexist_unit_vec d hd
  have hj (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) := by positivity
  have hae := ae_all_iff.2 fun j : ℕ ↦ ae_all_iff.2 fun k : ℕ ↦
    H₂ γ hγ hle₂ M hM hrot μ hμ (k + 2) (by omega) (q j) (hq1 j) (by linarith [hq2 j]) e' he' _
      (hS (q j) ⟨(hq1 j).le, by linarith [hq2 j]⟩ e' he')
      (((d : ℝ) - m - 1 / (2 * ((j : ℝ) + 1))) * (q j - 1)) (by
        have e : 1 / (2 * ((j : ℝ) + 1)) = 2 * (1 / (4 * ((j : ℝ) + 1))) := by field_simp; norm_num
        rw [e]
        have := mul_pos (show 0 < 1 / (4 * ((j : ℝ) + 1)) by positivity) (sub_pos.2 (hq1 j))
        nlinarith [hqμ j])
  filter_upwards [hae, H₃ γ hγ hle₃ M hM hrot μ hμ] with ω hω ⟨hA, hE⟩
  obtain ⟨hD, hfr, hpos⟩ := hE none
  refine ⟨hA, Dimension.Lower.dimensions_of_ae_le hA (fun h0 ↦ ?_) (by linarith) ?_⟩
  · simp [energyMeasureOf, h0] at hpos
  · refine Dimension.Lower.ae_le_lowerLocalDim_of_exhaustion (τ := traceMeasure (μ ω) hA) hD hfr fun j k ↦
      ⟨q j, ((d : ℝ) - m - 1 / (2 * ((j : ℝ) + 1))) * (q j - 1), hq1 j, ?_, ?_⟩
    · refine mul_lt_mul_of_pos_right ?_ (sub_pos.2 (hq1 j))
      have : 1 / (2 * ((j : ℝ) + 1)) < 1 / ((j : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    · exact hω j k hA

end ScalarMultifractal.Provider
