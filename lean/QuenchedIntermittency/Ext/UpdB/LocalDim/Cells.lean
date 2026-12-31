module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Exponents.Quenched.Upper
import QuenchedIntermittency.Ext.UpdB.LocalDim.CellMass
import QuenchedIntermittency.Ext.UpdB.LocalDim.Reverse

/-! # The mass of a cell and the oscillation on its enlargement (Theorem 3.17, Step 1)

The two inequalities (e.l.cells), `sections/11-large.tex:34-44`, and the comparison of the root-mean-square
oscillations on nested sup-norm balls.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

/-- The squared oscillation on a sup-norm ball is at most the volume ratio times that on a larger ball. -/
theorem qidim_ball_oscillation_mono {d : ℕ} {u : Vec d → ℝ} (hu : Continuous u) {x y : Vec d}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsub : Metric.ball y s ⊆ Metric.ball x r) :
    normalizedL2On (Metric.ball y s) (fun z ↦ u z - volumeAverage (Metric.ball y s) u) ^ 2 ≤
      (r / s) ^ d *
        normalizedL2On (Metric.ball x r) (fun z ↦ u z - volumeAverage (Metric.ball x r) u) ^ 2 := by
  have hbox (c : Vec d) {ρ : ℝ} (hρ : 0 < ρ) : ∃ i : ℤ, TwoLevel.IsBox (Metric.ball c ρ) i := by
    obtain ⟨i, hi, hi'⟩ := exists_mem_Ioc_zpow (show 0 < 2 * ρ by positivity)
      (by norm_num : (1 : ℝ) < 3)
    have h₃ : (3 : ℝ) ^ (i + 1) = 3 * 3 ^ i := by rw [zpow_add_one₀ (by norm_num), mul_comm]
    have h₀ : (0 : ℝ) < 3 ^ i := by positivity
    refine ⟨i + 1, fun k ↦ c k - ρ, fun k ↦ c k + ρ, ?_, fun k ↦ ⟨?_, ?_⟩⟩
    · rw [ball_pi _ hρ]
      simp only [Real.ball_eq_Ioo]
    · linarith only [hi, h₃, h₀]
    · linarith only [hi']
  obtain ⟨i, hi⟩ := hbox x hr
  obtain ⟨j, hj⟩ := hbox y hs
  have h := TwoLevel.cubeOscillation_le_of_subset_box hi hj hsub
    (exosc_memLp_of_continuous measurableSet_ball Metric.isBounded_ball hu)
  have hij : (3 : ℝ) ^ j * 3 ^ (i - j) * 3 ^ (-i) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    norm_num
  have hj' : (3 : ℝ) ^ j * 3 ^ (-j) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  replace h := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 3 ^ j by positivity)
  simp only [cubeOscillation] at h
  rw [← mul_assoc, hj', one_mul, show ∀ a b c e f : ℝ, a * (b * c * (e * f)) = a * b * e * (c * f) by
    intros; ring, hij, one_mul] at h
  have hvol (c : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
      (volume (Metric.ball c ρ)).toReal = (2 * ρ) ^ d := by
    rw [Real.volume_pi_ball c hρ, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
  refine (pow_le_pow_left₀ (normalizedL2On_nonneg _ _) h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), hvol x hr, hvol y hs, ← div_pow,
    mul_div_mul_left _ _ two_ne_zero]

/-- Step 1 of the proof of Theorem 3.17 (e.l.cells, `11-large.tex:34–44`). For `Q ∈ 𝒞_{−j}(D)`
(`Q = latticePt (−j) y + □_{−j}`, `y ∈ cellIndex d (−j) 0`) let `U_Q` be the cube of scale `2 − j` with the
centre of `Q` and `O(U_Q) = 3^{2−j} M(U_Q; u_ξ) = ‖u_ξ − (u_ξ)_{U_Q}‖_{L̲²(U_Q)}`. Almost surely, for all
large `j`, all unit `ξ` and all such `Q` with `U_Q ⊆ D`: `u_ξ ∈ L²(U_Q)` (so that the oscillation is a real
number), `μ_ξ(Q) ≤ C(j+3)^{24} 3^{−(d+γ−2)j} O(U_Q)²` and `O(U_Q)² ≤ C(j+3)^{12} 3^{(d+γ−2)j} μ_ξ(U_Q)`.
(`11-large.tex:43`'s null cell boundaries come from IF's `isEnergyMeasure_properties` on the countably many
triadic cells.) -/
theorem energyMeasure_cell_oscillation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB C : ℝ, 0 < γB ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ j : ℕ in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        ∀ y ∈ cellIndex d (-(j : ℤ)) 0, cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ)) ⊆ cube 0 0 →
          let U : Set (Vec d) := cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ))
          let u := inviscidSolution 0 ξ ω
          MemLp u 2 (volume.restrict U) ∧
          let O : ℝ := normalizedL2On U fun z ↦
            inviscidSolution 0 ξ ω z - volumeAverage U (inviscidSolution 0 ξ ω)
          vecDot ξ (matVecMul (μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) ≤
            C * ((j : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-((d : ℝ) + γ - 2) * j) * O ^ 2 ∧
          O ^ 2 ≤ C * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (((d : ℝ) + γ - 2) * j) *
            vecDot ξ (matVecMul (μ ω U) ξ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, C₁, hγ₁, hC₁, H₁⟩ := qidim_cell_mass_le_oscillation d hd cstar hcstar
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H₂⟩ := qidim_oscillation_le_mass d hd cstar hcstar
  refine ⟨min γ₁ γ₂, max C₁ (81 * C₂), lt_min hγ₁ hγ₂, lt_max_of_lt_left hC₁,
    fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  filter_upwards [H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ,
    H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ] with ω h₁ h₂
  filter_upwards [h₁.2, h₂] with j hj₁ hj₂ ξ hξ y hy hU U u
  refine ⟨(h₁.1 ξ).mono_measure (Measure.restrict_mono hU le_rfl), ?_⟩
  intro O
  refine ⟨(hj₁ y hy hU ξ).trans ?_, ?_⟩
  · gcongr
    exact le_max_left _ _
  have h := hj₂ y hy hU ξ
  rw [quenched_vecDot_smul, TwoLevel.chain_volume_cube] at h
  have hO : cubeOscillation U (2 - (j : ℤ)) u ^ 2 = (3 : ℝ) ^ (2 * (j : ℝ) - 4) * O ^ 2 := by
    rw [cubeOscillation, mul_pow]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, ← Real.rpow_intCast]
    push_cast
    congr 1
    ring
  have hV : (((3 : ℝ) ^ (2 - (j : ℤ))) ^ d)⁻¹ = (3 : ℝ) ^ ((d : ℝ) * j - 2 * d) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← Real.rpow_intCast]
    push_cast
    congr 1
    ring
  change cubeOscillation U (2 - (j : ℤ)) u ^ 2 ≤ _ at h
  rw [hO, hV] at h
  set m := vecDot ξ (matVecMul (μ ω U) ξ) with hm
  change (3 : ℝ) ^ (2 * (j : ℝ) - 4) * O ^ 2 ≤ C₂ * ((j : ℝ) + 3) ^ 12 *
    (3 : ℝ) ^ (-(γ * ((2 - (j : ℤ) : ℤ) : ℝ))) * ((3 : ℝ) ^ ((d : ℝ) * j - 2 * d) * m) at h
  have h3 : (0 : ℝ) < 3 := by norm_num
  have e : (3 : ℝ) ^ (4 - 2 * (j : ℝ)) * 3 ^ (2 * (j : ℝ) - 4) = 1 := by
    rw [← Real.rpow_add h3, show 4 - 2 * (j : ℝ) + (2 * j - 4) = 0 by ring, Real.rpow_zero]
  have e' : (3 : ℝ) ^ (4 - 2 * (j : ℝ)) * 3 ^ (-(γ * ((2 - (j : ℤ) : ℤ) : ℝ))) *
      3 ^ ((d : ℝ) * j - 2 * d) =
      81 * 3 ^ (-(2 * γ + 2 * d)) * 3 ^ (((d : ℝ) + γ - 2) * j) := by
    rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num [← Real.rpow_natCast], ← Real.rpow_add h3,
      ← Real.rpow_add h3, ← Real.rpow_add h3, ← Real.rpow_add h3]
    push_cast
    congr 1
    ring
  have hm0 : 0 ≤ m := by
    have h₀ : 0 ≤ (3 : ℝ) ^ (2 * (j : ℝ) - 4) * O ^ 2 := by positivity
    refine nonneg_of_mul_nonneg_right (h₀.trans (h.trans_eq (mul_assoc _ _ _).symm)) ?_
    positivity
  calc O ^ 2 = (3 : ℝ) ^ (4 - 2 * (j : ℝ)) * (3 ^ (2 * (j : ℝ) - 4) * O ^ 2) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C₂ * ((j : ℝ) + 3) ^ 12 * (3 ^ (4 - 2 * (j : ℝ)) *
          3 ^ (-(γ * ((2 - (j : ℤ) : ℤ) : ℝ))) * 3 ^ ((d : ℝ) * j - 2 * d)) * m := by ring
    _ = 81 * C₂ * ((j : ℝ) + 3) ^ 12 * 3 ^ (((d : ℝ) + γ - 2) * j) * m *
          3 ^ (-(2 * γ + 2 * (d : ℝ))) := by rw [e']; ring
    _ ≤ 81 * C₂ * ((j : ℝ) + 3) ^ 12 * 3 ^ (((d : ℝ) + γ - 2) * j) * m :=
        mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (neg_nonpos.2 (by positivity)))
    _ ≤ _ := by
        gcongr
        exact le_max_right _ _

end

end QuenchedIntermittency
