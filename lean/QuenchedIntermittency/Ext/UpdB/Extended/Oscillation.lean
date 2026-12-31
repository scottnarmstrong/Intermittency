module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidSolution
public import QuenchedIntermittency.Ext.UpdB.Extended.Root
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Oscillation.Sum.Pointwise
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Inviscid.Limit.Solution
import QuenchedIntermittency.Ext.UpdB.Extended.FixedCells

/-!
# The weighted sum of the oscillations at high orders

`sections/12-order.tex:84-90` (`e.ord1.osc`): for cubes `U_z = z + □_{j₀ - J}` in `½D` with `z ∈ 3 ^ (-J) ℤ^d`
and weights `0 ≤ w_z ≤ C₀ 3 ^ (-d J)`, `∑_z w_z E[M(U_z; u⁰_0[ξ]) ^ p] ≤ C ^ p C₀ F(J) ^ p`, where `F` is the
smoothed sequence `orderF` and `C` is independent of `γ` and `p`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The factor of the multiscale Poincaré inequality absorbs the growth of `𝒮⁰_p` in the depth. -/
private theorem weight_absorb {p F s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) {t n : ℕ} (htn : t ≤ n)
    (h : orderWeight ^ t * s ≤ F) :
    ((3 : ℝ) ^ (-((p + 1) / 2))) ^ n * s ^ p ≤ orderWeight ^ n * F ^ p := by
  have hr := orderWeight_pos
  have hF : 0 ≤ F := (mul_nonneg (pow_nonneg hr.le t) hs).trans h
  have h₁ : (3 : ℝ) ^ (-((p + 1) / 2)) = orderWeight * orderWeight ^ p := by
    rw [orderWeight, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have h₂ : orderWeight ^ n * s ≤ F :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le orderWeight_lt_one.le htn) hs).trans h
  calc ((3 : ℝ) ^ (-((p + 1) / 2))) ^ n * s ^ p = orderWeight ^ n * (orderWeight ^ n * s) ^ p := by
        rw [h₁, mul_pow, Real.mul_rpow (by positivity) hs, ← Real.rpow_natCast (orderWeight ^ p),
          ← Real.rpow_mul hr.le, mul_comm p, Real.rpow_mul hr.le, Real.rpow_natCast, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₂ hp) (by positivity)

/-- **(e.ord1.osc).** The constant is `C ^ p`, with `C` chosen before `γ` and `p`; it depends on `d`,
`cstar` and `δ`, and not on `j₀`, `C₀`, the depth `J`, the cubes, or the law. -/
theorem order_oscillation_sum_uniform (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ (j₀ : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
      ∀ (J : ℕ) (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
        (∀ m ∈ Z, 0 ≤ w m ∧ w m ≤ C₀ * (3 : ℝ) ^ (-(J * d : ℤ)) ∧
          cube (latticePt (-(J : ℤ)) m) ((j₀ : ℤ) - J) ⊆ Metric.ball (0 : Vec d) (1 / 4)) →
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation
            (cube (latticePt (-(J : ℤ)) m) ((j₀ : ℤ) - J)) ((j₀ : ℤ) - J)
            (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C ^ p * C₀ * orderF M e' p J ^ p) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, HB⟩ := orderRoot_bounds d hd cstar hcstar hδ
  obtain ⟨Cu, hCu, γ₂, hγ₂, HC⟩ := order_fixed_cells d hd cstar hcstar hδ
  obtain ⟨γ₃, hγ₃, HL⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  obtain ⟨γ₄, hγ₄, HM⟩ := order_aemeasurable_exoscCells d hd cstar hcstar
  obtain ⟨C₁, hC₁, HO⟩ := exosc_osc_pow_le d
  have hr := orderWeight_pos
  have hr₁ := orderWeight_lt_one
  have h1r : 0 < (1 - orderWeight)⁻¹ := inv_pos.2 (sub_pos.2 hr₁)
  refine ⟨C₁ * (1 - orderWeight)⁻¹ * Cu, by positivity, min (min γ₁ γ₂) (min γ₃ γ₄), by positivity,
    fun γ hγ hle p hp ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ := hle
  obtain ⟨K, -, HB⟩ := HB γ hγ hle₁ p hp
  obtain ⟨Cf, hCfdef⟩ : ∃ Cf : ℝ, Cf = Cu ^ p := ⟨_, rfl⟩
  have hCf : 0 < Cf := by rw [hCfdef]; positivity
  have HC := HC γ hγ hle₂ p hp
  rw [← hCfdef] at HC
  obtain ⟨α, -, HL⟩ := HL γ hγ hle₃
  have hp₀ : 0 ≤ p := by linarith only [hp.1]
  obtain ⟨KO, hKO⟩ : ∃ KO : ℝ, KO = C₁ ^ p * ((1 - orderWeight)⁻¹) ^ (p - 1) := ⟨_, rfl⟩
  have hKO₀ : 0 < KO := by rw [hKO]; positivity
  have hconst : (C₁ * (1 - orderWeight)⁻¹ * Cu) ^ p = KO * (Cf * (1 - orderWeight)⁻¹) := by
    have h : ((1 - orderWeight)⁻¹) ^ (p - 1) * (1 - orderWeight)⁻¹ = ((1 - orderWeight)⁻¹) ^ p := by
      rw [Real.rpow_sub_one h1r.ne', div_mul_cancel₀ _ h1r.ne']
    rw [Real.mul_rpow (by positivity) hCu.le, Real.mul_rpow hC₁.le h1r.le, hKO, hCfdef, ← h]
    ring
  rw [hconst]
  intro M hM hrot e' ξ he' hξ j₀ C₀ hC₀ J Z w hZ
  obtain ⟨hroot, -, hlow, hup⟩ := HB M hM hrot e' he'
  have hs (n : ℕ) : 0 ≤ orderRoot M e' p n := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans (hlow n)
  have hF₀ : 0 ≤ orderF M e' p J := orderSmooth_nonneg hr hs J
  let ρ : ℝ := (3 : ℝ) ^ (-((p + 1) / 2))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hball : Metric.ball (0 : Vec d) (1 / 4) ⊆ cube 0 0 := fun x hx ↦ by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_zero]
    exact (mem_ball_zero_iff.1 hx).trans (by norm_num)
  have hdepth (n : ℕ) : (J : ℤ) + ((n - j₀ : ℕ) : ℤ) = ((J + (n - j₀) : ℕ) : ℤ) := by push_cast; rfl
  -- the pointwise bound by the cells of all depths
  have hpt : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation
      (cube (latticePt (-(J : ℤ)) m) ((j₀ : ℤ) - J)) ((j₀ : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p) ≤
      ENNReal.ofReal KO * ∑' n : ℕ, ENNReal.ofReal (ρ ^ n * C₀) * ENNReal.ofReal
        (exoscCells (Metric.ball 0 (1 / 4)) ω ξ p ((J + (n - j₀) : ℕ) : ℤ)) := by
    filter_upwards [(HL M hM hrot).2] with ω hω
    have h := exosc_sum_pointwise hp.1 j₀ J _ hball Z w hC₀ (fun m hm ↦ (hZ m hm).1)
      (fun m hm ↦ (hZ m hm).2.1) (fun m hm ↦ (hZ m hm).2.2) ξ ω
      (exosc_linear_sum (U := fun ξ ↦ inviscidSolution 0 ξ ω) (fun a b ξ η ↦ hω 0 a b ξ η) ξ)
      (fun z ↦ HO p hp.1 _ z _ (continuous_inviscidSolution 0 ξ ω) j₀)
    refine h.trans (mul_le_mul' (le_of_eq (congrArg ENNReal.ofReal hKO.symm))
      (ENNReal.tsum_le_tsum fun n ↦ le_of_eq ?_))
    rw [hdepth, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hρ.le n) hC₀)]
  have hterm (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (ρ ^ n * C₀) * ENNReal.ofReal
      (exoscCells (Metric.ball 0 (1 / 4)) ω ξ p ((J + (n - j₀) : ℕ) : ℤ)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C₀ * Cf * orderF M e' p J ^ p * orderWeight ^ n) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (HC M hM hrot e' ξ he' hξ (J + (n - j₀)))).trans ?_
    rw [hroot, ← ENNReal.ofReal_mul hCf.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := weight_absorb hp₀ (hs (J + (n - j₀))) (Nat.sub_le n j₀)
      (orderSmooth_term_le hs hr (by positivity) orderGrowth_mul_weight_lt_one hup J (n - j₀))
    calc ρ ^ n * C₀ * (Cf * orderRoot M e' p (J + (n - j₀)) ^ p)
        = C₀ * Cf * (ρ ^ n * orderRoot M e' p (J + (n - j₀)) ^ p) := by ring
      _ ≤ C₀ * Cf * (orderWeight ^ n * orderF M e' p J ^ p) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  refine (lintegral_mono_ae hpt).trans ?_
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (ρ ^ n * C₀) * ENNReal.ofReal
      (exoscCells (Metric.ball 0 (1 / 4)) ω ξ p ((J + (n - j₀) : ℕ) : ℤ))) M.P.toMeasure :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (HM γ hγ hle₄ M hM hrot _ ξ p hp₀ _ (Int.natCast_nonneg _))).const_mul _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hmeas]
  refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hterm)).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one hr.le hr₁).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one hr.le hr₁, ← ENNReal.ofReal_mul hKO₀.le]
  congr 1
  ring

/-- **(e.ord1.osc)**, with a constant which may depend on `γ` and `p`. -/
theorem order_oscillation_sum (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ (j₀ : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
      ∀ J : ℕ, 2 ≤ J → ∀ (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
        (∀ m ∈ Z, 0 ≤ w m ∧ w m ≤ C₀ * (3 : ℝ) ^ (-(J * d : ℤ)) ∧
          cube (latticePt (-(J : ℤ)) m) ((j₀ : ℤ) - J) ⊆ Metric.ball (0 : Vec d) (1 / 4)) →
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation
            (cube (latticePt (-(J : ℤ)) m) ((j₀ : ℤ) - J)) ((j₀ : ℤ) - J)
            (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * C₀ * orderF M e' p J ^ p) := by
  obtain ⟨C, hC, γA, hγA, H⟩ := order_oscillation_sum_uniform d hd cstar hcstar hδ
  exact ⟨γA, hγA, fun γ hγ hle p hp ↦ ⟨C ^ p, Real.rpow_pos_of_pos hC p,
    fun M hM hrot e' ξ he' hξ j₀ C₀ hC₀ J _ ↦ H γ hγ hle p hp M hM hrot e' ξ he' hξ j₀ C₀ hC₀ J⟩⟩

end QuenchedIntermittency
