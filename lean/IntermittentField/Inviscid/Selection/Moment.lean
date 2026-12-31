module

public import IntermittentField.Inviscid.PreA.MomentsE
public import IntermittentField.Inviscid.PreB.Holder
public import IntermittentField.Inviscid.Derivative.Defs

/-!
# The Hölder constants and their moments (07:101, 07:106)

Lemma 7.1(ii) with the moment bounds of (e.inv.pre.moments), in the form used by Steps 4 and 5 of the proof of
Theorem 3.1(a): for each viscosity, the random variables `K_α = 3^{(1-α)X_ν/2}` and `K_h = 3^{X'_ν/4}` with
`E K_α^8 ≤ B`, `E K_h^{16 d} ≤ B` (uniformly in `ν`) and continuous representatives of `u^ν_0[e]` that are
`α`-Hölder (resp. `1/2`-Hölder) on `D̄` with the constants `C_H K_α |e|` (resp. `C_H K_h |e|`).
-/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- On a probability space the first moment is at most the `p`-th moment to the power `1/p`, `p > 1`. -/
theorem ivselA_lintegral_le_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, f ω ∂μ ≤ (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hp) hf
    (g := fun _ ↦ (1 : ℝ≥0∞)) aemeasurable_const
  simpa using h

/-- The unit cube `□_0` as in the statements of Lemma 7.1. -/
theorem ivselA_solutionFun_eq (e : Vec d) (ω : ℤ → ShellField d) (ν : {v : ℝ // 0 < v}) :
    TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) e 0 =
    fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (ivderiv_w e ω ν.1) x := by
  rw [ivderiv_w_eq]
  rfl

/-- Lemma 7.1(ii) with the moments of (e.inv.pre.moments), for the Hölder exponents `α` and `1/2`. -/
theorem ivselA_holder_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ CH : ℝ, 0 < CH ∧ ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      ∃ γA : ℝ, 0 < γA ∧ Creg * Real.sqrt γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ivpre_alpha Creg γ ∈ Set.Ico (3 / 4 : ℝ) 1 ∧ ∃ B : ℝ≥0∞, B < ⊤ ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ν : {v : ℝ // 0 < v},
          ∃ Kα Kh : (ℤ → ShellField d) → ℝ, Measurable Kα ∧ Measurable Kh ∧ (∀ ω, 1 ≤ Kα ω) ∧
            (∀ ω, 1 ≤ Kh ω) ∧ ∫⁻ ω, ENNReal.ofReal (Kα ω) ^ (8 : ℝ) ∂M.P.toMeasure ≤ B ∧
            ∫⁻ ω, ENNReal.ofReal (Kh ω) ^ (16 * (d : ℝ)) ∂M.P.toMeasure ≤ B ∧
            ∀ᵐ ω ∂M.P.toMeasure, ∀ e : Vec d,
              (∃ v : Vec d → ℝ, ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
                v =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
                  (fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (ivderiv_w e ω ν.1) x) ∧
                ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
                  |v x - v y| ≤ CH * Kα ω * vecNorm e * euclideanDist x y ^ ivpre_alpha Creg γ) ∧
              (∃ v : Vec d → ℝ, ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
                v =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
                  (fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (ivderiv_w e ω ν.1) x) ∧
                ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
                  |v x - v y| ≤ CH * Kh ω * vecNorm e * euclideanDist x y ^ (1 / 2 : ℝ)) := by
  obtain ⟨floor, CH, kFloor, hfl, hCH, hk, hhol⟩ := ivpre_holder d hd cstar hc
  obtain ⟨CtH, hCtH, hH⟩ := hhol floor le_rfl kFloor le_rfl
  obtain ⟨CtM, hCtM, hM⟩ := ivpre_moments_E d cstar hc floor hfl kFloor hk
  refine ⟨CH, hCH, max CtH CtM, hCtH.trans (le_max_left _ _), fun Creg hCreg ↦ ?_⟩
  have hCr : 1 ≤ Creg := hCtH.trans ((le_max_left _ _).trans hCreg)
  obtain ⟨γH, hγH, -, hHγ⟩ := hH Creg ((le_max_left _ _).trans hCreg)
  obtain ⟨γM, hγM, -, hcap, hMγ⟩ := hM Creg ((le_max_right _ _).trans hCreg)
  refine ⟨min γH γM, lt_min hγH hγM, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _))
    (by linarith only [hCr])).trans hcap, fun γ hγ hle ↦ ?_⟩
  obtain ⟨hα, hq⟩ := hMγ γ hγ (hle.trans (min_le_right _ _))
  obtain ⟨B, _, hB, _, hmom⟩ := hq 1
  refine ⟨hα, B, hB, fun M hM hrot ν ↦ ?_⟩
  have hP := ivbridge_shellLaw M hM hc
  have hsum := (hmom M hM hrot ν).1
  have hcapγ : Creg * Real.sqrt γ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle.trans (min_le_right _ _))) (by linarith only [hCr])).trans hcap
  have hCr0 : 0 ≤ Creg * Real.sqrt γ := mul_nonneg (by linarith only [hCr]) (Real.sqrt_nonneg _)
  have hα0 : 0 < ivpre_alpha Creg γ := by unfold ivpre_alpha; linarith only [hcapγ]
  have hαle : ivpre_alpha Creg γ ≤ 1 - Creg * Real.sqrt γ := le_rfl
  have hhalf : (1 / 2 : ℝ) ≤ 1 - Creg * Real.sqrt γ := by linarith only [hcapγ]
  refine ⟨fun ω ↦ (3 : ℝ) ^ ((1 - ivpre_alpha Creg γ) * (ivpre_X M hP ν floor (ivpre_alpha Creg γ) kFloor ω : ℝ) / 2),
    fun ω ↦ (3 : ℝ) ^ ((ivpre_X' M hP ν floor kFloor ω : ℝ) / 4), ?_, ?_, fun ω ↦ ?_, fun ω ↦ ?_, ?_, ?_, ?_⟩
  · exact measurable_const.pow (((measurable_from_nat (f := fun m : ℕ ↦ (m : ℝ))).comp
      (ivpre_measurable_X M hP ν floor _ kFloor)).const_mul _ |>.div_const _)
  · exact measurable_const.pow (((measurable_from_nat (f := fun m : ℕ ↦ (m : ℝ))).comp
      (ivpre_measurable_X' M hP ν floor kFloor)).div_const _)
  · exact Real.one_le_rpow (by norm_num) (div_nonneg (mul_nonneg (by unfold ivpre_alpha; linarith only [hCr0])
      (Nat.cast_nonneg _)) two_pos.le)
  · exact Real.one_le_rpow (by norm_num) (by positivity)
  · have h8 : ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ ((1 - ivpre_alpha Creg γ) *
        (ivpre_X M hP ν floor (ivpre_alpha Creg γ) kFloor ω : ℝ) / 2)) ^ (8 : ℝ) ∂M.P.toMeasure =
        ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (4 * (1 - ivpre_alpha Creg γ) *
          (ivpre_X M hP ν floor (ivpre_alpha Creg γ) kFloor ω : ℝ))) ∂M.P.toMeasure := lintegral_congr fun ω ↦ by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num)]
      ring_nf
    exact h8.trans_le ((le_add_self.trans le_self_add).trans hsum)
  · have h16 : ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ ((ivpre_X' M hP ν floor kFloor ω : ℝ) / 4)) ^ (16 * (d : ℝ))
        ∂M.P.toMeasure = ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (4 * (d : ℝ) *
          (ivpre_X' M hP ν floor kFloor ω : ℝ))) ∂M.P.toMeasure := lintegral_congr fun ω ↦ by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num)]
      ring_nf
    exact h16.trans_le (le_add_self.trans hsum)
  · have hA := hHγ γ hγ (hle.trans (min_le_left _ _)) M hM ν (ivpre_alpha Creg γ) hα0 hαle
    have hB := hHγ γ hγ (hle.trans (min_le_left _ _)) M hM ν (1 / 2) (by norm_num) hhalf
    filter_upwards [hA, hB] with ω h1 h2 e
    obtain ⟨v, hc1, ha1, -, hb1⟩ := h1 e
    obtain ⟨w, hc2, ha2, -, hb2⟩ := h2 e
    rw [← ivselA_solutionFun_eq e ω ν]
    refine ⟨⟨v, hc1, ha1, hb1⟩, ⟨w, hc2, ha2, fun x hx y hy ↦ (hb2 x hx y hy).trans_eq ?_⟩⟩
    have : (3 : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (ivpre_X' M hP ν floor kFloor ω : ℝ) / 2) =
        (3 : ℝ) ^ ((ivpre_X' M hP ν floor kFloor ω : ℝ) / 4) := by congr 1; ring
    exact congrArg (fun K ↦ CH * K * vecNorm e * euclideanDist x y ^ (1 / 2 : ℝ)) this

end IntermittentField
