module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
import QuenchedIntermittency.Moments.Second.Main
import AnomalousScaling.Common.Range.Arithmetic

/-! # Proof of `spatialAvg_second_moment_le`

Source: *Quenched intermittency*, `sections/03-moments.tex:144-149, sections/03-moments.tex:171`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Provider

/-- Theorem 5.6, the annealed second moment of the spatial average at positive viscosity. -/
theorem spatialAvg_second_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C cflat : ℝ, 1 ≤ C ∧ cflat ∈ Set.Ioc 0 1 ∧
    ∀ Cmol ≥ (0 : ℝ), ∃ γflat ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ : ℝ, 0 < γ → γ ≤ γflat →
      2 ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (m : ℤ) (hm : n + 2 ≤ m) (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hm ξ ω) ^ 2 ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C ^ p) * structureFn M e' p m n hm ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, cf, hC, hcf0, hcf1, H⟩ := qisecond_second_moment d hd cstar ⟨hcstar.1, hcstar.2⟩ κ ⟨hκ.1, hκ.2⟩
  refine ⟨C, cf, hC, ⟨hcf0, hcf1⟩, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨γ1, hγ1, H1⟩ := H Cmol hCmol
  obtain ⟨γ2, hγ2, hγ2le, hthr⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 1
    one_pos 1 (c' := (cf / 2) ^ 2) (by positivity)
  refine ⟨min γ1 γ2, ⟨lt_min hγ1 hγ2, (min_le_right _ _).trans hγ2le⟩, fun γ hγ hγle ↦ ⟨?_,
    fun M hM hR p hp hp' n hn m hm e' ξ he hξ ↦
      H1 γ hγ (hγle.trans (min_le_left _ _)) M hM hR p hp hp' n hn m hm e' ξ he hξ⟩⟩
  have hh0 : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hb := hthr γ hγ (hγle.trans (min_le_right _ _)) (blockLength κ γ).toNat
    (Int.toNat_of_nonneg hh0)
  have e : ((blockLength κ γ).toNat : ℝ) = (blockLength κ γ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hh0
  rw [Real.rpow_one, Real.rpow_one, e] at hb
  have hx : 0 < γ * (blockLength κ γ : ℝ) := mul_pos hγ (by linarith [hb.1])
  have hsq : ((cf / 2) ^ 2 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 / cf := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    field_simp
  have := Real.rpow_le_rpow_of_nonpos hx hb.2 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [hsq] at this
  calc (2 : ℝ) = cf * (2 / cf) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this hcf0.le

end QuenchedIntermittency.Provider
