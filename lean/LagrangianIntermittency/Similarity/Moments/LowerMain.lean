module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import IntermittentField.Frozen.log_columnMoment_sub_height_le
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import LagrangianIntermittency.Similarity.Moments.Arith
import LagrangianIntermittency.Similarity.Moments.Err
import LagrangianIntermittency.Similarity.Moments.Lower
import LagrangianIntermittency.Similarity.Moments.Mean
import LagrangianIntermittency.Similarity.Moments.Small
import IntermittentField.Exponents.Conventions.Real
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Cubes.Oscillation.Height
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# Step 1 of Theorem 3.9: the lower bound for `log E[Y^q]` (`04-similarity.tex:28-37`)

Case `pθ ≥ 2`: Hölder (`limomA_holder_lower`) and *The intermittent field*'s Proposition 4.1(3) at
the order `pθ`. Case `pθ < 2`: Jensen and `E[D_Q] ≥ σ̄_m/2` (`limomA_mean_ge`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

theorem limomA_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cl : ℝ, 0 < cl ∧ cl ≤ 1 ∧ ∀ R : ℝ, 0 ≤ R → ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ q : ℝ, 1 ≤ q →
    q ≤ cl * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure) ≠ ⊤ →
      0 < (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure) ∧
      growthExponent d (2 * q) * height M.nu γ cstar m n -
        CR * (q + q ^ 2 * height M.nu γ cstar m n / blockLength κ γ) ≤
        Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure).toReal := by
  obtain ⟨c, γhat, C, Hstar, hc, hc1, hγhat, hγhat1, hC, hH, hP⟩ :=
    log_columnMoment_sub_height_le d hd cstar hcstar κ hκ
  obtain ⟨c₄, C₄, hc₄, hC₄, herr⟩ := limomA_err d hd cstar hcstar
  obtain ⟨Cq, cq, hCq, hcq, hmean⟩ := limomA_mean_ge d hd cstar hcstar
  obtain ⟨γq, hγq, hsmallq⟩ := limomA_small_quarter hCq
  obtain ⟨γσ, Cσ, hγσ, hσ⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  obtain ⟨γχ, hγχ, hχ⟩ := limomA_small_chi Cσ
  set ε : ℝ := (min c₄ (1 / C₄ ^ 2) / 2) ^ 2 with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨min (c / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, fun R hR ↦ ?_⟩
  obtain ⟨CR', hP'⟩ := hP R hR
  obtain ⟨γb, hγb, -, hblock⟩ := exconv_blockLength_threshold hκ.1 (max 2 (Hstar * (1 + R))) hε0
  refine ⟨min γhat (min cq (min γσ (min γq (min γχ γb)))),
    4 * C + 2 * Real.log 8 + 2 + (1 / 2 + 8 * max CR' 0 + 1), lt_min hγhat (lt_min hcq (lt_min hγσ
      (lt_min hγq (lt_min hγχ hγb)))), by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 8 by norm_num), le_max_right CR' 0],
    fun γ hγ hγR M hM hRot n m hnm hρ ξ hξ q hq hqc hfin ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  have hγ1 : γ ≤ γhat := hγR.trans (min_le_left _ _)
  have hγcq : γ ≤ cq := hγR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγσ' : γ ≤ γσ := hγR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγq' : γ ≤ γq := hγR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hγχ' : γ ≤ γχ := hγR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hγb' : γ ≤ γb := hγR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨hB1, hB2⟩ := hblock γ hγ hγb'
  set h : ℝ := ((blockLength κ γ : ℤ) : ℝ) with hhdef
  have hh2 : 2 ≤ h := (le_max_left _ _).trans hB1
  have hHs : Hstar * (1 + R) ≤ h := (le_max_right _ _).trans hB1
  have hh0 : 0 < h := by linarith
  set Λ := height M.nu γ cstar m n with hΛdef
  have hΛ0 : 0 ≤ Λ := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hγh0 : 0 < γ * h := by positivity
  have hsq : Real.sqrt (γ * h) ≤ min c₄ (1 / C₄ ^ 2) / 2 :=
    (Real.sqrt_le_sqrt hB2).trans_eq (Real.sqrt_sq (by positivity))
  have hqo : q * h * γ ≤ Real.sqrt (γ * h) :=
    (limomA_order hγh0 (hqc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (by positivity)))).trans (by simp)
  have herr' : ∀ (r : ℝ), 1 ≤ r → r ≤ 2 * q * h → ∀ (z : Vec d) (k : ℤ), k ≤ m →
      ∫⁻ ω, ENNReal.ofReal ((1 + cubeError M m z k (1 / 8) ω) ^ r) ∂M.P.toMeasure ≤
        ENNReal.ofReal (2 ^ r) := fun r hr1 hr2 z k hk ↦ by
    have h1 : r * γ ≤ 2 * Real.sqrt (γ * h) :=
      calc r * γ ≤ (2 * q * h) * γ := mul_le_mul_of_nonneg_right hr2 hγ.le
        _ = 2 * (q * h * γ) := by ring
        _ ≤ 2 * Real.sqrt (γ * h) := by linarith only [hqo]
    have h2 : 2 * Real.sqrt (γ * h) ≤ min c₄ (1 / C₄ ^ 2) := by linarith
    refine herr γ hγ M hM hRot m z k hk r hr1 (h1.trans (h2.trans (min_le_left _ _))) ?_
    calc C₄ ^ 2 * (r * γ) ≤ C₄ ^ 2 * (1 / C₄ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans (min_le_right _ _))) (by positivity)
      _ = 1 := by field_simp
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hCR'' : 0 ≤ max CR' 0 := le_max_right _ _
  have hq0 : 0 < q := by linarith
  have hσn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  set Z := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
    (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure with hZdef
  have hX2 : 0 ≤ q ^ 2 * Λ / h := by positivity
  have hX2 : 0 ≤ q ^ 2 * Λ / h := by positivity
  have hK1 : 0 ≤ 4 * C + 2 * Real.log 8 + 2 := by linarith
  have hK2 : 0 ≤ 1 / 2 + 8 * max CR' 0 + 1 := by linarith
  have e : (4 * C + 2 * Real.log 8 + 2 + (1 / 2 + 8 * max CR' 0 + 1)) * (q + q ^ 2 * Λ / h) =
      (1 / 2 + 8 * max CR' 0 + 1) * (q ^ 2 * Λ / h) + (4 * C + 2 * Real.log 8 + 2) * q +
        ((4 * C + 2 * Real.log 8 + 2) * (q ^ 2 * Λ / h) + (1 / 2 + 8 * max CR' 0 + 1) * q) := by ring
  have hfinal : ∀ {A L : ℝ} {K₁ K₂ : ℝ}, K₁ ≤ 4 * C + 2 * Real.log 8 + 2 →
      K₂ ≤ 1 / 2 + 8 * max CR' 0 + 1 → 0 ≤ K₁ → 0 ≤ K₂ →
      A - (K₂ * (q ^ 2 * Λ / h) + K₁ * q) ≤ L →
      A - (4 * C + 2 * Real.log 8 + 2 + (1 / 2 + 8 * max CR' 0 + 1)) * (q + q ^ 2 * Λ / h) ≤ L :=
    fun {A L K₁ K₂} h1 h2 h3 h4 h5 ↦ by
      rw [e]
      linarith only [mul_le_mul_of_nonneg_right h2 hX2, mul_le_mul_of_nonneg_right h1 hq0.le,
        mul_nonneg hK1 hX2, mul_nonneg hK2 hq0.le, h5]
  by_cases hA : 1 ≤ q * (1 - 1 / h)
  · -- Hölder and *The intermittent field*'s Proposition 4.1(3) at the order `p θ`
    have hθ0 : 0 < 1 - 1 / h := by
      have : 1 / h ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh2
      linarith
    have hp2 : 2 ≤ 2 * (q * (1 - 1 / h)) := by linarith
    have hp'c : 2 * (q * (1 - 1 / h)) ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) := by
      have hpow0 : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
      have h1 : min (c / 2) 1 * (γ * h) ^ (-(1 / 2 : ℝ)) ≤ c / 2 * (γ * h) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hpow0
      have hθ1 : 1 - 1 / h ≤ 1 := by
        have : 0 < 1 / h := by positivity
        linarith
      have h2 : q * (1 - 1 / h) ≤ q := mul_le_of_le_one_right hq0.le hθ1
      calc 2 * (q * (1 - 1 / h)) ≤ 2 * (c / 2 * (γ * h) ^ (-(1 / 2 : ℝ))) := by linarith only [h1, h2, hqc]
        _ = c * (γ * h) ^ (-(1 / 2 : ℝ)) := by ring
    obtain ⟨hX0, hXtop, hXabs⟩ := hP' γ hγ hγ1 hHs M hM hRot n hρ (2 * (q * (1 - 1 / h))) hp2 hp'c
      ξ hξ m hnm
    have hHol := limomA_holder_lower d hd cstar hcstar M hM hRot hnm ξ hq hh2
      (fun z ↦ herr' (2 * q * (h - 1)) (by nlinarith only [hq, hh2]) (by nlinarith only [hq0, hh0]) z n (by omega)) hfin
    obtain ⟨hZ0, hlow⟩ := limomA_log_holder (C := C) (CR := max CR' 0) hd hh2 hq hΛ0 (by linarith) hCR'' hA hX0 hXtop hHol
      (hXabs.trans (by gcongr; exact le_max_left _ _))
    exact ⟨hZ0, hfinal (by linarith) (by linarith) (by positivity) (by positivity) hlow⟩
  · -- Jensen and `E[D_Q] ≥ σ̄_m / 2`
    have hθ : q * (1 - 1 / h) < 1 := not_le.1 hA
    have := (finite_cellIndex d n (m - 2)).fintype
    have hsub (y : cellIndex d n (m - 2)) : cube (latticePt n y) n ⊆ cube (0 : Vec d) m :=
      liosc_cube_subset (j := n) (by omega) y.2
    have hY0 : ∀ (y : cellIndex d n (m - 2)) ω,
        0 ≤ dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n := fun y ω ↦
      div_nonneg (compare_average_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)) hσn.le
    have hJ := limomA_jensen M.P.toMeasure (cellIndex d n (m - 2))
      (fun y ω ↦ dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n)
      (fun y ↦ (liratio_measurable_dissipation M m n _ ξ (hsub y)).div_const _) hY0 hq
    have hM2 := hmean γ hγ hγcq (hsmallq γ hγ hγq') M hM hRot n m hnm ξ hξ (sigmaBar M n) hσn
    have hZ2 : ENNReal.ofReal ((sigmaBar M m / sigmaBar M n / 2) ^ q) ≤ Z := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
        show sigmaBar M m / sigmaBar M n / 2 = sigmaBar M m / (2 * sigmaBar M n) by field_simp]
      exact (ENNReal.rpow_le_rpow hM2 hq0.le).trans hJ
    have hd1 := hσ γ hγ hγσ' M hM hRot n m hnm
    have hd2 := hχ γ hγ hγχ'
    have hl3 : 0 ≤ γ * Real.log 3 := mul_nonneg hγ.le (Real.log_nonneg (by norm_num))
    have hd3 : |Real.log (sigmaBar M m / sigmaBar M n) - Λ| ≤ 1 := by nlinarith
    obtain ⟨hZ0, hlow⟩ := limomA_log_jensen hd hh2 hq hΛ0 hθ (K₁ := 4 * C + 2 * Real.log 8 + 2)
      (K₂ := 1 / 2 + 8 * max CR' 0 + 1) (by linarith) (by linarith) hfin (by positivity) hZ2 hd3
    exact ⟨hZ0, hfinal le_rfl le_rfl hK1 hK2 hlow⟩

end LagrangianIntermittency
