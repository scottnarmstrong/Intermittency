module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Similarity.Moments.LowerMain
import LagrangianIntermittency.Similarity.Moments.Renorm
import LagrangianIntermittency.Similarity.Moments.Sigma
import LagrangianIntermittency.Similarity.Moments.UpperMain
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Cubes.Oscillation.Height

/-!
# Theorem 3.9 for `Y = D_Q[ξ]/σ̄_m` (`04-similarity.tex:17-43`)

The lower bound (`limomA_lower`) and the upper bound (`limomA_upper`) for `Y = D_Q[ξ]/σ̄_n`, and the change of
normalisation `|log(σ̄_m/σ̄_n) - H| ≤ 1` give `|log E[Y_m^q] - 2q(q-1)/(d+2) H| ≤ C_R (q + q² H/h)`,
since `A_d(2q) - q = 2 q (q - 1)/(d + 2)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- (e.F.moments) of Theorem 3.9, without the measurability clause. -/
theorem limomA_core (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ R : ℝ, 0 ≤ R → ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ q : ℝ, 1 ≤ q →
    q ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m) ^ q) ∂M.P.toMeasure
      0 < Y ∧ Y < ⊤ ∧
        |Real.log Y.toReal - 2 * q * (q - 1) / (d + 2) * height M.nu γ cstar m n| ≤
          CR * (q + q ^ 2 * height M.nu γ cstar m n / blockLength κ γ) := by
  obtain ⟨cl, hcl0, hcl1, hlow⟩ := limomA_lower d hd cstar hcstar κ hκ
  obtain ⟨cu, hcu0, hcu1, hup⟩ := limomA_upper d hd cstar hcstar κ hκ
  obtain ⟨γs, hγs, -, hsig⟩ := limomA_sigma d hd cstar hcstar
  refine ⟨min cl cu, lt_min hcl0 hcu0, (min_le_left _ _).trans hcl1, fun R hR ↦ ?_⟩
  obtain ⟨γl, CRl, hγl, hCRl, hL⟩ := hlow R hR
  obtain ⟨γu, CRu, hγu, hCRu, hU⟩ := hup R hR
  refine ⟨min γl (min γu γs), CRl + CRu + 1, lt_min hγl (lt_min hγu hγs), by positivity,
    fun γ hγ hγR M hM hRot n m hnm hρ ξ hξ q hq hqc ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  have hγl' : γ ≤ γl := hγR.trans (min_le_left _ _)
  have hγu' : γ ≤ γu := hγR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγs' : γ ≤ γs := hγR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh0 : (0 : ℝ) ≤ ((blockLength κ γ : ℤ) : ℝ) := by
    unfold blockLength; exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hP : 0 ≤ (γ * ((blockLength κ γ : ℤ) : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le hh0) _
  obtain ⟨hfin, hlogU⟩ := hU γ hγ hγu' M hM hRot n m hnm hρ ξ hξ q hq
    (hqc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hP))
  obtain ⟨hZ0, hlogL⟩ := hL γ hγ hγl' M hM hRot n m hnm hρ ξ hξ q hq
    (hqc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hP)) hfin.ne
  have hlogU := hlogU hZ0
  have hσn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hq0 : 0 < q := by linarith
  have hren := limomA_renorm M (n := n) (m := m) ξ hσn hσm q
  have hc0 : 0 < (sigmaBar M n / sigmaBar M m) ^ q := by positivity
  set Z := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
    (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure with hZ
  show let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m) ^ q) ∂M.P.toMeasure
      0 < Y ∧ Y < ⊤ ∧ _
  intro Y
  have hY : Y = ENNReal.ofReal ((sigmaBar M n / sigmaBar M m) ^ q) * Z := hren
  have hY0 : 0 < Y := by rw [hY]; exact ENNReal.mul_pos (by simpa using hc0) hZ0.ne'
  have hYt : Y < ⊤ := by rw [hY]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  refine ⟨hY0, hYt, ?_⟩
  have hZr : 0 < Z.toReal := ENNReal.toReal_pos hZ0.ne' hfin.ne
  have hYr : Y.toReal = (sigmaBar M n / sigmaBar M m) ^ q * Z.toReal := by
    rw [hY, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le]
  have hlogY : Real.log Y.toReal = Real.log Z.toReal - q * Real.log (sigmaBar M m / sigmaBar M n) := by
    rw [hYr, Real.log_mul hc0.ne' hZr.ne', Real.log_rpow (by positivity),
      Real.log_div hσn.ne' hσm.ne', Real.log_div hσm.ne' hσn.ne']
    ring
  have hA : 2 * q * (q - 1) / (d + 2) = growthExponent d (2 * q) - q := by
    unfold growthExponent
    have : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  set Λ := height M.nu γ cstar m n with hΛ
  set X := q ^ 2 * Λ / ((blockLength κ γ : ℤ) : ℝ) with hX
  have hd1 := abs_le.1 ((hsig γ hγ hγs' M hM hRot).1 n m hnm)
  have e1 := mul_le_mul_of_nonneg_left hd1.1 hq0.le
  have e2 := mul_le_mul_of_nonneg_left hd1.2 hq0.le
  have hX0 : 0 ≤ X := by
    rw [hX]
    have : 0 ≤ Λ := gnsplit_height_nonneg hγ hcstar.1 (by omega)
    positivity
  rw [hlogY, hA, abs_le]
  have p1 := mul_nonneg hCRl (add_nonneg hq0.le hX0)
  have p2 := mul_nonneg hCRu (add_nonneg hq0.le hX0)
  constructor <;> linarith only [hlogL, hlogU, e1, e2, p1, p2, hq0, hX0]

end LagrangianIntermittency
