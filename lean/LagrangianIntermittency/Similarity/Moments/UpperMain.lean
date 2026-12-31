module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Frozen.chainOscillation_moment_growing_le
import LagrangianIntermittency.Similarity.Moments.Arith
import LagrangianIntermittency.Similarity.Moments.Cell
import LagrangianIntermittency.Similarity.Moments.Err
import LagrangianIntermittency.Similarity.Moments.Sigma
import IntermittentField.Exponents.Conventions.Real
import LagrangianIntermittency.Similarity.Moments.Step3
import LagrangianIntermittency.Similarity.Moments.Upper
import LagrangianIntermittency.Cubes.Oscillation.Arith
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Cubes.Oscillation.Height
import IntermittentField.Heights.Profile

/-!
# The upper bound for `log E[Y^q]` (Theorem 3.9, Steps 2 and 3, `04-similarity.tex:39-43`)

`Y = D_Q[ξ]/σ̄_n`. For `m ≥ n + k_b + 6`: Hölder (`limomA_holder_upper`) and Proposition 4.3 at the order
`2qh/(h-1)`. For `m < n + k_b + 6`: `limomA_step3`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- Step 2 (Hölder, Proposition 4.3): `E[Y^q] < ∞` and `log E[Y^q] ≤ q L₀ + 2 q (A_d(r)/r) Λ''`. -/
theorem limomA_upper_two (M : ABKModel d) [NeZero d] {n m : ℤ} (hnm : n + 3 ≤ m - 2) (ξ : Vec d)
    {s : ℝ} (hs : 0 < s) {q h C₁ C Λ'' : ℝ} (hq : 1 ≤ q) (hh : 2 ≤ h) (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    (hdis : ∀ (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d),
      dissipation M m (cube (latticePt n y) n) ξ ω / s ≤ C₁ *
        (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
          chainOscillation M m ξ n y (n + 3) ω ^ 2)
    (herr : ∀ z : Vec d, ∫⁻ ω, ENNReal.ofReal ((1 + cubeError M m z (n + 3) (1 / 8) ω) ^ (4 * q * h))
      ∂M.P.toMeasure ≤ ENNReal.ofReal (2 ^ (4 * q * h)))
    (hosc : (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y (n + 3) ω ^ (2 * q * h / (h - 1))) ∂M.P.toMeasure) ^
          (1 / (2 * q * h / (h - 1))) ≤ ENNReal.ofReal (C * Real.exp Λ'')) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure) < ⊤ ∧
      (0 < (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure) →
      Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure).toReal ≤
        q * (Real.log C₁ + 4 * Real.log 2 + 2 * Real.log C) + 2 * q * Λ'') := by
  have hq0 : 0 < q := by linarith
  have hB₀0 : 0 < C * Real.exp Λ'' := by positivity
  have hZ := limomA_holder_upper M hnm ξ hs hq hh (by linarith) hB₀0.le hdis herr hosc
  have hlt := lt_of_le_of_lt hZ ENNReal.ofReal_lt_top
  refine ⟨hlt, fun hZ0 ↦ ?_⟩
  have hZr := ENNReal.toReal_pos hZ0.ne' hlt.ne
  have hZle := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hlog := Real.log_le_log hZr hZle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by linarith), Real.log_rpow (by norm_num), Real.log_rpow hB₀0,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  nlinarith [Real.log_nonneg hC]

/-- Step 2 assembled: the bound of `limomA_upper_two` in the form of `limomA_arith_upper`. -/
theorem limomA_upper_large (d : ℕ) (hd : 2 ≤ d) (M : ABKModel d) [NeZero d] {n m : ℤ}
    (hnm : n + 3 ≤ m - 2) (ξ : Vec d) {q h C Cd Λ Λ'' R : ℝ} (hq : 1 ≤ q) (hh : 2 ≤ h)
    (hCd : 1 ≤ Cd) (hC : 1 ≤ C) (hR : 0 ≤ R) (hΛ : 0 ≤ Λ)
    (hΛ'' : Λ'' ≤ Λ * (1 + C * (1 + R) / h))
    (hdis : ∀ y ∈ cellIndex d n (m - 2), ∀ ω : ℤ → ShellField d,
      dissipation M m (cube (latticePt n y) n) ξ ω ≤ Cd * sigmaBar M (n + 3) *
        (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
          chainOscillation M m ξ n y (n + 3) ω ^ 2)
    (hs3 : sigmaBar M (n + 3) ≤ Real.exp 1 * sigmaBar M n)
    (herr : ∀ z : Vec d, ∫⁻ ω, ENNReal.ofReal ((1 + cubeError M m z (n + 3) (1 / 8) ω) ^ (4 * q * h))
      ∂M.P.toMeasure ≤ ENNReal.ofReal (2 ^ (4 * q * h)))
    (hosc : (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y (n + 3) ω ^ (2 * q * h / (h - 1))) ∂M.P.toMeasure) ^
          (1 / (2 * q * h / (h - 1))) ≤ ENNReal.ofReal (C * Real.exp
            (growthExponent d (2 * q * h / (h - 1)) / (2 * q * h / (h - 1)) * Λ''))) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure) < ⊤ ∧
      (0 < (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure) →
      Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure).toReal ≤
        growthExponent d (2 * q) * Λ + (Real.log (Cd * Real.exp 1) + 4 * Real.log 2 + 2 * Real.log C) * q +
          (1 + 2 * C * (1 + R)) * (q ^ 2 * Λ / h)) := by
  have hσn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hC₁1 : 1 ≤ Cd * Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith [Real.exp_pos 1]
  have hdis' : ∀ (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d),
      dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n ≤ Cd * Real.exp 1 *
        (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
          chainOscillation M m ξ n y (n + 3) ω ^ 2 := fun y ω ↦ by
    rw [div_le_iff₀ hσn]
    have hE0 : 0 ≤ cubeError M m (latticePt n y) (n + 3) (1 / 8) ω :=
      homogErrorS_nonneg (by norm_num) ..
    have hP : 0 ≤ (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
        chainOscillation M m ξ n y (n + 3) ω ^ 2 := by positivity
    calc _ ≤ Cd * sigmaBar M (n + 3) * (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
          chainOscillation M m ξ n y (n + 3) ω ^ 2 := hdis y y.2 ω
      _ = (Cd * ((1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
          chainOscillation M m ξ n y (n + 3) ω ^ 2)) * sigmaBar M (n + 3) := by ring
      _ ≤ (Cd * ((1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
          chainOscillation M m ξ n y (n + 3) ω ^ 2)) * (Real.exp 1 * sigmaBar M n) :=
        mul_le_mul_of_nonneg_left hs3 (by positivity)
      _ = _ := by ring
  obtain ⟨hfin, hlog⟩ := limomA_upper_two M hnm ξ hσn hq hh hC₁1 hC hdis' herr hosc
  refine ⟨hfin, fun hZ0 ↦ ?_⟩
  exact limomA_arith_upper hd hh hq hΛ (by linarith) hR hΛ'' (by simpa only [mul_assoc] using hlog hZ0)

/-- Step 3: `log E[Y^q] ≤ q (log 8 + d (m - n) log 3 + log (σ̄_m/σ̄_n))`. -/
theorem limomA_upper_three (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {γ : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hnm : n + 2 ≤ m) (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) {s : ℝ} (hs : 0 < s)
    {q : ℝ} (hq : 1 ≤ q)
    (herr : ∫⁻ ω, ENNReal.ofReal ((1 + cubeError M m 0 m (1 / 8) ω) ^ (2 * q)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (2 ^ (2 * q))) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure) < ⊤ ∧
      (0 < (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure) →
      Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure).toReal ≤
        q * (Real.log 8 + d * (m - n).toNat * Real.log 3 + Real.log (sigmaBar M m / s))) := by
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hq0 : 0 < q := by linarith
  have hZ := limomA_step3 d hd cstar hcstar M hM hRot hnm ξ hξ hs hq herr
  have hlt := lt_of_le_of_lt hZ ENNReal.ofReal_lt_top
  refine ⟨hlt, fun hZ0 ↦ ?_⟩
  have hb0 : 0 < 8 * (3 : ℝ) ^ (d * (m - n).toNat) * (sigmaBar M m / s) := by positivity
  have hZr := ENNReal.toReal_pos hZ0.ne' hlt.ne
  have hZle := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hlog := Real.log_le_log hZr hZle
  rw [Real.log_rpow hb0, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

/-- Steps 2 and 3: `E[Y^q] < ∞` and `log E[Y^q] ≤ A_d(2q) H + C_R (q + q² H/h)`. -/
theorem limomA_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cu : ℝ, 0 < cu ∧ cu ≤ 1 ∧ ∀ R : ℝ, 0 ≤ R → ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ q : ℝ, 1 ≤ q →
    q ≤ cu * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure) < ⊤ ∧
      (0 < (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure) →
      Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure).toReal ≤
        growthExponent d (2 * q) * height M.nu γ cstar m n +
          CR * (q + q ^ 2 * height M.nu γ cstar m n / blockLength κ γ)) := by
  obtain ⟨c₄, C₄, hc₄, hC₄, herr⟩ := limomA_err d hd cstar hcstar
  obtain ⟨Cd, hCd, hdis⟩ := limomA_dissipation_le_osc d hd cstar hcstar
  obtain ⟨γs, hγs, hγs4, hsig⟩ := limomA_sigma d hd cstar hcstar
  obtain ⟨kb, hkb4, hosc⟩ := chainOscillation_moment_growing_le d hd
  obtain ⟨cx, γx, C, Hx, hcx, hcx1, hγx, hC1, hHx1, hOsc⟩ := hosc cstar hcstar κ hκ
  set ε : ℝ := (min c₄ (1 / C₄ ^ 2)) ^ 2 with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨cx / 4, by positivity, by linarith, fun R hR ↦ ?_⟩
  obtain ⟨γb, hγb, -, hblock⟩ := exconv_blockLength_threshold hκ.1 (max 2 (Hx * (1 + R))) hε0
  have hCd1 : 1 ≤ Cd * Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith [Real.exp_pos 1]
  have hl1 : 0 ≤ Real.log (Cd * Real.exp 1) := Real.log_nonneg hCd1
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hK3 : 0 ≤ Real.log 8 + d * (kb + 6) * Real.log 3 + 1 := by positivity
  have hK2 : 0 ≤ 1 + 2 * C * (1 + R) := by positivity
  have hL0 : 0 ≤ Real.log (Cd * Real.exp 1) + 4 * Real.log 2 + 2 * Real.log C := by positivity
  refine ⟨min γx (min γs γb), (Real.log (Cd * Real.exp 1) + 4 * Real.log 2 + 2 * Real.log C) +
    (1 + 2 * C * (1 + R)) + (Real.log 8 + d * (kb + 6) * Real.log 3 + 1), lt_min hγx (lt_min hγs hγb),
    by positivity,
    fun γ hγ hγR M hM hRot n m hnm hρ ξ hξ q hq hqc ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  have hγx' : γ ≤ γx := hγR.trans (min_le_left _ _)
  have hγs' : γ ≤ γs := hγR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγb' : γ ≤ γb := hγR.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hB1, hB2⟩ := hblock γ hγ hγb'
  set h : ℝ := ((blockLength κ γ : ℤ) : ℝ) with hhdef
  have hh2 : 2 ≤ h := (le_max_left _ _).trans hB1
  have hHs : Hx * (1 + R) ≤ h := (le_max_right _ _).trans hB1
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hq0 : 0 < q := by linarith
  set Λ := height M.nu γ cstar m n with hΛdef
  have hΛ0 : 0 ≤ Λ := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hγh0 : 0 < γ * h := by positivity
  have hsq : Real.sqrt (γ * h) ≤ min c₄ (1 / C₄ ^ 2) :=
    (Real.sqrt_le_sqrt hB2).trans_eq (Real.sqrt_sq (by positivity))
  have hqo : q * h * γ ≤ cx / 4 * Real.sqrt (γ * h) := limomA_order hγh0 hqc
  have hqo' : 4 * q * h * γ ≤ min c₄ (1 / C₄ ^ 2) := by
    have h1 : cx / 4 * Real.sqrt (γ * h) ≤ 1 / 4 * Real.sqrt (γ * h) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith only [hqo, h1, hsq]
  have herr' : ∀ (r : ℝ), 1 ≤ r → r ≤ 4 * q * h → ∀ (z : Vec d) (k : ℤ), k ≤ m →
      ∫⁻ ω, ENNReal.ofReal ((1 + cubeError M m z k (1 / 8) ω) ^ r) ∂M.P.toMeasure ≤
        ENNReal.ofReal (2 ^ r) := fun r hr1 hr2 z k hk ↦ by
    have h1 : r * γ ≤ min c₄ (1 / C₄ ^ 2) :=
      (mul_le_mul_of_nonneg_right hr2 hγ.le).trans (by linarith only [hqo'])
    refine herr γ hγ M hM hRot m z k hk r hr1 (h1.trans (min_le_left _ _)) ?_
    calc C₄ ^ 2 * (r * γ) ≤ C₄ ^ 2 * (1 / C₄ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (min_le_right _ _)) (by positivity)
      _ = 1 := by field_simp
  obtain ⟨hd1, hd2⟩ := hsig γ hγ hγs' M hM hRot
  have hσn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hA : q ≤ growthExponent d (2 * q) := by
    unfold growthExponent
    rw [le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [this, hq]
  have hX0 : 0 ≤ q ^ 2 * Λ / h := by positivity
  by_cases hmk : n + kb + 6 ≤ m
  · -- Step 2
    have hn3 : n + 3 ≤ m - 2 := by omega
    obtain ⟨-, hMom⟩ := hOsc R hR γ hγ hγx' hHs M hM hRot ξ hξ n m hmk hρ (n + 3) le_rfl
      (by omega) (2 * q * h / (h - 1)) (by rw [le_div_iff₀ hh1]; nlinarith only [hq, hh0]) (by
        have : 2 * q * h / (h - 1) ≤ 4 * q := by rw [div_le_iff₀ hh1]; nlinarith only [hq0, hh2]
        calc 2 * q * h / (h - 1) ≤ 4 * q := this
          _ ≤ 4 * (cx / 4 * (γ * h) ^ (-(1 / 2 : ℝ))) := by linarith
          _ = _ := by ring)
    have hH'Λ := height_sub_mem (ν := M.nu) (cstar := cstar) hγ hcstar.1
      (m := m) (l := n) (l' := n + 3 - 2) (by omega) (by omega)
    have hH'0 : 0 ≤ height M.nu γ cstar m (n + 3 - 2) := gnsplit_height_nonneg hγ hcstar.1 (by omega)
    have hΛ'' : height M.nu γ cstar m (n + 3 - 2) + C / h *
        heightError R (height M.nu γ cstar m (n + 3 - 2)) ≤ Λ * (1 + C * (1 + R) / h) := by
      have h1 : heightError R (height M.nu γ cstar m (n + 3 - 2)) ≤
          (1 + R) * height M.nu γ cstar m (n + 3 - 2) := min_le_left _ _
      have h2 : height M.nu γ cstar m (n + 3 - 2) ≤ Λ := by linarith [hH'Λ.1]
      calc _ ≤ height M.nu γ cstar m (n + 3 - 2) + C / h *
            ((1 + R) * height M.nu γ cstar m (n + 3 - 2)) := by gcongr
        _ = height M.nu γ cstar m (n + 3 - 2) * (1 + C * (1 + R) / h) := by ring
        _ ≤ _ := by gcongr
    obtain ⟨hfin, hlog⟩ := limomA_upper_large d hd M hn3 ξ hq hh2 hCd hC1 hR hΛ0 hΛ''
      (fun y hy ω ↦ hdis γ M hM hRot n m hn3 y hy ξ ω) (hd2 n)
      (fun z ↦ herr' (4 * q * h) (by nlinarith only [hq, hh2]) le_rfl z (n + 3) (by omega)) hMom
    refine ⟨hfin, fun hZ0 ↦ ?_⟩
    have := hlog hZ0
    nlinarith only [this, mul_nonneg hL0 hq0.le, mul_nonneg hK2 hX0, mul_nonneg hK3 (add_nonneg hq0.le hX0),
      mul_nonneg hL0 hX0, mul_nonneg hK2 hq0.le]
  · -- Step 3
    obtain ⟨hfin, hlog⟩ := limomA_upper_three d hd cstar hcstar M hM hRot hnm ξ hξ hσn hq
      (by simpa using herr' (2 * q) (by linarith) (by nlinarith only [hq0, hh2]) 0 m le_rfl)
    refine ⟨hfin, fun hZ0 ↦ ?_⟩
    have hlog := hlog hZ0
    have hd3 := (abs_le.1 (hd1 n m hnm)).2
    have hk6 : (m - n).toNat ≤ kb + 5 := by omega
    have h4 : (d : ℝ) * (m - n).toNat * Real.log 3 ≤ d * (kb + 6) * Real.log 3 := by
      have : ((m - n).toNat : ℝ) ≤ kb + 6 := by
        have : ((m - n).toNat : ℝ) ≤ ((kb + 5 : ℕ) : ℝ) := by exact_mod_cast hk6
        push_cast at this; linarith
      gcongr
    have e1 := mul_le_mul_of_nonneg_left h4 hq0.le
    have e2 : q * Real.log (sigmaBar M m / sigmaBar M n) ≤ q * (Λ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0.le
    have e3 := mul_le_mul_of_nonneg_right hA hΛ0
    nlinarith only [hlog, e1, e2, e3, mul_nonneg hL0 hq0.le, mul_nonneg hK2 hX0,
      mul_nonneg hK3 hX0, mul_nonneg hL0 hX0, mul_nonneg hK2 hq0.le, hl8, hq0]

end LagrangianIntermittency
