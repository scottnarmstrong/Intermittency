module

public import AZCondensed.Main.Increments.HaarAverage
public import AZCondensed.Main.Increments.OffsetGrowth
public import AZCondensed.Frozen.Defs.structureFunction

/-! From the offset moment estimate to the absolute and relative increment growth bounds. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise

namespace AZCondensed.Increments

noncomputable section

private theorem lintegral_log_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → ℝ≥0∞) (A E : ℝ)
    (hS : ∀ υ, 0 < S υ ∧ S υ < ⊤ ∧ |Real.log (S υ).toReal - A| ≤ E) :
    let D := ∫⁻ υ, S υ ∂μ
    0 < D ∧ D < ⊤ ∧ |Real.log D.toReal - A| ≤ E := by
  intro D
  have hl (υ : Ω) : ENNReal.ofReal (Real.exp (A - E)) ≤ S υ := by
    obtain ⟨hl, -⟩ := abs_le.1 (hS υ).2.2
    rw [← ENNReal.ofReal_toReal (hS υ).2.1.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log (ENNReal.toReal_pos (hS υ).1.ne' (hS υ).2.1.ne)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hu (υ : Ω) : S υ ≤ ENNReal.ofReal (Real.exp (A + E)) := by
    obtain ⟨-, hu⟩ := abs_le.1 (hS υ).2.2
    rw [← ENNReal.ofReal_toReal (hS υ).2.1.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log (ENNReal.toReal_pos (hS υ).1.ne' (hS υ).2.1.ne)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlo : ENNReal.ofReal (Real.exp (A - E)) ≤ D := by
    simpa only [lintegral_const, measure_univ, mul_one, D] using lintegral_mono (μ := μ) hl
  have hhi : D ≤ ENNReal.ofReal (Real.exp (A + E)) := by
    simpa only [lintegral_const, measure_univ, mul_one, D] using lintegral_mono (μ := μ) hu
  have hdpos : 0 < D := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le hlo
  have hdfin : D < ⊤ := hhi.trans_lt ENNReal.ofReal_lt_top
  have hloglo : A - E ≤ Real.log D.toReal := by
    rw [← Real.log_exp (A - E)]
    apply Real.log_le_log (Real.exp_pos _)
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.toReal_mono hdfin.ne hlo
  have hloghi : Real.log D.toReal ≤ A + E := by
    rw [← Real.log_exp (A + E)]
    apply Real.log_le_log (ENNReal.toReal_pos hdpos.ne' hdfin.ne)
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
  exact ⟨hdpos, hdfin, abs_le.2 ⟨by linarith, by linarith⟩⟩

variable (inc_vector : ∀ {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
    (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (_hyz : y ∈ cube z (m - 2))
    (obs : Observation d n)
    (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
    vecDot (observationVector M n e' obs z m y ω) ξ =
      observationValue n e' obs y
        (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
        (harmonicCubeGrad M z m ω ξ))

variable (inc_induction : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
      (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C₀ : ℝ, 256 ≤ C₀ ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ m : ℤ, n + 2 ≤ m → ∀ k : Fin d → ℤ,
      let S := observationMoment M n e' obs p m k
      0 < S ∧ S < ⊤ ∧
        |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (m - n - 2)| ≤
          C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - n - 2))

include inc_vector inc_induction

/-- Equation (9.13). The increment structure function is positive and finite and satisfies the
absolute logarithmic growth bound. -/
theorem increment_growth_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ (e e' : Vec d) (he : vecNorm e = 1) (he' : vecNorm e' = 1),
    ∀ (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)),
    M.nu ^ 2 * γ ≤ lam / blockLength γ * cstar * r ^ (2 * γ) →
      let D := incrementStructure M e e' p m r he he' hp hr hrm
      0 < D ∧ D < ⊤ ∧
        |Real.log D.toReal - growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)| ≤
          C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r) := by
  obtain ⟨c, hc, hc₁, hoffset⟩ := offset_growth_of_inputs inc_induction d hd cstar hcstar
  refine ⟨c, hc, hc₁, fun lam hlam ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, hoffset⟩ := hoffset lam hlam
  refine ⟨C, γ₀, hC, hγ₀, hγ₀max, ?_⟩
  intro γ hγ hγmax p hp hpmax M hM hR m e e' he he' r hr hrm hmol
  dsimp only
  rw [incrementStructure_eq_offset_integral_of_inputs inc_vector M hR e e' p m r he he' hp hr hrm]
  let ν : Measure (cube (0 : Vec d) 0) := Measure.comap Subtype.val volume
  let : IsProbabilityMeasure ν := ⟨increment_offset_measure_univ⟩
  exact lintegral_log_bound ν _ _ _
    (hoffset γ hγ hγmax p hp hpmax M hM hR m e' he' r hr hrm hmol)

/-- Equation (9.14). The logarithm of the increment structure ratio has the stated uniform drift
relative to any reference scale between five and six triadic steps from `r`. -/
theorem increment_growth_ratio_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ (e e' : Vec d) (he : vecNorm e = 1) (he' : vecNorm e' = 1),
    ∀ (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)),
    M.nu ^ 2 * γ ≤ lam / blockLength γ * cstar * r ^ (2 * γ) →
    ∀ m₀ : ℤ, m₀ ≤ m → ∀ hrm₀ : r ≤ (3 : ℝ) ^ (m₀ - 5), (3 : ℝ) ^ m₀ / r ≤ 3 ^ 6 →
      let D := incrementStructure M e e' p m r he he' hp hr hrm
      let D₀ := incrementStructure M e e' p m₀ r he he' hp hr hrm₀
      |Real.log (D.toReal / D₀.toReal) - Real.log 3 * growthExponent d p * γ * (m - m₀)| ≤
        C * p * Real.sqrt γ + C / blockLength γ * Real.log 3 * growthExponent d p * γ * (m - m₀) := by
  obtain ⟨c, hc, hc₁, hgrowth⟩ := increment_growth_of_inputs inc_vector inc_induction d hd cstar hcstar
  refine ⟨c, hc, hc₁, fun lam hlam ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, hgrowth⟩ := hgrowth lam hlam
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let K := C * (2 + 12 * Real.log 3)
  have hCK : C ≤ K := by
    dsimp [K]
    nlinarith only [hC, mul_nonneg (show 0 ≤ C by linarith) hlog3.le]
  refine ⟨K, γ₀, hC.trans hCK, hγ₀, hγ₀max, ?_⟩
  intro γ hγ hγmax p hp hpmax M hM hR m e e' he he' r hr hrm hmol m₀ hm₀ hrm₀ hr₀ D D₀
  have hg (j : ℤ) (hj : r ≤ (3 : ℝ) ^ (j - 5)) :=
    hgrowth γ hγ hγmax p hp hpmax M hM hR j e e' he he' r hr hj hmol
  obtain ⟨hDpos, hDfin, hD⟩ := hg m hrm
  obtain ⟨hD₀pos, hD₀fin, hD₀⟩ := hg m₀ hrm₀
  let A := growthExponent d p * γ
  let L₀ := Real.log ((3 : ℝ) ^ m₀ / r)
  let L := Real.log ((3 : ℝ) ^ m / r)
  let T : ℝ := Real.log 3 * ((m : ℝ) - m₀)
  let b := C / blockLength γ * A
  let a := p * Real.sqrt γ
  have hA : 0 ≤ A := by dsimp [A, growthExponent]; positivity
  have hA' : A ≤ a := increment_exponent_gamma_le d hp hγ (hγmax.trans hγ₀max) hc₁ hpmax
  have hh := increment_blockLength_one_le hγ (hγmax.trans hγ₀max)
  have hhpos : 0 < (blockLength γ : ℝ) := by linarith
  have hT : 0 ≤ T := mul_nonneg hlog3.le (sub_nonneg.mpr (by exact_mod_cast hm₀))
  have hL₀ : L₀ ≤ 6 * Real.log 3 := by
    have hb := Real.log_le_log (by positivity) hr₀
    rwa [Real.log_pow] at hb
  have hL : L = T + L₀ := by
    dsimp [L, T, L₀]
    rw [Real.log_div (by positivity : (3 : ℝ) ^ m ≠ 0) hr.ne',
      Real.log_div (by positivity : (3 : ℝ) ^ m₀ ≠ 0) hr.ne', Real.log_zpow, Real.log_zpow]
    ring
  have hb : 0 ≤ b := mul_nonneg (div_nonneg (by linarith) hhpos.le) hA
  have hb' : b ≤ C * a := by
    calc
      b ≤ C * A := mul_le_mul_of_nonneg_right ((div_le_iff₀ hhpos).2
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (show 0 ≤ C by linarith))) hA
      _ ≤ C * a := mul_le_mul_of_nonneg_left hA' (by linarith)
  have hbL : b * L₀ ≤ (C * a) * (6 * Real.log 3) :=
    (mul_le_mul_of_nonneg_left hL₀ hb).trans (mul_le_mul_of_nonneg_right hb' (by positivity))
  have hT' : b * T ≤ K / blockLength γ * A * T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hCK hhpos.le) hA) hT
  have h₁ : |Real.log D.toReal - A * L| ≤ C * a + b * L := by
    simpa only [D, A, L, a, b, mul_assoc] using hD
  have h₀ : |Real.log D₀.toReal - A * L₀| ≤ C * a + b * L₀ := by
    simpa only [D₀, A, L₀, a, b, mul_assoc] using hD₀
  rw [Real.log_div (ENNReal.toReal_pos hDpos.ne' hDfin.ne).ne'
    (ENNReal.toReal_pos hD₀pos.ne' hD₀fin.ne).ne']
  calc
    _ = |(Real.log D.toReal - A * L) - (Real.log D₀.toReal - A * L₀)| := by
      congr 1
      rw [hL]
      dsimp [A, T]
      ring
    _ ≤ |Real.log D.toReal - A * L| + |Real.log D₀.toReal - A * L₀| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (Real.log D.toReal - A * L) 0 (Real.log D₀.toReal - A * L₀)
    _ ≤ C * a + b * L + (C * a + b * L₀) := add_le_add h₁ h₀
    _ = 2 * C * a + 2 * (b * L₀) + b * T := by rw [hL]; ring
    _ ≤ K * a + K / blockLength γ * A * T := by
      calc
        _ ≤ 2 * C * a + 2 * ((C * a) * (6 * Real.log 3)) + K / blockLength γ * A * T := by
          linarith only [hbL, hT']
        _ = _ := by dsimp [K]; ring
    _ = _ := by dsimp [A, a, T]; ring

/-- Theorem 9.3. Uniform absolute and relative growth of the increment structure function, with an
order constant that also witnesses the uniform cell-growth statement. -/
theorem increments_of_inputs (fixed_p_growth : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
    ∀ m : ℤ, n + 2 ≤ m →
      0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
      |Real.log ((structureFunction M n e e' p m).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
        C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2))) (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    (∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
      ∀ m : ℤ, n + 2 ≤ m →
        0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
        |Real.log ((structureFunction M n e e' p m).toReal /
            (structureFunction M n e e' p (n + 2)).toReal) -
          Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
          C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2))) ∧
    (∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℤ, ∀ (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1),
      ∀ (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)),
      M.nu ^ 2 * γ ≤ lam / blockLength γ * cstar * r ^ (2 * γ) →
        haveI := neZero_of_model M
        let D := incrementStructure M e e' p m r he he' hp hr hrm
        (AEMeasurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
            ⨍⁻ x in rotCube t.2.1 0 (m - 2),
              ENNReal.ofReal (|solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m)
                  (coeffField M.nu m t.1)
                  (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2) e 0
                  (x + r • matVecMul t.2.1 e') -
                solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m)
                  (coeffField M.nu m t.1)
                  (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2) e 0
                  x| ^ p) ∂volume)
          (M.P.toMeasure.prod (haarO d)) ∧
          0 < D ∧ D < ⊤ ∧
          |Real.log D.toReal - growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)| ≤
            C * p * Real.sqrt γ +
              C / blockLength γ * growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)) ∧
        ∀ m₀ : ℤ, m₀ ≤ m → ∀ hrm₀ : r ≤ (3 : ℝ) ^ (m₀ - 5),
          (3 : ℝ) ^ m₀ / r ≤ 3 ^ 6 →
          let D₀ := incrementStructure M e e' p m₀ r he he' hp hr hrm₀
          |Real.log (D.toReal / D₀.toReal) - Real.log 3 * growthExponent d p * γ * (m - m₀)| ≤
            C * p * Real.sqrt γ + C / blockLength γ * Real.log 3 * growthExponent d p * γ * (m - m₀)) := by
  obtain ⟨cCell, hcCell, hcCell₁, hCell⟩ := fixed_p_growth d hd cstar hcstar
  obtain ⟨cAbs, hcAbs, _, hAbs⟩ := increment_growth_of_inputs inc_vector inc_induction d hd cstar hcstar
  obtain ⟨cRat, hcRat, _, hRat⟩ := increment_growth_ratio_of_inputs inc_vector inc_induction d hd cstar hcstar
  let c := min cCell (min cAbs cRat)
  have hc : 0 < c := lt_min hcCell (lt_min hcAbs hcRat)
  have hcC : c ≤ cCell := min_le_left _ _
  have hcA : c ≤ cAbs := (min_le_right _ _).trans (min_le_left _ _)
  have hcR : c ≤ cRat := (min_le_right _ _).trans (min_le_right _ _)
  have hpower {γ : ℝ} (hγ : 0 < γ) (hγmax : γ ≤ 1 / 4) :
      0 ≤ (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le (zero_le_one.trans (increment_blockLength_one_le hγ hγmax))) _
  refine ⟨c, hc, hcC.trans hcCell₁, fun lam hlam ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, hCell⟩ := hCell lam hlam
    refine ⟨C, γ₀, hC, hγ₀, hγ₀max, fun γ hγ hγmax p hp hpmax ↦ ?_⟩
    exact hCell γ hγ hγmax p hp
      (hpmax.trans (mul_le_mul_of_nonneg_right hcC (hpower hγ (hγmax.trans hγ₀max))))
  · obtain ⟨CA, γA, hCA, hγA, hγAmax, hAbs⟩ := hAbs lam hlam
    obtain ⟨CR, γR, hCR, hγR, _, hRat⟩ := hRat lam hlam
    let C := max CA CR
    have hCA' : CA ≤ C := le_max_left _ _
    have hCR' : CR ≤ C := le_max_right _ _
    refine ⟨C, min γA γR, hCA.trans hCA', lt_min hγA hγR,
      (min_le_left _ _).trans hγAmax, ?_⟩
    intro γ hγ hγmax p hp hpmax M hM hR m e e' he he' r hr hrm hmol
    have hγmaxA := hγmax.trans (min_le_left γA γR)
    have hγmaxR := hγmax.trans (min_le_right γA γR)
    have hpow := hpower hγ (hγmaxA.trans hγAmax)
    have hpA := hpmax.trans (mul_le_mul_of_nonneg_right hcA hpow)
    have hpR := hpmax.trans (mul_le_mul_of_nonneg_right hcR hpow)
    let := neZero_of_model M
    obtain ⟨hpos, hfin, habs⟩ := hAbs γ hγ hγmaxA p hp hpA M hM hR m e e' he he' r hr hrm hmol
    have hh := increment_blockLength_one_le hγ (hγmaxA.trans hγAmax)
    have hh' : 0 ≤ (blockLength γ : ℝ) := by linarith
    have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
    have hγp : 0 ≤ p := by linarith
    refine ⟨⟨(measurable_rotated_increment M hR m e e' he' r hr hrm p).2.aemeasurable,
      hpos, hfin, ?_⟩, ?_⟩
    · have hL : 0 ≤ Real.log ((3 : ℝ) ^ m / r) := Real.log_nonneg ((le_div_iff₀ hr).2
        (by simpa only [one_mul] using hrm.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))))
      exact habs.trans (add_le_add (by gcongr)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCA' hh') hA) hγ.le) hL))
    · intro m₀ hm₀ hrm₀ hnear
      have hm₀' : 0 ≤ (m : ℝ) - m₀ := sub_nonneg.mpr (by exact_mod_cast hm₀)
      have h := hRat γ hγ hγmaxR p hp hpR M hM hR m e e' he he' r hr hrm hmol m₀ hm₀ hrm₀ hnear
      exact h.trans (add_le_add (by gcongr) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCR' hh')
          (Real.log_nonneg (by norm_num))) hA) hγ.le) hm₀'))

end

end AZCondensed.Increments
