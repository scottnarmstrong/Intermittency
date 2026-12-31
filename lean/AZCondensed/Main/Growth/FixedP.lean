module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-! # Uniform growth of cell moments

The range conversion, normalization of the observation direction, and
subtraction of the base-scale logarithmic estimate in the fixed-order theorem.
Adapted from `AnomalousScaling/Proof/Main/Normalization.lean`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed

noncomputable section

/-- Theorem 9.2 (choose range). The choice of the order constant from the local range constant is
uniform in the molecular parameter and implies the local range conditions. -/
theorem fixed_p_growth_range (C₀ : ℝ) (hC₀ : 256 ≤ C₀) :
    let c := C₀ ^ (-(1 / 2 : ℝ))
    0 < c ∧ c ≤ 1 ∧ C₀⁻¹ ≤ 1 / 4 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ C₀⁻¹ → 2 ≤ p →
        p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
        p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ := by
  dsimp only
  have hC : 0 < C₀ := by linarith
  have hCinv : C₀⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hC (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine ⟨Real.rpow_pos_of_pos hC _, Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith) (by norm_num), hCinv, ?_⟩
  intro γ p hγ hγmax hp hrange
  have hh : 0 < (blockLength γ : ℝ) :=
    Int.cast_pos.2 (Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith [hγmax.trans hCinv])).ne)))
  have hx : 0 < γ * (blockLength γ : ℝ) := mul_pos hγ hh
  have hsquare (x : ℝ) (hx : 0 < x) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
    rw [show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
  have hs := pow_le_pow_left₀ (show 0 ≤ p by linarith) hrange 2
  rw [mul_pow, hsquare _ hC, hsquare _ hx] at hs
  calc
    p ^ 2 * γ * blockLength γ = p ^ 2 * (γ * blockLength γ) := by ring
    _ ≤ C₀⁻¹ * (γ * blockLength γ)⁻¹ * (γ * blockLength γ) :=
      mul_le_mul_of_nonneg_right hs hx.le
    _ = C₀⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]

variable {d : ℕ}

private theorem growth_direction_norm_pos {v : Vec d} (hv : v ≠ 0) :
    0 < Book.Ch02.vecNorm v := by
  apply norm_pos_iff.mpr
  intro h
  exact hv (by simpa using congrArg WithLp.ofLp h)

private theorem growth_unit_direction_norm {v : Vec d} (hv : v ≠ 0) :
    Book.Ch02.vecNorm ((Book.Ch02.vecNorm v)⁻¹ • v) = 1 := by
  rw [Algsuperdiff.Section5.Support.vecNorm_smul,
    abs_of_pos (inv_pos.mpr (growth_direction_norm_pos hv)),
    inv_mul_cancel₀ (growth_direction_norm_pos hv).ne']

private theorem growth_cell_observation_smul (M : ABKModel d) (n m : ℤ)
    (e' : Vec d) (p a : ℝ) (z : Fin d → ℤ) :
    observationMoment M n (a • e') none p m z =
      ENNReal.ofReal (|a| ^ p) * observationMoment M n e' none p m z := by
  have hvec (x y : Vec d) (ω : ℤ → ShellField d) :
      observationVector M n (a • e') none x m y ω =
        a • observationVector M n e' none x m y ω := by
    funext i
    simp only [observationVector, observationValue, vecDot_smul_left, Pi.smul_apply, smul_eq_mul]
  have ha := Real.rpow_nonneg (abs_nonneg a) p
  simp only [observationMoment, hvec, Algsuperdiff.Section5.Support.vecNorm_smul,
    Real.mul_rpow (abs_nonneg a) (Book.Ch02.vecNorm_nonneg _), latticeAverage,
    ← mul_finsum_mem, mul_div_assoc, ENNReal.ofReal_mul ha,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Theorem 9.2 (unit observation). The normalized cell moment is the observation moment in the unit
direction. -/
theorem cell_moment_eq_unit_observation_of_inputs
    (cell_observation_moment_eq : ∀ {d : ℕ} (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m)
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) (n m : ℤ) (hm : n + 2 ≤ m)
    (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1) (he' : e' ≠ 0)
    (p : ℝ) (hp : 1 ≤ p) :
    structureFunction M n e e' p m =
      observationMoment M n ((Book.Ch02.vecNorm e')⁻¹ • e') none p m 0 := by
  have hnorm := growth_direction_norm_pos he'
  rw [growth_cell_observation_smul,
    cell_observation_moment_eq M γ cstar hM hR n m 0 e e' hm he he' p hp,
    ← mul_assoc, abs_of_pos (inv_pos.mpr hnorm),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hnorm.le) _),
    ← Real.mul_rpow (inv_nonneg.mpr hnorm.le) hnorm.le,
    inv_mul_cancel₀ hnorm.ne', Real.one_rpow, ENNReal.ofReal_one, one_mul]

/-- Theorem 9.2. Uniform normalized growth of the cell moments, also the display (9.9), conditional
on the cell identity and observation growth lemma. -/
theorem fixed_p_growth_of_inputs
    (cell_observation_moment_eq : ∀ {d : ℕ} (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m)
    (inc_induction : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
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
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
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
        C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2)) := by
  obtain ⟨C₀, hC₀, hind⟩ := inc_induction d hd cstar hcstar
  obtain ⟨hc, hc₁, hCinv, hrange⟩ := fixed_p_growth_range C₀ hC₀
  refine ⟨C₀ ^ (-(1 / 2 : ℝ)), hc, hc₁, ?_⟩
  intro lam hlam
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, hind⟩ := hind lam hlam
  refine ⟨2 * C, γ₀, by linarith, hγ₀, hγ₀max.trans hCinv, ?_⟩
  intro γ hγ hγmax p hp hpmax M hM hR n hmol e e' he he' m hm
  let v := (Book.Ch02.vecNorm e')⁻¹ • e'
  have hv : Book.Ch02.vecNorm v = 1 := growth_unit_direction_norm he'
  have hS (j : ℤ) (hj : n + 2 ≤ j) :=
    cell_moment_eq_unit_observation_of_inputs cell_observation_moment_eq M γ cstar
      hM hR n j hj e e' he he' p (by linarith)
  have hg (j : ℤ) (hj : n + 2 ≤ j) :=
    hind γ hγ hγmax p hp (hrange γ p hγ (hγmax.trans hγ₀max) hp hpmax)
      M hM hR n hmol v hv none j hj 0
  obtain ⟨hpos, hfin, herr⟩ := hg m hm
  obtain ⟨hbpos, hbfin, hberr⟩ := hg (n + 2) le_rfl
  rw [hS m hm, hS (n + 2) le_rfl]
  refine ⟨hpos, hfin, ?_⟩
  have hmr := ENNReal.toReal_pos_iff.mpr ⟨hpos, hfin⟩
  have hbr := ENNReal.toReal_pos_iff.mpr ⟨hbpos, hbfin⟩
  have hbase : |Real.log (observationMoment M n v none p (n + 2) 0).toReal| ≤
      C * p * Real.sqrt γ := by simpa using hberr
  have hmcast : 0 ≤ (m : ℝ) - (n + 2 : ℤ) := by exact_mod_cast sub_nonneg.mpr hm
  have hh : 0 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show 0 ≤ blockLength γ from Int.ceil_nonneg (by positivity))
  have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hnonneg : 0 ≤ C / blockLength γ * growthExponent d p * γ *
      (m - (n + 2) : ℝ) := by
    push_cast at hmcast
    positivity
  have hcast : (m : ℝ) - (n + 2) = m - n - 2 := by ring
  rw [hcast, Real.log_div hmr.ne' hbr.ne', sub_right_comm]
  calc
    _ ≤ |Real.log (observationMoment M n v none p m 0).toReal -
        Real.log 3 * growthExponent d p * γ * (m - n - 2)| +
        |Real.log (observationMoment M n v none p (n + 2) 0).toReal| :=
      abs_sub _ _
    _ ≤ (C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ *
        (m - n - 2)) + C * p * Real.sqrt γ := add_le_add herr hbase
    _ ≤ _ := by
      rw [← hcast]
      calc
        _ ≤ _ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2) : ℝ) :=
          le_add_of_nonneg_right hnonneg
        _ = _ := by rw [mul_div_assoc]; ring

end

end AZCondensed
