module

public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Slopes.Matrix.Power
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Bounds by the trace of the cell observation matrix. We use its literal
entrywise average, so that no second observation-matrix definition is needed. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

private theorem norm_powerRankOne_le_rpow {p : ℝ} (hp : 2 ≤ p) (v : Vec d) :
    ‖powerRankOne p v‖ ≤ vecNorm v ^ p := by
  have hF : matrixFrobeniusNormSq (Matrix.vecMulVec v v) = (vecNorm v ^ 2) ^ 2 := by
    rw [vecNorm_sq_eq_vecNormSq]
    unfold matrixFrobeniusNormSq vecNormSq vecDot
    simp only [Matrix.vecMulVec_apply, mul_pow, ← pow_two]
    rw [pow_two, Finset.sum_mul]
    congr 1
    ext i
    rw [Finset.mul_sum]
  have hnorm : ‖Matrix.vecMulVec v v‖ ≤ vecNorm v ^ 2 := by
    rw [← matrixOperatorNorm_eq_l2_opNorm]
    refine (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans_eq ?_
    rw [matrixFrobeniusNorm, hF, Real.sqrt_sq (sq_nonneg _)]
  rw [powerRankOne, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _)]
  calc
    _ ≤ vecNorm v ^ (p - 2) * vecNorm v ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (vecNorm_nonneg _) _)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (vecNorm_nonneg _) (by linarith)
        (by norm_num)]
      norm_num

private theorem trace_powerRankOne_eq_rpow {p : ℝ} (hp : 2 ≤ p) (v : Vec d) :
    Matrix.trace (powerRankOne p v) = vecNorm v ^ p := by
  rw [powerRankOne, Matrix.trace_smul, Matrix.trace_vecMulVec]
  change vecNorm v ^ (p - 2) * vecNormSq v = _
  rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast,
    ← Real.rpow_add_of_nonneg (vecNorm_nonneg _) (by linarith) (by norm_num)]
  norm_num

/-- The operator norm of the averaged power matrices is bounded by their trace. -/
theorem band_lattice_matrix_norm_trace {n m : ℤ} (hnm : n ≤ m)
    (z : Vec d) {p : ℝ} (hp : 2 ≤ p) (v : Vec d → Vec d) :
    let H : Mat d := fun i j ↦ latticeAverage z n m (fun y ↦ powerRankOne p (v y) i j)
    let T := latticeAverage z n m (fun y ↦ vecNorm (v y) ^ p)
    ‖H‖ ≤ Matrix.trace H ∧ Matrix.trace H = T := by
  classical
  intro H T
  have hcard := AZCondensed.Prelim.ncard_cellIndex (d := d) hnm
  have hfinite : (cellIndex d n m).Finite := Set.finite_of_ncard_pos (by rw [hcard]; positivity)
  let : Fintype (cellIndex d n m) := hfinite.fintype
  let f (k : cellIndex d n m) := v (z + (3 : ℝ) ^ n • fun i ↦ (k.val i : ℝ))
  let a : ℝ := ((cellIndex d n m).ncard : ℝ)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hH : H = a • ∑ k : cellIndex d n m, powerRankOne p (f k) := by
    ext i j
    simp only [H, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, a, f, div_eq_inv_mul]
  have hT : T = a * ∑ k : cellIndex d n m, vecNorm (f k) ^ p := by
    simp only [T, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      a, f, div_eq_inv_mul]
  have htrace : Matrix.trace H = T := by
    rw [hH, hT, Matrix.trace_smul, Matrix.trace_sum]
    simp only [smul_eq_mul, trace_powerRankOne_eq_rpow hp]
  refine ⟨?_, htrace⟩
  rw [htrace, hH, hT, norm_smul, Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_powerRankOne_le_rpow hp (f k))) ha

section

variable
    (e_obs_moment : ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
    (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n)
    (z : Fin d → ℤ),
    observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      observationMoment M n e' none p m z = structureFunction M n e e' p m))

include e_obs_moment

/-- Equation (8.44). The centered observation matrix is dominated by its trace plus the observation
moment, equivalently by the tilted weight. This applies at every scale in the history. -/
theorem cell_matrix_fluctuation_weight_of_inputs
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n g₀ : ℤ) (hg₀ : n + 2 ≤ g₀) (p : ℝ) (hp : 2 ≤ p)
    (hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n)
    (k b : ℕ) (hb : b ≤ k)
    (hist : maximalHistory (fun m ↦ observationMoment M n e' obs p m 0) n g₀ (blockLength γ) k)
    (z : Fin d → ℤ) :
    let m := ladderScale g₀ (blockLength γ) b
    let x : Vec d := (3 : ℝ) ^ (m - 2) • fun i ↦ (z i : ℝ)
    let H (ω : ℤ → ShellField d) : Mat d := fun i j ↦
      latticeAverage x n (m - 2) (fun y ↦ powerRankOne p (observationVector M n e' obs x m y ω) i j)
    let S := (observationMoment M n e' obs p m 0).toReal
    ∀ ω, ‖H ω - ∫ ω', H ω' ∂M.P.toMeasure‖ ≤ Matrix.trace (H ω) + S ∧
      Matrix.trace (H ω) + S = (1 + observationTilt M n e' obs p x m ω) * S := by
  intro m x H S
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hm : n + 2 ≤ m := by
    dsimp [m, ladderScale]
    linarith [mul_nonneg (show (0 : ℤ) ≤ b by positivity) hh]
  let T (ω : ℤ → ShellField d) :=
    latticeAverage x n (m - 2) (fun y ↦ vecNorm (observationVector M n e' obs x m y ω) ^ p)
  have hT (ω) : ‖H ω‖ ≤ Matrix.trace (H ω) ∧ Matrix.trace (H ω) = T ω :=
    band_lattice_matrix_norm_trace (by omega : n ≤ m - 2) x hp (fun y ↦ observationVector M n e' obs x m y ω)
  have hobs := (e_obs_moment d γ cstar M hM hR n m hm p hp hp' e' he' obs z).1
  have hSfinite : observationMoment M n e' obs p m 0 ≠ ⊤ := by
    have hh := (hist.2 b b le_rfl hb).2
    change 2 * observationMoment M n e' obs p m 0 < ⊤ at hh
    intro he
    rw [he] at hh
    simp at hh
  have hSnonzero : observationMoment M n e' obs p m 0 ≠ 0 := by
    have hh := hist.1.trans ((le_max_left _ _).trans (hist.2 b b le_rfl hb).1)
    change 1 / 2 ≤ 2 * observationMoment M n e' obs p m 0 at hh
    intro he
    rw [he] at hh
    norm_num at hh
  have hSpos : 0 < S := ENNReal.toReal_pos hSnonzero hSfinite
  have hmean : ‖∫ ω, H ω ∂M.P.toMeasure‖ ≤ S := by
    refine (norm_integral_le_lintegral_norm H).trans ?_
    apply ENNReal.toReal_mono hSfinite
    rw [← hobs]
    change (∫⁻ ω, ENNReal.ofReal ‖H ω‖ ∂M.P.toMeasure) ≤
      ∫⁻ ω, ENNReal.ofReal (T ω) ∂M.P.toMeasure
    exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ((hT ω).1.trans_eq (hT ω).2)
  intro ω
  refine ⟨(norm_sub_le _ _).trans (add_le_add (hT ω).1 hmean), ?_⟩
  rw [(hT ω).2]
  change T ω + S = (1 + T ω / S) * S
  field_simp
  ring

/-- Proposition 8.4 (fluctuation trivial). The nonnegative integral of the centered matrix norm is
bounded by twice the observation moment, at any scale in the history. -/
theorem cell_matrix_fluctuation_trivial_of_inputs
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n g₀ : ℤ) (hg₀ : n + 2 ≤ g₀) (p : ℝ) (hp : 2 ≤ p)
    (hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n)
    (k b : ℕ) (hb : b ≤ k)
    (hist : maximalHistory (fun m ↦ observationMoment M n e' obs p m 0) n g₀ (blockLength γ) k)
    (z : Fin d → ℤ) :
    let m := ladderScale g₀ (blockLength γ) b
    let x : Vec d := (3 : ℝ) ^ (m - 2) • fun i ↦ (z i : ℝ)
    let H (ω : ℤ → ShellField d) : Mat d := fun i j ↦
      latticeAverage x n (m - 2) (fun y ↦ powerRankOne p (observationVector M n e' obs x m y ω) i j)
    ∫⁻ ω, ENNReal.ofReal ‖H ω - ∫ ω', H ω' ∂M.P.toMeasure‖ ∂M.P.toMeasure ≤
      2 * observationMoment M n e' obs p m 0 := by
  intro m x H
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hm : n + 2 ≤ m := by
    dsimp [m, ladderScale]
    linarith [mul_nonneg (show (0 : ℤ) ≤ b by positivity) hh]
  let T (ω : ℤ → ShellField d) :=
    latticeAverage x n (m - 2) (fun y ↦ vecNorm (observationVector M n e' obs x m y ω) ^ p)
  let S := observationMoment M n e' obs p m 0
  have hT (ω) : ‖H ω‖ ≤ Matrix.trace (H ω) ∧ Matrix.trace (H ω) = T ω :=
    band_lattice_matrix_norm_trace (by omega : n ≤ m - 2) x hp (fun y ↦ observationVector M n e' obs x m y ω)
  have hS : S ≠ ⊤ := by
    have hh := (hist.2 b b le_rfl hb).2
    change 2 * S < ⊤ at hh
    intro he
    rw [he] at hh
    simp at hh
  have hobs := (e_obs_moment d γ cstar M hM hR n m hm p hp hp' e' he' obs z).1
  have hpoint := cell_matrix_fluctuation_weight_of_inputs e_obs_moment M γ cstar hM hR n g₀ hg₀
    p hp hp' e' he' obs k b hb hist z
  change _ ≤ 2 * S
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (S.toReal) + ENNReal.ofReal (T ω) ∂M.P.toMeasure := by
      apply lintegral_mono
      intro ω
      have hw : ‖H ω - ∫ ω', H ω' ∂M.P.toMeasure‖ ≤ T ω + S.toReal := by
        have hω : ‖H ω - ∫ ω', H ω' ∂M.P.toMeasure‖ ≤ Matrix.trace (H ω) + S.toReal :=
          (hpoint ω).1
        rw [(hT ω).2] at hω
        exact hω
      have hnonneg : 0 ≤ T ω := (norm_nonneg _).trans ((hT ω).1.trans_eq (hT ω).2)
      change ENNReal.ofReal ‖H ω - ∫ ω', H ω' ∂M.P.toMeasure‖ ≤
        ENNReal.ofReal S.toReal + ENNReal.ofReal (T ω)
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hnonneg, add_comm]
      exact ENNReal.ofReal_le_ofReal hw
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        ENNReal.ofReal_toReal hS]
      change S + observationMoment M n e' obs p m z = _
      rw [hobs, two_mul]

/-- Equation (8.43). The small fluctuation estimate and the trace bound give the minimum of the two
controls on the fine observation matrix. -/
theorem cell_matrix_fluctuation_of_inputs (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (fluctuation_combine :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
        ∀ k : ℕ, 3 * J ≤ k →
        let h := blockLength γ
        let S := fun j ↦ observationMoment M n e' obs p j 0
        maximalHistory S n g₀ h (k - 1) →
        let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
        ∀ z : Fin d → ℤ,
        let x : Vec d := (3 : ℝ) ^ (L' - 2) • fun i ↦ (z i : ℝ)
        let H (ω : ℤ → ShellField d) : Mat d := fun i j ↦
          latticeAverage x n (L' - 2) (fun y ↦
            powerRankOne p (observationVector M n e' obs x L' y ω) i j)
        (∫⁻ ω, ENNReal.ofReal ‖H ω - ∫ ω', H ω' ∂M.P.toMeasure‖ ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C * p ^ (5 / 2 : ℝ) * (h : ℝ) * Real.sqrt γ) * S L') :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
      ∀ z : Fin d → ℤ,
      let x : Vec d := (3 : ℝ) ^ (L' - 2) • fun i ↦ (z i : ℝ)
      let H (ω : ℤ → ShellField d) : Mat d := fun i j ↦
        latticeAverage x n (L' - 2) (fun y ↦
          powerRankOne p (observationVector M n e' obs x L' y ω) i j)
      (∫⁻ ω, ENNReal.ofReal ‖H ω - ∫ ω', H ω' ∂M.P.toMeasure‖ ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * min 1 (p ^ (5 / 2 : ℝ) * (h : ℝ) * Real.sqrt γ)) * S L' := by
  obtain ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', hsmall⟩ := fluctuation_combine
  refine ⟨C₀, max C 2, γ₀, hC₀, hC.trans_le (le_max_left _ _), hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist L' z x H
  have hC₀1 : 1 < C₀ := (by norm_num : (1 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀)
  have hγ1 : γ < 1 := (hγmax.trans hγ₀').trans_lt (inv_lt_one_of_one_lt₀ hC₀1)
  have hh : 0 < (h : ℝ) := Int.cast_pos.2
    (Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ1).ne)))
  have ht := mul_pos hγ hh
  have hp' : p ≤ (γ * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 ht)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt ht.le, ← mul_assoc, one_pow]
    exact hrange.trans (inv_le_one_of_one_le₀ hC₀1.le)
  let b := k - 1 - J
  have hb : (b : ℤ) = (k : ℤ) - 1 - (J : ℤ) := by
    dsimp only [b]
    rw [Nat.cast_sub (by omega : J ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hL : ladderScale g₀ h b = L' := by
    dsimp only [ladderScale, L']
    rw [hb]
    ring
  have htriv := cell_matrix_fluctuation_trivial_of_inputs e_obs_moment M γ cstar hM hR
    n g₀ hg₀ p hp hp' e' he' obs (k - 1) b (Nat.sub_le ..) hist z
  dsimp only at htriv
  change _ ≤ 2 * (S (ladderScale g₀ h b)) at htriv
  simp only [← hL, S, H, x] at ⊢
  let X := p ^ (5 / 2 : ℝ) * (h : ℝ) * Real.sqrt γ
  change _ ≤ ENNReal.ofReal (max C 2 * min 1 X) * S (ladderScale g₀ h b)
  rcases le_total 1 X with hX | hX
  · rw [min_eq_left hX, mul_one]
    have htwo : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (max C 2) := by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (le_max_right C (2 : ℝ))
    exact htriv.trans (mul_le_mul' htwo le_rfl)
  · rw [min_eq_right hX, hL]
    have hs := hsmall γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist z
    refine hs.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    calc
      _ = C * X := by dsimp only [X, h]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end

end

end AZCondensed.Slopes
