module

public import SpontaneousStochasticity.Holderlocal.Prefactors
public import SpontaneousStochasticity.CoarseObservables.Multiscale
import SpontaneousStochasticity.Tiling.Ellipticity
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # The lower ellipticity index on the larger window -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization (Vec TriadicCube originCube descendantsAtScale)
open Homogenization.Book.Ch02 MeasureTheory CoarseObservables
open scoped ENNReal

private noncomputable def indexChangeConstant : ℝ := (25 * Real.exp 4) * 4

private theorem indexChangeConstant_pos : 0 < indexChangeConstant := by
  dsimp [indexChangeConstant]
  positivity

private theorem index_le_quarter_one {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) :
    (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ ≤
      indexChangeConstant * (lambdaSq Q (1 / 4) (.finite 1) a)⁻¹ := by
  have h := lambdaSqFinite_inv_le_change_exponent Q a
    (s := 1 / 4) (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 / 2 - 2 / 1 : ℝ) = -1 by norm_num] at h
  have he : Real.rpow (1 / 4) (-1) = (4 : ℝ) := by
    change (1 / 4 : ℝ) ^ (-1 : ℝ) = 4
    rw [Real.rpow_neg_one]
    norm_num
  rw [he] at h
  exact h

private theorem index_le_thirtySecond_one {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) :
    (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ ≤
      indexChangeConstant * (lambdaSq Q (1 / 32) (.finite 1) a)⁻¹ := by
  have h := lambdaSq_finite_mono Q a (t := 1 / 32) (s := 1 / 4)
    (by norm_num) (by norm_num) (q := 1) le_rfl
  have hs := (inv_le_inv₀ (lambdaSq_finite_pos Q a (by norm_num : (0 : ℝ) < 1 / 4)
    (show (1 : ℝ) ≤ 1 from le_rfl)) (lambdaSq_finite_pos Q a
      (by norm_num : (0 : ℝ) < 1 / 32) (show (1 : ℝ) ≤ 1 from le_rfl))).mpr h
  exact (index_le_quarter_one Q a).trans (mul_le_mul_of_nonneg_left hs indexChangeConstant_pos.le)

/-- The inverse lower index required in the prefactor is controlled by the
scale-`m` tile indices in the moment hypothesis. -/
theorem holderlocal_index_le_tile_max {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (a : TriadicCoeffFamily d) (s : {r : ℝ // 0 < r}),
      let Q := originCube d (m + 2)
      s.1 * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ ≤
        C * finsetSupReal (descendantsAtScale Q m)
          (fun W => relativeCoarseEllipticity W a (1 / 64) s) := by
  obtain ⟨C, hC, htile⟩ := Tiling.tiling_part_iii (s := 1 / 4) (s' := 1 / 64)
    (by norm_num) (by norm_num) (by norm_num)
  have hK := indexChangeConstant_pos
  refine ⟨indexChangeConstant * (2 * C) + 1, by positivity, ?_⟩
  intro m a s Q
  let Z := relativeCoarseEllipticity Q a (1 / 4) s
  have hle : s.1 * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ ≤ indexChangeConstant * Z := by
    refine (mul_le_mul_of_nonneg_left (index_le_quarter_one Q a) s.2.le).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ indexChangeConstant_pos.le
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr s.2.le)
      (LambdaSq_finite_nonneg Q a (by norm_num) le_rfl))
  have hz := (htile Q 2 a).2.2 s
  have hs : Q.scale - (2 : ℕ) = m := by change m + 2 - (2 : ℤ) = m; omega
  rw [hs] at hz
  have hZ (W : TriadicCube d) : 0 ≤ relativeCoarseEllipticity W a (1 / 64) s := by
    unfold relativeCoarseEllipticity
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr s.2.le)
      (LambdaSq_finite_nonneg W a (by norm_num) le_rfl))
      (mul_nonneg s.2.le (inv_nonneg.mpr (lambdaSq_finite_nonneg W a (by norm_num) le_rfl)))
  have hmax := finsetSupReal_nonneg (descendantsAtScale Q m) _ (fun W _ => hZ W)
  calc
    _ ≤ indexChangeConstant * Z := hle
    _ ≤ indexChangeConstant * (2 * C * _) := mul_le_mul_of_nonneg_left hz indexChangeConstant_pos.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hmax

variable {d : ℕ} [NeZero d]

/-- The deterministic event estimate of sections/04-fixed-cutoff.tex:682,
uniform in the viscosity and the center. -/
theorem holderlocal_prefactors_event_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hP : ShellLaw d gamma cstar P)
      (nu : {v : ℝ // 0 < v}) (C Creg : ℝ) (m : ℤ) (z : Vec d) (T : ℝ), 0 < T →
      ∀ ω : ShellSequence d,
        (effectiveDiffusivity P hP m nu : ℝ) *
          (lambdaSq (originCube d (m + 2)) (1 / 32) (.finite 1)
            (holderlocalCoeffFamily nu m z ω))⁻¹ ≤ T →
        holderTileDepthFactor hP nu Creg m z ω ≤ 2 →
        holderlocalEnergyPrefactor hP nu C Creg m z ω +
          holderlocalForcingPrefactor hP nu C Creg m z ω ≤
            ENNReal.ofReal (A * max C 0 * (1 + T)) := by
  refine ⟨4 * (1 + indexChangeConstant), by positivity [indexChangeConstant_pos], ?_⟩
  intro gamma cstar P hP nu C Creg m z T hT ω hTest hDepth
  let Q := originCube d (m + 2)
  let a := holderlocalCoeffFamily nu m z ω
  let L := holderlocalInverseEllipticity hP nu m z ω
  have hL : 0 ≤ L := (holderlocalInverseEllipticity_pos hP nu m z ω).le
  have hT' : L ≤ indexChangeConstant * T := by
    refine (mul_le_mul_of_nonneg_left (index_le_thirtySecond_one Q a)
      (effectiveDiffusivity P hP m nu).2.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hTest indexChangeConstant_pos.le
  have hS : Real.sqrt L ≤ 1 + L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hL]
    nlinarith only [sq_nonneg L, hL]
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hR : C * Real.sqrt L ≤ max C 0 * (1 + L) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hS hC)
  have hF : C * (1 + L) ≤ max C 0 * (1 + L) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  let W := ENNReal.ofReal (max C 0 * (1 + L))
  have hB : W * 2 + W * 2 = ENNReal.ofReal (4 * (max C 0 * (1 + L))) := by
    rw [← mul_add, show (2 + 2 : ℝ≥0∞) = 4 by norm_num, mul_comm, ← ENNReal.ofReal_ofNat (n := 4)]
    exact (ENNReal.ofReal_mul (by norm_num)).symm
  unfold holderlocalEnergyPrefactor holderlocalForcingPrefactor
  calc
    _ ≤ W * 2 + W * 2 := by
      exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hR) hDepth)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hF) hDepth)
    _ = _ := hB
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hi := indexChangeConstant_pos.le
      calc
        _ ≤ 4 * (max C 0 * (1 + indexChangeConstant * T)) := by gcongr
        _ ≤ _ := by
          have h : 1 + indexChangeConstant * T ≤ (1 + indexChangeConstant) * (1 + T) := by
            nlinarith only [hi, hT.le]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hC) (by norm_num)).trans_eq
            (by ring)

end SpontaneousStochasticity.Holderlocal
