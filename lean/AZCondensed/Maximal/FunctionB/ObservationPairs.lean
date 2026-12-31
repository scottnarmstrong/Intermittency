module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Maximal.FunctionB.PairDecomposition
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Prelim.Grid.Partition
import Mathlib.Tactic.Ring

/-! # Pair decomposition for normalized observations. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem one_cell_average (n : ℤ) (x : Vec d) (f : Vec d → ℝ) :
    latticeAverage x n (n + 2 - 2) f = f x := by
  rw [show n + 2 - 2 = n by omega]
  have hc : (cellIndex d n n).ncard = 1 := by
    rw [AZCondensed.Prelim.ncard_cellIndex le_rfl]
    simp
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hc
  have hzero : (0 : Fin d → ℤ) ∈ cellIndex d n n := by
    change (3 : ℝ) ^ n • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) ∈
      openCubeSet (originCube d n)
    rw [show (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 by
      ext i
      simp, smul_zero, mem_openCubeSet_originCube_iff]
    intro i
    simp only [Pi.zero_apply]
    have hp : (0 : ℝ) < 3 ^ n := by positivity
    constructor <;> linarith only [hp]
  rw [hz, Set.mem_singleton_iff] at hzero
  rw [latticeAverage, hc, hz, ← hzero, finsum_mem_singleton, Nat.cast_one, div_one]
  rw [show (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) from
    funext fun _ ↦ Int.cast_zero, smul_zero, add_zero]

private theorem nearby_error_le {C C₁ p r s D : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁)
    (hCs : 2 * C₁ ≤ C) (hp : 2 ≤ p) (hr : 0 ≤ r) (hD : 0 ≤ D)
    {K : ℝ} (hKC : max 1 K * C₁ ^ 2 ≤ C) :
    K * (3 : ℝ) ^ s * ((C₁ * (3 : ℝ) ^ (C₁ * r) * D) ^ p) ^ 2 ≤
      C ^ p * (3 : ℝ) ^ (s + C * p * r) * D ^ (2 * p) := by
  have hp0 : 0 ≤ p := by linarith
  have hbase : K ≤ max 1 K ^ p := (le_max_right _ _).trans
    (by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (le_max_left (1 : ℝ) K) (show 1 ≤ p by linarith)))
  have hcoef : K * C₁ ^ (2 * p) ≤ C ^ p := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul hC₁.le, Real.rpow_natCast]
    calc
      _ ≤ max 1 K ^ p * (C₁ ^ 2) ^ p := mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = (max 1 K * C₁ ^ 2) ^ p := (Real.mul_rpow (by positivity) (sq_nonneg _)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hKC hp0
  have hex : s + C₁ * r * (2 * p) ≤ s + C * p * r := by
    nlinarith only [mul_le_mul_of_nonneg_right hCs (mul_nonneg hp0 hr)]
  have heq : ((C₁ * (3 : ℝ) ^ (C₁ * r) * D) ^ p) ^ 2 =
      C₁ ^ (2 * p) * (3 : ℝ) ^ (C₁ * r * (2 * p)) * D ^ (2 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show p * ((2 : ℕ) : ℝ) = 2 * p by push_cast; ring]
    rw [Real.mul_rpow (by positivity) hD, Real.mul_rpow hC₁.le (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [heq]
  calc
    _ = (K * C₁ ^ (2 * p)) * (3 : ℝ) ^ (s + C₁ * r * (2 * p)) *
        D ^ (2 * p) := by rw [Real.rpow_add (by norm_num)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex)
        (by positivity) (by positivity)) (by positivity)

/-- Proposition 6.3 (pair decomposition). For a normalized solution pair, the squared observation
average is bounded by the sum of separated child products and the contribution from nearby fine
cells. -/
theorem observation_average_sq_le_pair_sum_of_inputs (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_max_base_point :
      let observationAverage (n : ℤ) (e' : Vec d) (obs : Observation d n)
          (p : ℝ) (y : Vec d) (j : ℤ) (u : Vec d → ℝ) (du : Vec d → Vec d) : ℝ :=
        latticeAverage y n (j - 2) (fun x ↦ |observationValue n e' obs x u du| ^ p)
      ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (j : ℤ) (a : Fin d → ℤ),
        let z : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (a l : ℝ)
        let W := cube z j
        ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
          Measurable D ∧
          (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ))
            ∂M.P.toMeasure.completion) ≤ 2 ∧
          ∀ᵐ ω ∂M.P.toMeasure.completion,
            1 ≤ D ω ∧
            ∀ (n : ℤ), n + 2 ≤ j →
            ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
            ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
            let B := ⨆ (u : H1Function W) (g : VectorL2 W)
                (_ : IsNormalizedPair M j W (coeffField M.nu j ω) u g),
                ⨆ x : {x // x ∈ cellIndex d n (j - 2)},
                  (ENNReal.ofReal (observationAverage n e' obs p
                    (z + (3 : ℝ) ^ n • fun l ↦ (x.1 l : ℝ)) (n + 2)
                    (shrinkingAverageLimit u) u.grad)) ^ (1 / p)
            maximalAverage M n e' obs p j a ω ≤ B ∧
              B ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - n))) *
                ENNReal.ofReal (D ω)) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ b : ℕ,
      let g := ladderScale g₀ (blockLength γ)
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
        Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion,
          1 ≤ D ω ∧
          ∀ (u : H1Function (cube (0 : Vec d) (g b))) (G : VectorL2 (cube (0 : Vec d) (g b))),
          IsNormalizedPair M (g b) (cube (0 : Vec d) (g b)) (coeffField M.nu (g b) ω) u G →
          let f : Vec d → ℝ := fun x ↦ |observationValue n e' obs x (shrinkingAverageLimit u) u.grad| ^ p
          latticeAverage 0 n (g b - 2) f ^ 2 ≤
            (∑ a ∈ Finset.range b, (3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a)) *
              ∑ᶠ q ∈ {q : (Fin d → ℤ) × (Fin d → ℤ) |
                q.1 ∈ cellIndex d (g a - 2) (g b - 2) ∧
                q.2 ∈ cellIndex d (g a - 2) (g b - 2) ∧
                (1 + Real.sqrt d) * (3 : ℝ) ^ g a ≤
                  ‖triadicLatticePoint (g a - 2) q.1 - triadicLatticePoint (g a - 2) q.2‖ ∧
                ‖triadicLatticePoint (g a - 2) q.1 - triadicLatticePoint (g a - 2) q.2‖ ≤
                  (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1)},
                latticeAverage (triadicLatticePoint (g a - 2) q.1) n (g a - 2) f *
                  latticeAverage (triadicLatticePoint (g a - 2) q.2) n (g a - 2) f) +
            C ^ p * (3 : ℝ) ^ (-(d : ℝ) * b * blockLength γ +
              C * p * Real.sqrt γ * ((g b : ℝ) - n)) * D ω ^ (2 * p) := by
  obtain ⟨K, hK, hpair⟩ := latticeAverage_sq_le_separated_sum d
  dsimp only at e_max_base_point
  obtain ⟨C₁, γ₀, hC₁, hγ₀, hγ₄, hbase⟩ := e_max_base_point
  let C := (max 1 K) * (1 + C₁) ^ 2
  have hC : 1 ≤ C :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (one_le_pow₀ (by linarith : 1 ≤ 1 + C₁))
  have hKC : max 1 K * C₁ ^ 2 ≤ C :=
    mul_le_mul_of_nonneg_left (by nlinarith) (zero_le_one.trans (le_max_left _ _))
  have hCs : 2 * C₁ ≤ C := by
    exact (by nlinarith : 2 * C₁ ≤ (1 + C₁) ^ 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
  refine ⟨C, γ₀, hC, hγ₀, hγ₄, ?_⟩
  intro γ hγ hsmall M hM hR n p hp hpr e' he' obs g₀ hg₀ hg₁ b g
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hg : n + 2 ≤ g b := hg₀.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hh))
  have hn : (n : ℝ) ≤ g b := by exact_mod_cast (show n ≤ g b by omega)
  have hγ₁ : γ < 1 := lt_of_le_of_lt (hsmall.trans hγ₄) (by norm_num)
  have hz : (3 : ℝ) ^ (g b - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    rw [show (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) from
      funext fun _ ↦ Int.cast_zero, smul_zero]
  obtain ⟨D, hD, hDm, hDa⟩ := hbase γ hγ hsmall M hM hR (g b) 0
  rw [hz] at hDa
  have hC' : C₁ ≤ C := by nlinarith only [hCs, hC₁]
  refine ⟨D, hD, ?_, ?_⟩
  · refine (lintegral_mono_ae ?_).trans hDm
    filter_upwards [hDa] with ω hω
    apply ENNReal.rpow_le_rpow_of_exponent_le
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hω.1)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _))
  · filter_upwards [hDa] with ω hω
    refine ⟨hω.1, ?_⟩
    intro u G hNorm f
    let V := C₁ * (3 : ℝ) ^ (C₁ * Real.sqrt γ * ((g b : ℝ) - n)) * D ω
    have hD₀ : 0 ≤ D ω := zero_le_one.trans hω.1
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have hp₀ : 0 < p := by linarith
    have hcell (j : Fin d → ℤ) (hj : j ∈ cellIndex d n (g b - 2)) :
        f (triadicLatticePoint n j) ≤ V ^ p := by
      have h := (hω.2 n hg p hp hpr e' he' obs).2
      rw [← ENNReal.ofReal_mul (by positivity)] at h
      have hroot :
          (ENNReal.ofReal (latticeAverage (triadicLatticePoint n j) n (n + 2 - 2) f)) ^
            (1 / p) ≤ ENNReal.ofReal V := by
        refine le_trans ?_ h
        refine le_iSup_of_le u (le_iSup_of_le G (le_iSup_of_le hNorm
          (le_iSup_of_le (⟨j, hj⟩ : {j // j ∈ cellIndex d n (g b - 2)}) ?_)))
        rw [zero_add]
        exact le_rfl
      have hraise := ENNReal.rpow_le_rpow hroot hp₀.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hV hp₀.le, one_cell_average] at hraise
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hraise
    refine (hpair γ hγ hγ₁ n g₀ hg₀ hg₁ b f (V ^ p) (by positivity)
      (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hcell).trans (add_le_add_right ?_ _)
    rw [← Real.rpow_intCast]
    push_cast
    dsimp only [V]
    rw [mul_assoc C₁ (Real.sqrt γ) ((g b : ℝ) - n), mul_assoc (C * p) (Real.sqrt γ) ((g b : ℝ) - n)]
    exact nearby_error_le hC hC₁ hCs hp
      (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hn)) hD₀ hKC

end AZCondensed.Maximal
