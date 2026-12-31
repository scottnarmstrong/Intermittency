module

public import AZCondensed.Slopes.SecondRemainder.Observation
public import AZCondensed.Frozen.Defs.defectObservation
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.Slopes.SecondRemainder.ReadoutMeasurable
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Slopes.SecondRemainder.Expectation
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The two conclusions of the second-remainder proposition. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Decay
open scoped ENNReal Pointwise BigOperators

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem remainder_cellIndex_self (d : ℕ) (n : ℤ) :
    cellIndex d n n = {0} := by
  have hc : (cellIndex d n n).ncard = 1 := by rw [Prelim.ncard_cellIndex le_rfl]; simp
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hc
  have h₀ : (0 : Fin d → ℤ) ∈ cellIndex d n n := by
    change ((3 : ℝ) ^ n • fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) ∈ openCubeSet (originCube d n)
    rw [mem_openCubeSet_originCube_iff]
    intro i
    simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_eq_mul, mul_zero]
    constructor <;> linarith only [zpow_pos (by norm_num : (0 : ℝ) < 3) n]
  rw [ha] at h₀
  rwa [← Set.mem_singleton_iff.1 h₀] at ha

private theorem remainder_single_cell_average (z : Vec d) (n : ℤ) (F : Vec d → ℝ) :
    latticeAverage z n n F = F z := by
  have hzero : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    funext i
    simp only [Pi.zero_apply, Int.cast_zero]
  simp only [latticeAverage, remainder_cellIndex_self, finsum_mem_singleton, hzero,
    smul_zero, add_zero, Set.ncard_singleton, Nat.cast_one, div_one]

private theorem remainder_norm_le_sum (v : Vec d) : Book.Ch02.vecNorm v ≤ ∑ j, |v j| := by
  apply (sq_le_sq₀ (Book.Ch02.vecNorm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp
  rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
  simp_rw [← pow_two]
  simpa only [sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |v i|)
      (fun _ _ ↦ abs_nonneg _)

private theorem remainder_vectorMoment_le [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n c : ℤ) (hc : n + 2 ≤ c) (z : Vec d)
    (f : Vec d → Ω → Vec d) {p : ℝ} (hp : 1 ≤ p)
    (Z : Fin d → Ω → ℝ≥0∞) (hZm : ∀ i, AEMeasurable (Z i) μ)
    (hZ : ∀ i, (fun ω ↦ ENNReal.ofReal (latticeAverage z n (c - 2)
      fun y ↦ |f y ω i| ^ p)) ≤ᵐ[μ] Z i)
    {B : ℝ≥0∞} (hB : ∀ i : Fin d, (∫⁻ ω, Z i ω ∂μ) ≤ B) :
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z n (c - 2)
      fun y ↦ Book.Ch02.vecNorm (f y ω) ^ p) ∂μ) ≤ ENNReal.ofReal ((d : ℝ) ^ p) * B := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  let S := (cellIndex d n (c - 2))
  have hs : S.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex (by omega : n ≤ c - 2)]; positivity)
  let k := (d : ℝ) ^ (p - 1)
  have hk : 0 ≤ k := Real.rpow_nonneg hd'.le _
  let Y (b : Fin d → ℤ) := z + (3 : ℝ) ^ n • fun j ↦ (b j : ℝ)
  let T (i : Fin d) (ω : Ω) := latticeAverage z n (c - 2) fun y ↦ |f y ω i| ^ p
  have hT (i : Fin d) (ω : Ω) : 0 ≤ T i ω := observation_latticeAverage_nonneg
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hA (g : Vec d → ℝ) :
      latticeAverage z n (c - 2) g = (∑ b ∈ hs.toFinset, g (Y b)) / (S.ncard : ℝ) := by
    unfold latticeAverage
    rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  have hpoint (ω : Ω) : ENNReal.ofReal
      (latticeAverage z n (c - 2) (fun y ↦ Book.Ch02.vecNorm (f y ω) ^ p)) ≤
      ENNReal.ofReal k * ∑ i, ENNReal.ofReal (T i ω) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hT i ω), ← ENNReal.ofReal_mul hk]
    apply ENNReal.ofReal_le_ofReal
    simp only [T, hA, ← Finset.sum_div, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
      (f := fun i ↦ |f (Y b) ω i|) hp (fun i _ ↦ abs_nonneg _)
    refine (Real.rpow_le_rpow (Book.Ch02.vecNorm_nonneg _) (remainder_norm_le_sum _) (by linarith)).trans ?_
    simpa only [Finset.card_univ, Fintype.card_fin, k, Finset.mul_sum] using h
  have hl : ∀ᵐ ω ∂μ, ∀ i : Fin d, ENNReal.ofReal (T i ω) ≤ Z i ω := ae_all_iff.2 hZ
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal k * ∑ i, Z i ω ∂μ := by
      exact lintegral_mono_ae (hl.mono fun ω hω ↦
        (hpoint ω).trans (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hω i) _))
    _ = ENNReal.ofReal k * ∑ i, ∫⁻ ω, Z i ω ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum' _ fun i _ ↦ hZm i]
    _ ≤ ENNReal.ofReal k * ∑ _ : Fin d, B :=
      mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hB i) _
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
      rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul hk]
      congr 2
      calc
        k * (d : ℝ) = (d : ℝ) ^ (p - 1) * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ p := by rw [← Real.rpow_add hd', sub_add_cancel]

/-- Proposition 8.1. The mean single-cell remainder is of order pγ. Under history the averaged
vector remainder has p-th moment at most (Cpγ)^p Sₚ(c). -/
theorem second_remainder_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_local_tl_equations : ∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (y z : Vec d) (j i : ℤ) (_hz : z ∈ cube y (j - 2))
      (_hgap : blockLength γ ≤ j - i) (ω : ℤ → ShellField d)
      (u : H1Function (cube y j)) (g : VectorL2 (cube y j))
      (_hu : IsDivFormWeakSolutionOn (coeffField M.nu j ω) (cube y j) u g)
      (v : H1Function (cube z i))
      (_hv : IsDivFormWeakSolutionOn (coeffField M.nu i ω) (cube z i) v 0),
      let V := cube z i
      let a := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
      let f := fun x ↦ g x + (u.toFun x - volumeAverage V u.toFun) • skewFieldDiv a x
      MemVectorL2 V (fun x ↦ g x + matVecMul (a x) (u.grad x)) ∧
      MemVectorL2 V f ∧
      ∀ φ : H10Function V,
        let L := ∫ x in V, vecDot (matVecMul (coeffField M.nu i ω x)
          (u.grad x - v.grad x)) (φ.toH1Function.grad x)
        L = -(∫ x in V, vecDot (g x + matVecMul (a x) (u.grad x))
          (φ.toH1Function.grad x)) ∧
        L = -(∫ x in V, vecDot (f x) (φ.toH1Function.grad x)))
    (l_max_recursion :
      ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
        ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
        IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
        ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        ∀ (q : ℝ), 1 ≤ q → q ≤ A * p →
        ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) →
        blockLength γ ≤ j - i →
        let W := cube y j
        let V := cube z i
        ∃ D : (ℤ → ShellField d) → ℝ,
          Measurable D ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
          (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (g : VectorL2 W),
            IsNormalizedPair M j W (coeffField M.nu j ω) u g →
            let ξ := affineSlope z i u.toFun
            let v := harmonicCubeFun M z i ω ξ
            let g' := fun x ↦ g x + (u.toFun x - volumeAverage V u.toFun) •
              skewFieldDiv (fun y ↦ coeffField M.nu j ω y - coeffField M.nu i ω y) x
            sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
              ENNReal.ofReal (Real.sqrt (q * γ) * D ω) ∧
            Book.Ch02.vecNorm ξ ≤ D ω ∧
            ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
              ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (q * γ)) * D ω))
    (e_local_drift :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L₁ c : ℤ), n + 2 ≤ c →
    ∀ (_hML : blockLength γ ≤ m - L₁) (_hLc : (J : ℤ) * blockLength γ ≤ L₁ - c),
    m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k k' : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    ∀ (_hz : z ∈ cube 0 (m - 2)), z' - z ∈ cube 0 (L₁ - 2) →
    ∀ (_hS : cube z L₁ ⊆ cube 0 m) (_hD : cube z' c ⊆ cube z L₁),
    ∀ ξ : Vec d,
    let N : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
      let u := harmonicCubeFun M 0 m ω ξ
      let w_pc := twoLevelDifference M m L₁ z ω ξ
      let g_b : Vec d → Vec d := fun x ↦
        (u x - volumeAverage (cube z L₁) u) •
          DivergenceFormProcess.Decay.skewFieldDiv
            (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L₁ ω y) x
      ENNReal.ofReal (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled
        L₁ (cube z L₁) w_pc) + sizeDelta M L₁ (cube z L₁) g_b
    AEMeasurable N M.P.toMeasure ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      (∫⁻ ω, N ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Book.Ch02.vecNorm ξ * Real.sqrt (q * γ)))
    (e_max_base_point :
      let observationAverage := fun (n : ℤ) (e' : Vec d) (obs : Observation d n)
          (p : ℝ) (y : Vec d) (j : ℤ) (u : Vec d → ℝ) (du : Vec d → Vec d) ↦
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
              ENNReal.ofReal (D ω))
    (e_max_spatial :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-(1 / 2 : ℝ)) →
      Real.sqrt (p * γ) ≤ (γ / blockLength γ) ^ (1 / 4 : ℝ) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ,
      let g := ladderScale g₀ (blockLength γ)
      let S := fun m ↦ observationMoment M n e' obs p m 0
      let R := maximalAverage M n e' obs p
      let μ := M.P.toMeasure.completion
      (∀ (m : ℤ) (y : Fin d → ℤ), n + 2 ≤ m → AEMeasurable (R m y) μ) ∧
      (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) ≤
        ENNReal.ofReal C * max 1 (⨆ a : Fin (k + 1), (S (g a)) ^ (1 / p)) ∧
      (maximalHistory S n g₀ (blockLength γ) k →
        ∀ (y : Fin d → ℤ) (X : (ℤ → ShellField d) → ℝ), AEMeasurable X μ →
          (∀ᵐ ω ∂μ, 0 ≤ X ω) →
          (∫⁻ ω, (ENNReal.ofReal (X ω) * R (g k) y ω) ^ p ∂μ) ^ (1 / p) ≤
            (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ∧
          (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal C * (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (S (g k)) ^ (1 / p)))
    (p_second_remainder_spatial_premise : ∀ {S : ℤ → ℝ≥0∞} {n g₀ h : ℤ} {J k : ℕ}
      (_hh : 1 ≤ h) (_hg₀ : n + 2 ≤ g₀) (_hg₁ : g₀ ≤ n + h + 1)
      (_hJ : 64 ≤ J) (_hk : 3 * J ≤ k)
      (_history : maximalHistory S n g₀ h (k - 1))
      {c : ℤ} (_hc : c ∈ (threeScaleLadder n g₀ h J k).drop 2),
      ∃ b₀ : ℤ, ∃ b : ℕ, n + 2 ≤ b₀ ∧ b₀ ≤ n + h + 1 ∧ c = ladderScale b₀ h b ∧
        maximalHistory S n b₀ h b) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let S := fun j ↦ observationMoment M n e' obs p j 0
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    ∀ m L c : ℤ,
    (∃ i : ℕ, scales[i]? = some m ∧ scales[i + 1]? = some L ∧ scales[i + 2]? = some c) →
    ∀ zi ∈ cellIndex d (L - 2) (m - 2), ∀ zj ∈ cellIndex d (c - 2) (L - 2),
    let z : Vec d := (3 : ℝ) ^ (L - 2) • fun i ↦ (zi i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (zj i : ℝ)
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      AEMeasurable (fun ω ↦ volumeAverageVec (cube z' (c - 2))
        (threeScaleRemainderGrad M m L c z z' ω e)) M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal |vecDot e' (volumeAverageVec (cube z' (c - 2))
          (threeScaleRemainderGrad M m L c z z' ω e))| ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * p * γ)) ∧
    (∀ yi ∈ cellIndex d n (c - 2), AEMeasurable (defectObservation M n e' obs m L c z z'
      (z' + (3 : ℝ) ^ n • fun i ↦ (yi i : ℝ))) M.P.toMeasure) ∧
    (maximalHistory S n g₀ (blockLength γ) (k - 1) →
      (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) (fun y ↦
        Book.Ch02.vecNorm (defectObservation M n e' obs m L c z z' y ω) ^ p))
        ∂M.P.toMeasure) ≤ ENNReal.ofReal ((C * p * γ) ^ p) * S c) := by
  obtain ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀', hobs⟩ :=
    secondRemainder_observation_majorants_of_inputs d cstar J hJ e_local_tl_equations
      l_max_recursion e_local_drift e_max_base_point e_max_spatial p_second_remainder_spatial_premise
  let C' := max (max (d : ℝ) 1 * C) (1 + cstar)
  have hC' : 1 ≤ C' := (le_add_of_nonneg_right hcstar.1.le).trans (le_max_right _ _)
  refine ⟨C₀, hC₀, C', γ₀, hC', hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall p hp hp₀ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk S scales m L c htriple
    a ha b hb z z'
  have : NeZero d := ⟨by omega⟩
  have hp' : 0 < p := by linarith only [hp]
  have hγ₄ : γ ≤ 1 / 4 := by
    refine hsmall.trans (hγ₀'.trans ?_)
    rw [one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 4)
      ((by norm_num : (4 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀))
  have hh : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have ⟨i, hm, hL, hthird⟩ := htriple
  have hc := (threeScaleLadder_third_mem n g₀ (blockLength γ) J k i hh hg₁ hJ hthird).1
  change (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m at hm
  change (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L at hL
  change (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c at hthird
  rw [threeScaleLadder_eq_slopeScales hh hg₀ hg₁ hJ hk] at hm hL hthird
  have hi : i + 2 < (k - 1) / J + 2 := by
    by_contra h
    simp only [List.getElem?_ofFn, dite_eq_right h, reduceCtorEq] at hthird
  have hlo : i < (k - 1) / J + 2 := by omega
  have hmid : i + 1 < (k - 1) / J + 2 := by omega
  simp only [List.getElem?_ofFn, dite_eq_left hi, dite_eq_left hlo, dite_eq_left hmid,
    Option.some.injEq] at hm hL hthird
  have hgap := slopeScale_triple_gaps hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk i hi
  dsimp only at hgap
  rw [hm, hL, hthird] at hgap
  have hJ' : (1 : ℤ) ≤ J := by omega
  have hLc : c + 1 ≤ L := by
    have := mul_le_mul_of_nonneg_right hJ' hh.le
    rw [one_mul] at this
    omega
  have hz : z ∈ cube 0 (m - 2) := Set.mem_vadd_set.2 ⟨z, ha, zero_add _⟩
  have hz' : z' - z ∈ cube 0 (L - 2) := by
    dsimp only [z']
    rw [add_sub_cancel_left, cube, zero_vadd]
    exact hb
  have hz'₀ : z' ∈ cube z (L - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
  have hW : cube z L ⊆ cube 0 m := by
    simpa only [sub_add_cancel] using observation_cube_subset (n := L - 1) (by omega) hz
  have hV : cube z' c ⊆ cube z L := by
    simpa only [sub_add_cancel] using observation_cube_subset (n := c - 1) (by omega) hz'₀
  have hS : cube z (L - 2) ⊆ cube (0 : Vec d) m := by
    refine Set.Subset.trans ?_ hW
    rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨hmeasGrad, hmeasObs⟩ := measurable_secondRemainder_readouts M m L c z z' hS hW hV
  let μ := M.P.toMeasure.completion
  have hμ : μ Set.univ = 1 := by
    change M.P.toMeasure Set.univ = 1
    exact measure_univ
  have hO := hobs γ hγ hsmall p hp hp₀ M hM hR k hk n g₀ m L c hg₀ hg₁ htriple
    a b hz hz' hW hV e' he'
  have hconst : C ≤ C' := by
    dsimp only [C']
    exact (le_mul_of_one_le_left hC.le (le_max_right _ _)).trans (le_max_left _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    refine ⟨(hmeasGrad e).aemeasurable, ?_⟩
    let F (ω : ℤ → ShellField d) := ENNReal.ofReal |vecDot e'
      (volumeAverageVec (cube z' (c - 2)) (threeScaleRemainderGrad M m L c z z' ω e))|
    obtain ⟨Z₀, hZ₀⟩ := hO.1
    obtain ⟨hZm, hF, hZmoms⟩ := hZ₀ e he
    simp only [remainder_single_cell_average, observationValue,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'.le] at hF
    have hF' : F ≤ᵐ[μ] fun ω ↦ Z₀ e ω ^ (1 / p) := by
      filter_upwards [hF] with ω hω
      have hh := ENNReal.rpow_le_rpow hω (one_div_nonneg.2 hp'.le)
      simpa only [one_div, ENNReal.rpow_rpow_inv hp'.ne', F] using hh
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent
      (by linarith only [hp] : 1 < p)) (hZm.pow_const (1 / p)) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    change (∫⁻ ω, (Z₀ e ω ^ (1 / p)) * 1 ∂μ) ≤ _ at hH
    simp only [mul_one, ENNReal.one_rpow, lintegral_const, hμ, one_div,
      ENNReal.rpow_inv_rpow hp'.ne'] at hH
    change (∫⁻ ω, F ω ∂M.P.toMeasure) ≤ _
    rw [← remainder_lintegral_completion_eq M.P.toMeasure F]
    rw [one_div] at hF' hZmoms
    refine (lintegral_mono_ae hF').trans ((hH.trans hZmoms).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst (by positivity)) hγ.le)
  · intro yi hyi
    exact (hmeasObs n hc e' he' obs _ (Set.mem_vadd_set.2 ⟨_, hyi, rfl⟩)).aemeasurable
  · intro hist
    let ρ (y : Vec d) (ω : ℤ → ShellField d) := defectObservation M n e' obs m L c z z' y ω
    obtain ⟨Z, hZ⟩ := hO.2 obs hist
    have hunit (i : Fin d) : Book.Ch02.vecNorm (Pi.single i (1 : ℝ)) = 1 := by
      apply (sq_eq_sq₀ (Book.Ch02.vecNorm_nonneg _) zero_le_one).1
      rw [Book.Ch02.vecNorm_sq_eq_vecNormSq]
      simp [vecNormSq, vecDot, Pi.single_apply]
    let Y (i : Fin d) := Z (Pi.single i 1)
    have hYm (i : Fin d) : AEMeasurable (Y i) μ := (hZ _ (hunit i)).1
    have hY (i : Fin d) : (fun ω ↦ ENNReal.ofReal (latticeAverage z' n (c - 2)
        fun y ↦ |ρ y ω i| ^ p)) ≤ᵐ[μ] Y i := (hZ _ (hunit i)).2.1
    have hB (i : Fin d) : (∫⁻ ω, Y i ω ∂μ) ≤ ENNReal.ofReal ((C * p * γ) ^ p) * S c := by
      have h := (hZ _ (hunit i)).2.2
      have h' := ENNReal.rpow_le_rpow h hp'.le
      simpa only [one_div, ENNReal.rpow_inv_rpow hp'.ne',
        ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ENNReal.ofReal_rpow_of_nonneg
          (by positivity : 0 ≤ C * p * γ) hp'.le, Y] using h'
    change (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2)
      (fun y ↦ Book.Ch02.vecNorm (ρ y ω) ^ p)) ∂M.P.toMeasure) ≤ _
    rw [← remainder_lintegral_completion_eq M.P.toMeasure
      (fun ω ↦ ENNReal.ofReal (latticeAverage z' n (c - 2) (fun y ↦ Book.Ch02.vecNorm (ρ y ω) ^ p)))]
    refine (remainder_vectorMoment_le μ n c hc z' ρ (by linarith only [hp]) Y hYm hY hB).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg d) _),
      ← Real.mul_rpow (Nat.cast_nonneg d) (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (by positivity) _ hp'.le
    have hdC : (d : ℝ) * C ≤ C' :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hC.le).trans (le_max_left _ _)
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdC hp'.le) hγ.le

end AZCondensed.Slopes
