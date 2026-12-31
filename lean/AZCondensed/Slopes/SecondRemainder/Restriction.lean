module

public import AZCondensed.Slopes.SecondRemainder.Geometry
public import AZCondensed.Slopes.SecondRemainder.RemainderPair
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Slopes.SecondRemainder.PairAlgebra
import AZCondensed.Model.Solution.SlopeLinearity

/-! The restriction estimate for the nonnormalized two-level comparison pair. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

private theorem pair_affineSlope_smul_congr {f f' : Vec d → ℝ} {z : Vec d} {c : ℤ} {t : ℝ}
    (h : f' =ᵐ[volume.restrict (cube z c)] (fun x ↦ t * f x)) :
    affineSlope z c f' = t • affineSlope z c f := by
  funext i
  have he : (∫ x in cube z c, f' x * (x i - z i)) =
      t * ∫ x in cube z c, f x * (x i - z i) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  simp only [affineSlope, volumeAverageVec, volumeAverage, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [he]
  ring

private theorem pair_twoLevelSigma_apply (M : ABKModel d) {m L c : ℤ} {z z' : Vec d}
    (hW : cube z L ⊆ cube (0 : Vec d) m) (hV : cube z' c ⊆ cube z L)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    matVecMul (twoLevelSigma M m L c z z' ω) ξ =
      affineSlope z' c (twoLevelDifference M m L z ω ξ) := by
  let W := cube z L
  let B := freshPairMatrix M 0 z m L ω
  let F := twoLevelDifference M m L z ω
  apply matVecMul_of_linear_columns (fun ξ ↦ affineSlope z' c (F ξ)) _ ξ
  apply affineSlope_linear W z' c hV F
  · intro ζ
    exact ((harmonicCubeFun_memLp M 0 m ω ζ).mono_measure (Measure.restrict_mono hW le_rfl)).sub
      (harmonicCubeFun_memLp M z L ω (matVecMul B ζ))
  · intro t ζ η
    have hu := ae_restrict_of_ae_restrict_of_subset hW (harmonicCubeFun_lin M 0 m ω t ζ η)
    have hv := harmonicCubeFun_lin M z L ω t (matVecMul B ζ) (matVecMul B η)
    filter_upwards [hu, hv] with x hx hy
    change harmonicCubeFun M 0 m ω (t • ζ + η) x -
        harmonicCubeFun M z L ω (matVecMul B (t • ζ + η)) x = _
    rw [hx, matVecMul_smul_add, hy]
    dsimp only [F, B, twoLevelDifference, Pi.sub_apply]
    ring

private theorem pair_harmonicCubeFun_smul (M : ABKModel d) (z : Vec d) (c : ℤ)
    (ω : ℤ → ShellField d) (t : ℝ) (ξ : Vec d) :
    harmonicCubeFun M z c ω (t • ξ) =ᵐ[volume.restrict (cube z c)]
      fun x ↦ t * harmonicCubeFun M z c ω ξ x := by
  have h := harmonicCubeFun_lin M z c ω t ξ 0
  rw [add_zero] at h
  have h0 := harmonicCubeFun_lin M z c ω 1 0 0
  simp only [smul_zero, add_zero, one_mul] at h0
  filter_upwards [h, h0] with x hx hx₀
  linarith only [hx, hx₀]

theorem pair_rescale_estimate {N A : ℝ≥0∞} {B : ℝ} (hB₀ : 0 ≤ B)
    (hvalid : 0 < B ∨ N ≠ ⊤)
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * N ≤ 1 →
      ENNReal.ofReal t * A ≤ ENNReal.ofReal B) :
    A ≤ ENNReal.ofReal B * N := by
  by_cases hB : 0 < B
  swap
  · have hN := hvalid.resolve_left hB
    have hB := le_antisymm (le_of_not_gt hB) hB₀
    subst B
    let t := (N.toReal + 1)⁻¹
    have hp : 0 < N.toReal + 1 := by positivity
    have ht : 0 < t := inv_pos.2 hp
    have h₁ : ENNReal.ofReal t * N ≤ 1 := by
      calc
        _ ≤ ENNReal.ofReal t * ENNReal.ofReal (N.toReal + 1) := by
          apply mul_le_mul_right
          exact (ENNReal.ofReal_toReal hN).symm.trans_le
            (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
        _ = 1 := by
          rw [← ENNReal.ofReal_mul ht.le, inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]
    have hzero := h t ht h₁
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hzero
    rw [(mul_eq_zero.1 hzero).resolve_left (ENNReal.ofReal_pos.2 ht).ne', ENNReal.ofReal_zero, zero_mul]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfinite
  have hN : N ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hB).ne'] at hfinite
    exact (lt_irrefl _ hfinite)
  let s := N.toReal + (ε : ℝ) / B
  have hε' : 0 < (ε : ℝ) := hε
  have hs : 0 < s := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (div_pos hε' hB)
  have hcancel : ENNReal.ofReal s * ENNReal.ofReal s⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one]
  have hN' : ENNReal.ofReal s⁻¹ * N ≤ 1 := by
    rw [← mul_comm, ← hcancel]
    apply mul_le_mul_left
    rw [← ENNReal.ofReal_toReal hN]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (div_nonneg hε'.le hB.le))
  calc
    A = ENNReal.ofReal s * (ENNReal.ofReal s⁻¹ * A) := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal s * ENNReal.ofReal B := mul_le_mul_right (h _ (inv_pos.2 hs) hN') _
    _ = ENNReal.ofReal B * N + ε := by
      rw [← ENNReal.ofReal_mul hs.le, show s * B = B * N.toReal + ε by
        dsimp only [s]; rw [add_mul, div_mul_cancel₀ _ hB.ne', mul_comm N.toReal B],
        ENNReal.ofReal_add (mul_nonneg hB.le ENNReal.toReal_nonneg) hε'.le,
        ENNReal.ofReal_mul hB.le, ENNReal.ofReal_toReal hN, ENNReal.ofReal_coe_nnreal]

private theorem secondRemainder_restrict_scaled (M : ABKModel d) {m L c : ℤ} {z z' : Vec d}
    (hW : cube z L ⊆ cube (0 : Vec d) m) (hV : cube z' c ⊆ cube z L)
    (ω : ℤ → ShellField d) (ξ : Vec d)
    (u : H1Function (cube z L)) (g : VectorL2 (cube z L))
    (hu : u.toFun =ᵐ[volume.restrict (cube z L)] twoLevelDifference M m L z ω ξ)
    (hg : (g : Vec d → Vec d) =ᵐ[volume.restrict (cube z L)] parentComparisonForcing M m L z ω ξ)
    (hw : IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube z L) u g)
    {B : ℝ} (hB : 0 < B)
    (hchild : ∀ (u : H1Function (cube z L)) (g : VectorL2 (cube z L)),
      IsNormalizedPair M L (cube z L) (coeffField M.nu L ω) u g →
      let V := cube z' c
      let v := harmonicCubeFun M z' c ω (affineSlope z' c u.toFun)
      let f := fun x ↦ g x + (u x - volumeAverage V u.toFun) •
        skewFieldDiv (fun y ↦ coeffField M.nu L ω y - coeffField M.nu c ω y) x
      ENNReal.ofReal (oscillationScaled c V (u.toFun - v)) + sizeDelta M c V f ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (oscillationScaled c (cube z' c) (threeScaleRemainderFun M m L c z z' ω ξ)) +
      sizeDelta M c (cube z' c) (secondRemainderForcing M m L c z z' ω ξ) ≤
      ENNReal.ofReal B * (ENNReal.ofReal (oscillationScaled L (cube z L)
        (twoLevelDifference M m L z ω ξ)) +
        sizeDelta M L (cube z L) (parentComparisonForcing M m L z ω ξ)) := by
  refine pair_rescale_estimate hB.le (Or.inl hB) fun t ht hN ↦ ?_
  have hn : IsNormalizedPair M L (cube z L) (coeffField M.nu L ω) (t • u) (t • g) := by
    refine ⟨pair_weakSolution_smul hw t, ?_⟩
    rwa [pair_normalizedSize_smul M L ht, normalizedSize,
      pair_oscillationScaled_congr L hu, pair_sizeDelta_congr M L hg]
  have h := hchild (t • u) (t • g) hn
  let V := cube z' c
  let w := twoLevelDifference M m L z ω ξ
  let S := matVecMul (twoLevelSigma M m L c z z' ω) ξ
  let r := threeScaleRemainderFun M m L c z z' ω ξ
  let g' := secondRemainderForcing M m L c z z' ω ξ
  have htU : (t • u).toFun =ᵐ[volume.restrict V] (fun x ↦ t * w x) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hV hu] with x hx
    simp only [H1Function.smul_toFun, w, hx]
  have htG : ((t • g : VectorL2 (cube z L)) : Vec d → Vec d) =ᵐ[volume.restrict V]
      t • parentComparisonForcing M m L z ω ξ := by
    refine ae_restrict_of_ae_restrict_of_subset hV ((Lp.coeFn_smul t g).trans ?_)
    exact hg.fun_comp (t • ·)
  have htS : affineSlope z' c (t • u).toFun = t • S :=
    (pair_affineSlope_smul_congr htU).trans (congrArg (t • ·) (pair_twoLevelSigma_apply M hW hV ω ξ).symm)
  have hfa : volumeAverage V (t • u).toFun = t * volumeAverage V w := by
    unfold volumeAverage
    rw [integral_congr_ae htU, integral_const_mul]
    ring
  have hr : ((t • u).toFun - harmonicCubeFun M z' c ω (affineSlope z' c (t • u).toFun))
      =ᵐ[volume.restrict V] (fun x ↦ t * r x) := by
    rw [htS]
    filter_upwards [htU, pair_harmonicCubeFun_smul M z' c ω t S] with x hu₀ hv₀
    simp only [Pi.sub_apply, hu₀, hv₀, r, threeScaleRemainderFun, S, w, mul_sub]
  have hg' : (fun x ↦ (t • g : VectorL2 (cube z L)) x +
      ((t • u).toFun x - volumeAverage V (t • u).toFun) •
        skewFieldDiv (fun y ↦ coeffField M.nu L ω y - coeffField M.nu c ω y) x)
      =ᵐ[volume.restrict V] t • g' := by
    filter_upwards [htU, htG] with x hu₀ hg₀
    rw [hu₀, hg₀, hfa, ← mul_sub, mul_smul]
    simp only [Pi.smul_apply, g', secondRemainderForcing, w, V, smul_add]
  dsimp only at h
  rw [pair_oscillationScaled_congr c hr, pair_oscillationScaled_smul c ht.le,
    pair_sizeDelta_congr M c hg', pair_sizeDelta_smul M c ht,
    ENNReal.ofReal_mul ht.le, ← mul_add] at h
  exact h

/-- Proposition 8.1 (restriction). The restriction witness at order 4p controls the second remainder
by the unnormalized budget of the parent comparison pair. -/
theorem secondRemainder_restriction_of_inputs (d : ℕ) (cstar : ℝ)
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
              ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (q * γ)) * D ω)) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (J k : ℕ), 64 ≤ J → 3 * J ≤ k →
      ∀ (n g₀ m L c : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      (∃ i : ℕ, (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m ∧
        (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L ∧
        (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c) →
      ∀ (z z' : Vec d), z ∈ cube 0 (m - 2) → z' ∈ cube z (L - 2) →
      (∃ a : Fin d → ℤ, z = (3 : ℝ) ^ (L - 2) • fun i ↦ (a i : ℝ)) →
      (∃ a : Fin d → ℤ, z' = (3 : ℝ) ^ (c - 2) • fun i ↦ (a i : ℝ)) →
      cube z L ⊆ cube (0 : Vec d) m → cube z' c ⊆ cube z L →
      let q := 4 * p
      ∃ D : (ℤ → ShellField d) → ℝ,
        Measurable D ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
        (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((L : ℝ) - c))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          ENNReal.ofReal (oscillationScaled c (cube z' c) (threeScaleRemainderFun M m L c z z' ω ξ)) +
            sizeDelta M c (cube z' c) (secondRemainderForcing M m L c z z' ω ξ) ≤
            ENNReal.ofReal ((3 : ℝ) ^ (-(J : ℝ) * (blockLength γ : ℝ) / 4) +
              2 * Real.sqrt (p * γ)) * ENNReal.ofReal (D ω) *
              (ENNReal.ofReal (oscillationScaled L (cube z L) (twoLevelDifference M m L z ω ξ)) +
                sizeDelta M L (cube z L) (parentComparisonForcing M m L z ω ξ)) := by
  obtain ⟨C, hC, hrec⟩ := l_max_recursion
  obtain ⟨γ₀, hγ₀, hrec⟩ := hrec 4 (by norm_num)
  refine ⟨C, hC, min γ₀ (1 / 4), lt_min hγ₀ (by norm_num), ?_⟩
  intro γ M hM hR hγ hsmall p hp hpmax J k hJ hk n g₀ m L c hg₀ hg₁ htriple
    z z' hz hz' _ _ hW hV q
  have hγ₄ := hsmall.trans (min_le_right _ _)
  have hh : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  obtain ⟨i, hm, hL, hc⟩ := htriple
  rw [threeScaleLadder_eq_slopeScales hh hg₀ hg₁ hJ hk] at hm hL hc
  have hi : i + 2 < (k - 1) / J + 2 := by
    by_contra h
    simp only [List.getElem?_ofFn, dite_eq_right h, reduceCtorEq] at hc
  have h1i : i + 1 < (k - 1) / J + 2 := by omega
  have h0i : i < (k - 1) / J + 2 := by omega
  simp only [List.getElem?_ofFn, dite_eq_left hi, dite_eq_left h1i, dite_eq_left h0i,
    Option.some.injEq] at hm hL hc
  have hscales := slopeScale_triple_gaps hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk i hi
  dsimp only at hscales
  rw [hm, hL, hc] at hscales
  obtain ⟨hmL, hLc, _⟩ := hscales
  have hJ' : (1 : ℤ) ≤ J := by omega
  have hgap : blockLength γ ≤ L - c :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ' hh.le :
      blockLength γ ≤ (J : ℤ) * blockLength γ).trans hLc
  obtain ⟨D, hmD, hD1, hDq, hDv⟩ := hrec γ M hM hR hγ (hsmall.trans (min_le_left _ _))
    p hp hpmax q (by dsimp only [q]; linarith only [hp]) le_rfl z z' L c hz' hgap
  refine ⟨D, hmD, hD1, hDq, ?_⟩
  filter_upwards [hD1, hDv] with ω hD₁ hD
  intro ξ _
  obtain ⟨w, g, hw, _, hgB, hwEq⟩ := exists_parentComparison_pair_of_inputs
    e_local_tl_equations M γ cstar hM hR m L hmL z hz hW ω ξ
  let W := cube z L
  let B := ((3 : ℝ) ^ (-((L : ℝ) - c) / 4) + Real.sqrt (q * γ)) * D ω
  have hB : 0 < B := mul_pos
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_nonneg _))
    (zero_lt_one.trans_le hD₁)
  have hb (u : H1Function W) (g : VectorL2 W)
      (hn : IsNormalizedPair M L W (coeffField M.nu L ω) u g) := (hD u g hn).2.2
  refine (secondRemainder_restrict_scaled M hW hV ω ξ w g hw hgB hwEq hB hb).trans ?_
  have hLc' : (J : ℝ) * (blockLength γ : ℝ) ≤ (L : ℝ) - c := by exact_mod_cast hLc
  have hpow : (3 : ℝ) ^ (-((L : ℝ) - c) / 4) ≤
      (3 : ℝ) ^ (-(J : ℝ) * (blockLength γ : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hLc'])
  have hroot : Real.sqrt (q * γ) = 2 * Real.sqrt (p * γ) := by
    rw [show q * γ = 4 * (p * γ) by dsimp only [q]; ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [show ENNReal.ofReal B = ENNReal.ofReal ((3 : ℝ) ^ (-((L : ℝ) - c) / 4) +
      Real.sqrt (q * γ)) * ENNReal.ofReal (D ω) from ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [hroot]
  exact add_le_add hpow le_rfl

end

end AZCondensed.Slopes
