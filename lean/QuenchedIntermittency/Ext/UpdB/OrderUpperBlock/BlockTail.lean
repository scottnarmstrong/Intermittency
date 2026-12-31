module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import QuenchedIntermittency.Ext.UpdB.OrderResponse.Main
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockMeasurable
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ResponseGradient
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ResponseTail
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.StationaryDifference
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.Defs.Sigma

/-! # The block quantities are sub-Gaussian of size `√γ`

Step 5f(b) of Section 11 (`sections/12-order.tex:233`): the `ψ₂` norms of `|ΔT_j| + Eᵃ_j + τ_j`
and of `m_j` are at most `C(d, c_*) √γ`, for `γ ≤ γ₀(L)`. The constant does not depend on `L`,
since the contributions of the shells of a block decay geometrically away from its two ends.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- `σ̄_r⁻¹ ∑_k 3^{γk} b_k ≤ C √γ ∑_k b_k` over shells of the block with the cutoff `r`. -/
theorem exists_sigmaBar_inv_mul_sum_le (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (l : ℤ) (I : Finset ℤ) (b : ℤ → ℝ),
      I ⊆ Finset.Ioc (l - (L + 4)) l → (∀ k ∈ I, 0 ≤ b k) →
      (sigmaBar M (l - (L + 4)) : ℝ)⁻¹ * ∑ k ∈ I, (3 : ℝ) ^ (γ * (k : ℝ)) * b k ≤
        K * √γ * ∑ k ∈ I, b k := by
  obtain ⟨_, γ₁, -, hγ₁, h⟩ := Root.sigmaBar_root_bounds d hc
  refine ⟨6 * (√cstar)⁻¹, by positivity, fun L ↦ ⟨min γ₁ (1 / (L + 4)), by positivity,
    fun M γ hM hγ l I b hI hb ↦ ?_⟩⟩
  obtain ⟨rfl, hcs, -⟩ := hM
  have hpos := M.shellPrefix.gamma_pos
  let r : ℤ := l - (L + 4)
  have hσ : (sigmaBar M r : ℝ)⁻¹ * (3 : ℝ) ^ (M.gamma * (r : ℝ)) ≤ 2 * (√cstar)⁻¹ * √M.gamma :=
    (h M hcs (hγ.trans (min_le_left _ _)) r r le_rfl).1
  have hσ₀ : (0 : ℝ) < (sigmaBar M r : ℝ)⁻¹ := inv_pos.2 (Annealed.sigmaBar M r).2
  have hL : M.gamma * (L + 4) ≤ 1 := by
    have h4 : (0 : ℝ) < L + 4 := by positivity
    exact (le_div_iff₀ h4).1 (hγ.trans (min_le_right _ _))
  have hk (k : ℤ) (hk : k ∈ I) :
      (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ 3 * 3 ^ (M.gamma * (r : ℝ)) := by
    have hkl : (k : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Ioc.1 (hI hk)).2
    have hr : (r : ℝ) = l - (L + 4) := by simp [r]
    have e : (3 : ℝ) * 3 ^ (M.gamma * (r : ℝ)) = 3 ^ (1 + M.gamma * (r : ℝ)) := by
      rw [Real.rpow_add three_pos, Real.rpow_one]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [hr]
    linarith only [hL, mul_le_mul_of_nonneg_left hkl hpos.le]
  have hs : ∑ k ∈ I, (3 : ℝ) ^ (M.gamma * (k : ℝ)) * b k ≤
      3 * 3 ^ (M.gamma * (r : ℝ)) * ∑ k ∈ I, b k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk' ↦ mul_le_mul_of_nonneg_right (hk k hk') (hb k hk')
  have hB := Finset.sum_nonneg hb
  calc _ ≤ (sigmaBar M r : ℝ)⁻¹ * (3 * 3 ^ (M.gamma * (r : ℝ)) * ∑ k ∈ I, b k) :=
        mul_le_mul_of_nonneg_left hs hσ₀.le
    _ = (sigmaBar M r : ℝ)⁻¹ * 3 ^ (M.gamma * (r : ℝ)) * (3 * ∑ k ∈ I, b k) := by ring
    _ ≤ 2 * (√cstar)⁻¹ * √M.gamma * (3 * ∑ k ∈ I, b k) :=
        mul_le_mul_of_nonneg_right hσ (by positivity)
    _ = _ := by ring

private theorem sum_two_thirds_le (I : Finset ℤ) (f : ℤ → ℕ) (hf : Set.InjOn f I) :
    ∑ k ∈ I, (2 / 3 : ℝ) ^ f k ≤ 3 := by
  rw [← Finset.sum_image (f := fun n ↦ (2 / 3 : ℝ) ^ n) hf]
  refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
    fun _ _ ↦ by positivity).trans_eq ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem three_zpow_sub (k l : ℤ) (h : k ≤ l) :
    (3 : ℝ) ^ (k - l) = (1 / 3) ^ (l - k).toNat := by
  rw [one_div, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, neg_sub]

private theorem sum_ends_le (r l : ℤ) (I : Finset ℤ) (hI : I ⊆ Finset.Ioc r l) :
    ∑ k ∈ I, (√((3 : ℝ) ^ (r - k)) + 3 ^ (k - l)) ≤ 6 := by
  have hmem (k : ℤ) (hk : k ∈ I) := Finset.mem_Ioc.1 (hI hk)
  have h₁ : ∑ k ∈ I, √((3 : ℝ) ^ (r - k)) ≤ 3 := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_two_thirds_le I (fun k ↦ (k - r).toNat) ?_)
    · rw [three_zpow_sub r k (hmem k hk).1.le]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    · intro a ha b hb hab
      have := hmem a ha
      have := hmem b hb
      dsimp only at hab
      omega
  have h₂ : ∑ k ∈ I, (3 : ℝ) ^ (k - l) ≤ 3 := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_two_thirds_le I (fun k ↦ (l - k).toNat) ?_)
    · rw [three_zpow_sub k l (hmem k hk).2]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    · intro a ha b hb hab
      have := hmem a ha
      have := hmem b hb
      dsimp only at hab
      omega
  rw [Finset.sum_add_distrib]
  linarith only [h₁, h₂]

private theorem sum_top_le (r l : ℤ) :
    ∑ k ∈ Finset.Ioc r l, (1 + √((l : ℝ) - k)) * (3 : ℝ) ^ (k - l) ≤ 3 := by
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
    (sum_two_thirds_le (Finset.Ioc r l) (fun k ↦ (l - k).toNat) ?_)
  · have hkl := (Finset.mem_Ioc.1 hk).2
    rw [three_zpow_sub k l hkl]
    let n := (l - k).toNat
    have hn : (l : ℝ) - k = n := by
      have : l - k = n := (Int.toNat_of_nonneg (by omega)).symm
      exact_mod_cast this
    have h₁ : √(n : ℝ) ≤ n := by
      refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg n, ?_⟩
      exact_mod_cast Nat.le_self_pow two_ne_zero n
    have h₂ : 1 + (n : ℝ) ≤ 2 ^ n := by
      have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) n
      norm_num at this
      linarith only [this]
    rw [hn]
    refine (mul_le_mul_of_nonneg_right (((add_le_add_iff_left 1).2 h₁).trans h₂)
      (by positivity)).trans_eq ?_
    have e : (2 : ℝ) ^ n * (1 / 3) ^ n = (2 / 3) ^ n := by
      rw [← mul_pow]
      norm_num
    exact e
  · intro a ha b hb hab
    have := Finset.mem_Ioc.1 ha
    have := Finset.mem_Ioc.1 hb
    dsimp only at hab
    omega

private theorem norm_smul_sum_sub_le {σ : ℝ} (hσ : 0 < σ) (I : Finset ℤ) (A B : ℤ → Mat d) :
    matrixOperatorNorm (σ⁻¹ • ∑ k ∈ I, A k - σ⁻¹ • ∑ k ∈ I, B k) ≤
      σ⁻¹ * ∑ k ∈ I, matrixOperatorNorm (A k - B k) := by
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  simp only [matrixOperatorNorm, map_smul, map_sum, norm_smul]
  rw [Real.norm_of_nonneg (inv_pos.2 hσ).le]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.2 hσ).le

/-- The gradient of the active response minus `T_j`, at the points of the inner cube. -/
theorem exists_active_gradient_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (x : Vec d) (l : ℤ), ∀ y ∈ cube x (l - (L + 5)),
      psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
        ((sigmaBar M (l - (L + 4)) : ℝ)⁻¹ • ∑ k ∈ Finset.Ioc (l - (L + 4)) (l - (L + 4) + (L : ℤ)),
          oneShellMatrix (cube_isDomain x l) (ω k) y - activeMatrix M L x l ω)) M.P.toMeasure ≤
        ENNReal.ofReal (C * √γ) := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_oneShell_sub_stationary_le d hd
  obtain ⟨K, hK, hs⟩ := exists_sigmaBar_inv_mul_sum_le d hc
  refine ⟨C * (K * 6), by positivity, fun L ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hs⟩ := hs L
  refine ⟨γ₀, hγ₀, fun M γ hM hγ x l y hy ↦ ?_⟩
  let r : ℤ := l - (L + 4)
  let I := Finset.Ioc r (r + (L : ℤ))
  have hI : I ⊆ Finset.Ioc r l := Finset.Ioc_subset_Ioc_right (by dsimp only [r]; omega)
  have hσ : (0 : ℝ) < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hyr : y ∈ cube x (r - 1) := by
    rwa [show r - 1 = l - (L + 5) by dsimp only [r]; ring]
  have hyW : y ∈ cube x l := compare_cube_mono x (by omega) hy
  let b (k : ℤ) := √((3 : ℝ) ^ (r - k)) + 3 ^ (k - l)
  let X (k : ℤ) (ω : ℤ → ShellField d) := matrixOperatorNorm
    (oneShellMatrix (cube_isDomain x l) (ω k) y - oneShellStationary x (ω k))
  have hX (k : ℤ) : Measurable (X k) := ShellField.continuous_matrixOperatorNorm.measurable.comp
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      ((measurable_oneShellMatrix _ hyW i j).comp (ShellField.measurable_shellCoordinate k)).sub
        ((measurable_oneShellStationary_apply x i j).comp (ShellField.measurable_shellCoordinate k)))
  have hsum := psi2Norm_inv_mul_sum_le (μ := M.P.toMeasure) (S := C * (K * 6) * √γ) hσ I
    (X := X) (a := fun k ↦ C * ((3 : ℝ) ^ (γ * (k : ℝ)) * b k))
    (fun k _ ↦ (hX k).aestronglyMeasurable) (fun k _ ↦ by positivity)
    (fun k hk ↦ by
      rw [← mul_assoc]
      have hk' := Finset.mem_Ioc.1 (hI hk)
      exact h M γ cstar hM k l r x hk'.1 hk'.2 y hyr) (by
      have h₁ := hs M γ hM hγ l I b hI fun k _ ↦ by positivity
      have h₂ := mul_le_mul_of_nonneg_left (sum_ends_le r l I hI)
        (by positivity : 0 ≤ K * √γ)
      rw [← Finset.mul_sum, mul_left_comm]
      calc _ ≤ C * (K * √γ * 6) := mul_le_mul_of_nonneg_left (h₁.trans h₂) hC.le
        _ = _ := by ring)
  refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans hsum
  rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), Real.norm_of_nonneg (mul_nonneg
    (inv_pos.2 hσ).le (Finset.sum_nonneg fun _ _ ↦ matrixOperatorNorm_nonneg _))]
  exact norm_smul_sum_sub_le hσ I _ _

/-- The gradient of the buffer response, at the points of the cube. -/
theorem exists_buffer_gradient_tail (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (x : Vec d) (l : ℤ), ∀ y ∈ cube x l,
      psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
        ((sigmaBar M (l - (L + 4)) : ℝ)⁻¹ • ∑ k ∈ Finset.Ioc (l - (L + 4) + (L : ℤ)) l,
          oneShellMatrix (cube_isDomain x l) (ω k) y - 0)) M.P.toMeasure ≤
        ENNReal.ofReal (C * √γ) := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_oneShellMatrix_le d
  obtain ⟨K, hK, hs⟩ := exists_sigmaBar_inv_mul_sum_le d hc
  refine ⟨C * (K * 4), by positivity, fun L ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hs⟩ := hs L
  refine ⟨γ₀, hγ₀, fun M γ hM hγ x l y hy ↦ ?_⟩
  let r : ℤ := l - (L + 4)
  let I := Finset.Ioc (r + (L : ℤ)) l
  have hI : I ⊆ Finset.Ioc r l := Finset.Ioc_subset_Ioc_left (by omega)
  have hσ : (0 : ℝ) < sigmaBar M r := (Annealed.sigmaBar M r).2
  let X (k : ℤ) (ω : ℤ → ShellField d) := matrixOperatorNorm
    (oneShellMatrix (cube_isDomain x l) (ω k) y - 0)
  have hX (k : ℤ) : Measurable (X k) := ShellField.continuous_matrixOperatorNorm.measurable.comp
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      ((measurable_oneShellMatrix _ hy i j).comp
        (ShellField.measurable_shellCoordinate k)).sub measurable_const)
  have hcard : ∑ _k ∈ I, (1 : ℝ) = 4 := by
    rw [Finset.sum_const, Int.card_Ioc, show l - (r + (L : ℤ)) = 4 by dsimp only [r]; ring]
    norm_num
  have hsum := psi2Norm_inv_mul_sum_le (μ := M.P.toMeasure) (S := C * (K * 4) * √γ) hσ I
    (X := X) (a := fun k ↦ C * ((3 : ℝ) ^ (γ * (k : ℝ)) * 1))
    (fun k _ ↦ (hX k).aestronglyMeasurable) (fun k _ ↦ by positivity)
    (fun k _ ↦ by
      simp only [X, sub_zero, mul_one]
      exact h M γ cstar hM k l x y hy) (by
      have h₁ := hs M γ hM hγ l I (fun _ ↦ 1) hI fun _ _ ↦ zero_le_one
      rw [hcard] at h₁
      rw [← Finset.mul_sum, mul_left_comm]
      calc _ ≤ C * (K * √γ * 4) := mul_le_mul_of_nonneg_left h₁ hC.le
        _ = _ := by ring)
  refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans hsum
  rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), Real.norm_of_nonneg (mul_nonneg
    (inv_pos.2 hσ).le (Finset.sum_nonneg fun _ _ ↦ matrixOperatorNorm_nonneg _))]
  have h₀ := norm_smul_sum_sub_le hσ I (fun k ↦ oneShellMatrix (cube_isDomain x l) (ω k) y)
    fun _ ↦ 0
  rwa [Finset.sum_const_zero, smul_zero] at h₀

/-- `‖|ΔT_j| + Eᵃ_j + τ_j‖_{ψ₂} ≤ C(d, c_*) √γ` for `γ ≤ γ₀(L)`. -/
theorem exists_blockDefect_psi2Norm_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (x : Vec d) (l : ℤ),
      psi2Norm (blockDefect M L x l) M.P.toMeasure ≤ ENNReal.ofReal (C * √γ) := by
  obtain ⟨C₀, hC₀, hfit⟩ := exists_shellResponse_fit_le d
  obtain ⟨C₁, hC₁, h₁⟩ := exists_active_gradient_tail d hd hc
  obtain ⟨C₂, hC₂, h₂⟩ := exists_buffer_gradient_tail d hc
  refine ⟨d * C₀ * (C₁ + C₂) + 1, by positivity, fun L ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := h₁ L
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ L
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun M γ hM hγ x l ↦ ?_⟩
  let σ : ℝ := sigmaBar M (l - (L + 4))
  let v : ℤ := l - (L + 5)
  have hvl : v ≤ l := by omega
  let Iₐ := Finset.Ioc (l - (L + 4)) (l - (L + 4) + (L : ℤ))
  let I_b := Finset.Ioc (l - (L + 4) + (L : ℤ)) l
  let Nₐ (ω : ℤ → ShellField d) := normalizedL2On (cube x v) fun y ↦ matrixOperatorNorm
    (σ⁻¹ • ∑ k ∈ Iₐ, oneShellMatrix (cube_isDomain x l) (ω k) y - activeMatrix M L x l ω)
  let N_b (ω : ℤ → ShellField d) := normalizedL2On (cube x v) fun y ↦ matrixOperatorNorm
    (σ⁻¹ • ∑ k ∈ I_b, oneShellMatrix (cube_isDomain x l) (ω k) y - 0)
  have hNₐ : psi2Norm Nₐ M.P.toMeasure ≤ ENNReal.ofReal (C₁ * √γ) :=
    psi2Norm_meanSquare_gradient_le M σ x hvl Iₐ (measurable_activeMatrix M L x l) (by positivity)
      (h₁ M γ hM (hγ.trans (min_le_left _ _)) x l)
  have hN_b : psi2Norm N_b M.P.toMeasure ≤ ENNReal.ofReal (C₂ * √γ) :=
    psi2Norm_meanSquare_gradient_le M σ x hvl I_b (T := fun _ ↦ 0) measurable_const
      (by positivity) fun y hy ↦
        h₂ M γ hM (hγ.trans (min_le_right _ _)) x l y (compare_cube_mono x hvl hy)
  have hm : Measurable Nₐ := measurable_normalizedL2On (cube x v)
    (measurable_gradient_sub σ x l Iₐ (measurable_activeMatrix M L x l))
  have hle (ω : ℤ → ShellField d) : blockDefect M L x l ω ≤ (d * C₀) • (Nₐ ω + N_b ω) := by
    have ha (i : Fin d) := hfit σ x l v Iₐ ω i (activeMatrix M L x l ω) hvl
    have hb (i : Fin d) : cubeFit 1 x v (bufferResponse M L x l ω i).toH1Function.toFun ≤
        C₀ * N_b ω := by
      have h := hfit σ x l v I_b ω i 0 hvl
      have e : matVecMul (0 : Mat d) (basisVec i) = 0 := Matrix.zero_mulVec _
      rw [e, sub_zero] at h
      rw [cubeFit, one_mul]
      exact h
    have hs := add_le_add (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ ha i)
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hb i)
    refine hs.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    ring
  refine (psi2Norm_mono_ae (Y := fun ω ↦ (d * C₀) • (Nₐ ω + N_b ω)) (.of_forall fun ω ↦ ?_)).trans ?_
  · rw [Real.norm_of_nonneg (blockDefect_nonneg M L x l ω)]
    exact (hle ω).trans (le_abs_self _)
  · have hadd := (psi2Norm_add_le (Y := N_b) hm.aestronglyMeasurable).trans (add_le_add hNₐ hN_b)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hadd
    rw [psi2Norm_const_smul]
    refine (mul_le_mul_right hadd _).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.sqrt_nonneg γ
    linear_combination this

/-- `‖m_j‖_{ψ₂} ≤ C(d, c_*) √γ` for `γ ≤ γ₀(L)`. -/
theorem exists_blockInner_psi2Norm_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ → ∀ (x : Vec d) (l : ℤ),
      psi2Norm (blockInner M L x l) M.P.toMeasure ≤ ENNReal.ofReal (C * √γ) := by
  obtain ⟨C, hC, h⟩ := qordShellResponse d hd
  obtain ⟨K, hK, hs⟩ := exists_sigmaBar_inv_mul_sum_le d hc
  refine ⟨2 * (d * (C * (K * 3))), by have := NeZero.pos d; positivity, fun L ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hs⟩ := hs L
  refine ⟨γ₀, hγ₀, fun M γ hM hR hγ x l ↦ ?_⟩
  let r : ℤ := l - (L + 4)
  have hσ : (0 : ℝ) < sigmaBar M r := (Annealed.sigmaBar M r).2
  let X (i : Fin d) (k : ℤ) (ω : ℤ → ShellField d) := cubeOscillation (cube x l) l
    (shellResponse 1 x l {k} ω i).toH1Function.toFun
  let Y (i : Fin d) (ω : ℤ → ShellField d) :=
    (sigmaBar M r : ℝ)⁻¹ * ∑ k ∈ Finset.Ioc r l, X i k ω
  let b (k : ℤ) := (1 + √((l : ℝ) - k)) * (3 : ℝ) ^ (k - l)
  have hX₀ (i : Fin d) (k : ℤ) (ω : ℤ → ShellField d) : 0 ≤ X i k ω := oscillation_nonneg _ _ _
  have hY₀ (i : Fin d) (ω : ℤ → ShellField d) : 0 ≤ Y i ω :=
    mul_nonneg (inv_pos.2 hσ).le (Finset.sum_nonneg fun k _ ↦ hX₀ i k ω)
  have hX (i : Fin d) (k : ℤ) (hk : k ≤ l) := h M γ cstar hM hR x k l hk (basisVec i)
    (by simp [vecNorm, basisVec]) (fun ω ↦ shellResponse 1 x l {k} ω i) fun ω ↦ by
      simpa only [Finset.sum_singleton, inv_one, one_smul] using
        isWeakSolution_shellResponse 1 x l {k} ω i
  have hYm (i : Fin d) : AEStronglyMeasurable (Y i) M.P.toMeasure :=
    (Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦
      (hX i k (Finset.mem_Ioc.1 hk).2).1).const_mul _
  have hY (i : Fin d) : psi2Norm (Y i) M.P.toMeasure ≤ ENNReal.ofReal (C * (K * 3) * √γ) := by
    refine psi2Norm_inv_mul_sum_le hσ _ (a := fun k ↦ C * ((3 : ℝ) ^ (γ * (k : ℝ)) * b k))
      (fun k hk ↦ (hX i k (Finset.mem_Ioc.1 hk).2).1) (fun k _ ↦ by positivity)
      (fun k hk ↦ ?_) ?_
    · refine (hX i k (Finset.mem_Ioc.1 hk).2).2.trans_eq (congrArg _ ?_)
      dsimp only [b]
      ring
    · have h₁ := hs M γ hM hγ l _ b (Finset.Subset.refl _) fun k _ ↦ by positivity
      have h₂ := mul_le_mul_of_nonneg_left (sum_top_le r l) (by positivity : 0 ≤ K * √γ)
      rw [← Finset.mul_sum, mul_left_comm]
      calc _ ≤ C * (K * √γ * 3) := mul_le_mul_of_nonneg_left (h₁.trans h₂) hC.le
        _ = _ := by ring
  have hosc (i : Fin d) (ω : ℤ → ShellField d) (I : Finset ℤ) (hI : I ⊆ Finset.Ioc r l) :
      cubeOscillation (cube x l) l
        (shellResponse (sigmaBar M r) x l I ω i).toH1Function.toFun ≤ Y i ω :=
    (shellResponse_oscillation_le_sum hσ x l I ω i).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hI fun k _ _ ↦ hX₀ i k ω) (inv_pos.2 hσ).le)
  have hle (ω : ℤ → ShellField d) : blockInner M L x l ω ≤ (2 : ℝ) • ∑ i, Y i ω := by
    rw [smul_eq_mul, Finset.mul_sum, blockInner, innerOscillation]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (oscillation_add_le (activeResponse M L x l ω i).toH1Function.memL2
      (bufferResponse M L x l ω i).toH1Function.memL2).trans ?_
    rw [two_mul]
    exact add_le_add (hosc i ω _ (Finset.Ioc_subset_Ioc_right (by omega)))
      (hosc i ω _ (Finset.Ioc_subset_Ioc_left (by omega)))
  refine (psi2Norm_mono_ae (Y := fun ω ↦ (2 : ℝ) • ∑ i, Y i ω) (.of_forall fun ω ↦ ?_)).trans ?_
  · rw [Real.norm_of_nonneg (blockInner_nonneg M L x l ω)]
    exact (hle ω).trans (le_abs_self _)
  · have hsum := (psi2Norm_sum_le Finset.univ fun i _ ↦ hYm i).trans
      (Finset.sum_le_sum fun i _ ↦ hY i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum
    rw [psi2Norm_const_smul]
    refine (mul_le_mul_right hsum _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_two]
    congr 1
    ring

end QuenchedIntermittency.OrderBlock
