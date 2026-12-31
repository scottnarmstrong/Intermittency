module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterColumn
public import AnomalousScaling.Common.SubGaussian.Basic
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterMoment
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ResponseTail
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Count.ShellColumns

/-! # The exponential moments of the sum of the columns `b_j`

Step 5f(c) of Section 11 (`sections/12-order.tex:246`). The size `ζ_{l,k}` of a shell above the
scale `l` is at most `ζ_{k,k}`, and these are independent sub-Gaussian variables. After exchanging
the sums, the shell `k` carries the weight `α_k = ∑_{j : l_j < k} 2^{-(k - l_j)} ≤ 1`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.SubGaussian
open scoped ENNReal Topology

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The size of a shell on a smaller cube is at most its size on the cube of its own scale. -/
theorem countZeta_le_diagonal (γ : ℝ) (ω : ℤ → ShellField d) (x : Vec d) {l k : ℤ} (h : l ≤ k) :
    countZeta γ ∅ ω x l k ≤ countZeta γ ∅ ω x k k :=
  biSup_mono fun _ hy ↦ compare_cube_mono x h hy

/-- Moments of order `√q` give a sub-Gaussian bound for the size of a shell. -/
theorem psi2Norm_countZeta_le_of_moments (M : ABKModel d) (x : Vec d) (l k : ℤ) {C : ℝ}
    (h : ∀ q : ℝ, 1 ≤ q → eLpNorm (fun ω ↦ countZeta M.gamma ∅ ω x l k) (ENNReal.ofReal q)
      M.P.toMeasure ≤ ENNReal.ofReal (C * √q)) :
    psi2Norm (fun ω ↦ (countZeta M.gamma ∅ ω x l k).toReal) M.P.toMeasure ≤
      ENNReal.ofReal (4 * C) := by
  have hm := measurable_countZeta M.gamma ∅ x l k
  refine (psi2Norm_le_iSup_moments hm.ennreal_toReal.aestronglyMeasurable).trans ?_
  rw [ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat]
  refine mul_le_mul_right (iSup₂_le fun q hq ↦ ?_) _
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have h₁ : eLpNorm' (fun ω ↦ (countZeta M.gamma ∅ ω x l k).toReal) q M.P.toMeasure ≤
      ENNReal.ofReal (C * √q) := by
    refine le_trans ?_ (h q hq)
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq₀).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq₀.le]
    · refine eLpNorm'_mono_enorm_ae hq₀.le (.of_forall fun ω ↦ ?_)
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
      exact ENNReal.ofReal_toReal_le
    · exact hm.aestronglyMeasurable
  refine (mul_le_mul_right h₁ _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hq₀.le _), Real.rpow_neg hq₀.le,
    ← Real.sqrt_eq_rpow, mul_left_comm, inv_mul_cancel₀ (Real.sqrt_pos.2 hq₀).ne', mul_one]

/-- The size of a shell at its own scale is sub-Gaussian. -/
theorem exists_psi2Norm_diagonal_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (M : ABKModel d) (x : Vec d) (k : ℤ),
      psi2Norm (fun ω ↦ (countZeta M.gamma ∅ ω x k k).toReal) M.P.toMeasure ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_countZeta_le
  exact ⟨4 * C, by linarith only [hC], fun d M x k ↦
    psi2Norm_countZeta_le_of_moments M x k k (h d M x k k le_rfl)⟩

/-- The weight `α_k` of the shell `k`, from the scales `l_j` with `l_j < k ≤ l_j + N`. -/
private noncomputable def shellWeight (e : ℕ → ℤ) (J : Finset ℕ) (N : ℕ) (k : ℤ) : ℝ :=
  ∑ j ∈ J.filter (fun j ↦ k ∈ Finset.Ioc (e j) (e j + N)), (1 / 2 : ℝ) ^ ((k - e j - 1).toNat + 1)

private theorem sum_half_le {ι : Type*} (A : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f A) :
    ∑ j ∈ A, (1 / 2 : ℝ) ^ (f j + 1) ≤ 1 := by
  classical
  simp only [pow_succ, ← Finset.sum_mul]
  rw [← Finset.sum_image (f := fun n ↦ (1 / 2 : ℝ) ^ n) hf]
  have h := summable_geometric_two.sum_le_tsum (A.image f) fun _ _ ↦ by positivity
  rw [tsum_geometric_two] at h
  linarith only [h]

private theorem shellWeight_le_one {e : ℕ → ℤ} (he : Function.Injective e) (J : Finset ℕ) (N : ℕ)
    (k : ℤ) : shellWeight e J N k ≤ 1 := by
  refine sum_half_le _ (fun j ↦ (k - e j - 1).toNat) fun a ha b hb hab ↦ he ?_
  have h₁ := Finset.mem_Ioc.1 (Finset.mem_filter.1 ha).2
  have h₂ := Finset.mem_Ioc.1 (Finset.mem_filter.1 hb).2
  dsimp only at hab
  omega

private theorem sum_shellWeight (e : ℕ → ℤ) (J : Finset ℕ) (N : ℕ) (z : ℤ → ℝ) :
    ∑ k ∈ J.biUnion (fun j ↦ Finset.Ioc (e j) (e j + N)), shellWeight e J N k * z k =
      ∑ j ∈ J, ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * z (e j + n + 1) := by
  have h (j : ℕ) : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * z (e j + n + 1) =
      ∑ k ∈ Finset.Ioc (e j) (e j + N), (1 / 2 : ℝ) ^ ((k - e j - 1).toNat + 1) * z k := by
    rw [sum_shift]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show e j + (n : ℤ) + 1 - e j - 1 = n by ring, Int.toNat_natCast]
  simp only [h, shellWeight, Finset.sum_mul]
  refine Finset.sum_comm' fun k j ↦ ?_
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨⟨j, h.2, h.1⟩, h.2, h.1⟩⟩

/-- The exponential moment of a weighted sum of the independent sizes `ζ_{k,k}`. -/
private theorem exists_weighted_moment_le :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) (M : ABKModel d) (x : Vec d) (F : Finset ℤ) (α : ℤ → ℝ) (A s : ℝ),
      (∀ k, 0 ≤ α k) → (∀ k, α k ≤ 1) → ∑ k ∈ F, α k ≤ A → 0 ≤ s →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * ∑ k ∈ F, α k *
        (countZeta M.gamma ∅ ω x k k).toReal)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (B * (s + s ^ 2) * A)) := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_diagonal_le
  refine ⟨6 * (C + C ^ 2), by positivity, fun d M x F α A s hα hα₁ hA hs ↦ ?_⟩
  have hz (k : ℤ) : Measurable fun ω ↦ α k * (countZeta M.gamma ∅ ω x k k).toReal :=
    (measurable_countZeta M.gamma ∅ x k k).ennreal_toReal.const_mul _
  have hψ (k : ℤ) : psi2Norm (fun ω ↦ α k * (countZeta M.gamma ∅ ω x k k).toReal) M.P.toMeasure ≤
      ENNReal.ofReal (α k * C) := by
    refine (psi2Norm_const_smul (α k) _).trans_le ?_
    rw [abs_of_nonneg (hα k), ENNReal.ofReal_mul (hα k)]
    exact mul_le_mul_right (h d M x k) _
  have hind := (iIndepFun_countZeta_columns M M.gamma ∅ x).comp
    (fun k f ↦ α k * (f k).toReal) fun k ↦ ((measurable_pi_apply k).ennreal_toReal).const_mul _
  refine (lintegral_exp_sum_le_of_psi2Norm hind hz (fun k ↦ mul_nonneg (hα k) hC.le) hψ F
    hs).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h₁ : ∑ k ∈ F, α k * C ≤ C * A := by
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hA hC.le
  have h₂ : ∑ k ∈ F, (α k * C) ^ 2 ≤ C ^ 2 * A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (sq_nonneg C))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (hα k) (hα₁ k) two_ne_zero) (sq_nonneg C)
  have hA₀ : 0 ≤ A := (Finset.sum_nonneg fun k _ ↦ hα k).trans hA
  have p₁ := mul_le_mul_of_nonneg_left h₁ hs
  have p₂ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg s)
  have p₃ : 0 ≤ C * s ^ 2 * A := by positivity
  have p₄ : 0 ≤ C ^ 2 * s * A := by positivity
  linarith only [p₁, p₂, p₃, p₄]

/-- The finite sums of the columns, after the exchange of the sums. -/
private theorem truncated_le {γ : ℝ} (hγ : γ ≤ 1 / 4) (ω : ℤ → ShellField d) (x : Vec d)
    (e : ℕ → ℤ) (J : Finset ℕ) (N : ℕ) :
    ∑ j ∈ J, ∑ n ∈ Finset.range N, √γ * ((3 : ℝ) ^ (-((1 - γ) * ((n : ℝ) + 1))) *
      (countZeta γ ∅ ω x (e j) (e j + n + 1)).toReal) ≤
      √γ * ∑ k ∈ J.biUnion (fun j ↦ Finset.Ioc (e j) (e j + N)),
        shellWeight e J N k * (countZeta γ ∅ ω x k k).toReal := by
  rw [sum_shellWeight e J N fun k ↦ (countZeta γ ∅ ω x k k).toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (Real.sqrt_nonneg _)
  exact mul_le_mul (outerWeight_le hγ n) (ENNReal.toReal_mono (countZeta_lt_top γ ∅ ω x _ _).ne
    (countZeta_le_diagonal γ ω x (by omega))) ENNReal.toReal_nonneg (by positivity)

private theorem outerColumn_hasSum {γ : ℝ} (ω : ℤ → ShellField d) (x : Vec d) (l : ℤ)
    (h : outerColumn γ ω x l ≠ ∞) :
    HasSum (fun n : ℕ ↦ √γ * ((3 : ℝ) ^ (-((1 - γ) * ((n : ℝ) + 1))) *
      (countZeta γ ∅ ω x l (l + n + 1)).toReal)) (outerColumn γ ω x l).toReal := by
  rw [outerColumn, ← ENNReal.tsum_mul_left] at h ⊢
  have hs := ENNReal.hasSum_toReal h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg γ),
    ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _)] at hs
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg γ),
    ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _)]
  exact hs

/-- The exponential moments of `∑_j b_j`, over any distinct scales `l_j`. -/
theorem exists_outerSum_exp_moment_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (M : ABKModel d) (x : Vec d) (e : ℕ → ℤ), Function.Injective e →
      ∀ (J : Finset ℕ) (t : ℝ), 0 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ j ∈ J, (outerColumn M.gamma ω x (e j)).toReal))
        ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (C * (t * √M.gamma + t ^ 2 * M.gamma) * J.card)) := by
  obtain ⟨B, hB, h⟩ := exists_weighted_moment_le
  refine ⟨B, hB, fun d M x e he J t ht ↦ ?_⟩
  have hγ := M.shellPrefix.gamma_pos
  have hγ₁ := M.shellPrefix.gamma_le_quarter
  let b (N : ℕ) (ω : ℤ → ShellField d) := ∑ j ∈ J, ∑ n ∈ Finset.range N, √M.gamma *
    ((3 : ℝ) ^ (-((1 - M.gamma) * ((n : ℝ) + 1))) *
      (countZeta M.gamma ∅ ω x (e j) (e j + n + 1)).toReal)
  have hbm (N : ℕ) : Measurable (b N) := Finset.measurable_fun_sum _ fun j _ ↦
    Finset.measurable_fun_sum _ fun n _ ↦
      ((measurable_countZeta M.gamma ∅ x _ _).ennreal_toReal.const_mul _).const_mul _
  have hbN (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * b N ω)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (Real.exp (B * (t * √M.gamma + t ^ 2 * M.gamma) * J.card)) := by
    have hA : ∑ k ∈ J.biUnion (fun j ↦ Finset.Ioc (e j) (e j + N)), shellWeight e J N k ≤
        J.card := by
      have h₁ := sum_shellWeight e J N fun _ ↦ 1
      simp only [mul_one] at h₁
      rw [h₁, ← nsmul_one]
      exact Finset.sum_le_card_nsmul _ _ _ fun j _ ↦
        sum_half_le (Finset.range N) id Function.injective_id.injOn
    have h₂ := h d M x _ (shellWeight e J N) J.card (t * √M.gamma)
      (fun k ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (shellWeight_le_one he J N) hA
      (by positivity)
    rw [mul_pow, Real.sq_sqrt hγ.le] at h₂
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans h₂
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (truncated_le hγ₁ ω x e J N) ht
  have hlim : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (Real.exp (t * ∑ j ∈ J,
      (outerColumn M.gamma ω x (e j)).toReal)) =
        liminf (fun N ↦ ENNReal.ofReal (Real.exp (t * b N ω))) atTop := by
    filter_upwards [ae_all_iff.2 fun j ↦ ae_outerColumn_ne_top M x (e j)] with ω hω
    have hb : Tendsto (fun N ↦ b N ω) atTop
        (𝓝 (∑ j ∈ J, (outerColumn M.gamma ω x (e j)).toReal)) :=
      tendsto_finsetSum _ fun j _ ↦ (outerColumn_hasSum ω x (e j) (hω j)).tendsto_sum_nat
    exact (ENNReal.tendsto_ofReal (hb.const_mul t).rexp).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  exact (lintegral_liminf_le fun N ↦ ((hbm N).const_mul t).exp.ennreal_ofReal).trans
    (liminf_le_of_frequently_le' (.of_forall hbN))

end QuenchedIntermittency.OrderBlock
