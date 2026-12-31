module

public import AnomalousScaling.Prelim.CountGeo.Variables
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterMoment
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterTail
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ResponseTail
import AnomalousScaling.Prelim.Count.ShellColumns
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Finset.SuccPred

/-! # The exponential moments of the sums of `Π_r^{1/2}`

Step 5f(d) of Section 11 (`sections/12-order.tex:248`). As
`Π_r^{1/2} ≤ √γ ∑_k 3^{-s|r-k|} ζ_{r,k}`, a weighted sum of these terms over scales `r` is at most
`√γ ∑_k V_k` with independent variables `V_k`, each depending on one shell.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.IndependentSums Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.SubGaussian
open scoped ENNReal Topology

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- `‖ζ_{l,k}‖_{ψ₂} ≤ C(d) (1 + |l - k|)`. -/
private theorem exists_psi2Norm_countZeta_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x : Vec d) (l k : ℤ),
      psi2Norm (fun ω ↦ (countZeta M.gamma ∅ ω x l k).toReal) M.P.toMeasure ≤
        ENNReal.ofReal (C * (1 + (l - k).natAbs)) := by
  let D := 1 + (d : ℝ) * Real.log 3 + gammaMomentConst 1
  have hg : 0 ≤ gammaMomentConst 1 := (gammaMomentConst_pos one_pos).le
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hD : 0 < D := by positivity
  refine ⟨4 * √D, by positivity, fun M x l k ↦ ?_⟩
  rw [mul_assoc]
  refine psi2Norm_countZeta_le_of_moments M x l k fun q hq ↦
    (eLpNorm_countZeta_le M x l k hq).trans (ENNReal.ofReal_le_ofReal ?_)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  let n : ℝ := (l - k).natAbs
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn' : ((l - k).toNat : ℝ) ≤ n :=
    Nat.cast_le.2 (by omega : (l - k).toNat ≤ (l - k).natAbs)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt hq₀.le]
  have hdl : 0 ≤ (d : ℝ) * Real.log 3 := by positivity
  have h₁ : 1 ≤ (1 + n) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right hn)
  have h₂ : n ≤ (1 + n) ^ 2 := by nlinarith only [hn]
  have h₃ : 1 ≤ (1 + n) ^ 2 * q := one_le_mul_of_one_le_of_one_le h₁ hq
  have h₄ : (d : ℝ) * Real.log 3 * (l - k).toNat ≤ d * Real.log 3 * ((1 + n) ^ 2 * q) :=
    mul_le_mul_of_nonneg_left
      (hn'.trans (h₂.trans (le_mul_of_one_le_right (sq_nonneg _) hq))) hdl
  have h₅ : gammaMomentConst 1 * q ≤ gammaMomentConst 1 * ((1 + n) ^ 2 * q) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hq₀.le h₁) hg
  linarith only [h₃, h₄, h₅]

private theorem sum_natAbs_le {h : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ h n) (hs : Summable h) (A : Finset ℤ)
    (r : ℤ) : ∑ k ∈ A, h (r - k).natAbs ≤ 2 * ∑' n, h n := by
  have key (B : Finset ℤ) (hB : Set.InjOn (fun k ↦ (r - k).natAbs) B) :
      ∑ k ∈ B, h (r - k).natAbs ≤ ∑' n, h n := by
    rw [← Finset.sum_image (f := h) hB]
    exact hs.sum_le_tsum _ fun n _ ↦ h₀ n
  rw [← Finset.sum_filter_add_sum_filter_not A (· ≤ r), two_mul]
  refine add_le_add (key _ fun a ha b hb hab ↦ ?_) (key _ fun a ha b hb hab ↦ ?_)
  · have h₁ := (Finset.mem_filter.1 ha).2
    have h₂ := (Finset.mem_filter.1 hb).2
    dsimp only at hab
    omega
  · have h₁ := (Finset.mem_filter.1 ha).2
    have h₂ := (Finset.mem_filter.1 hb).2
    dsimp only at hab
    omega

private theorem sqrt_sum_sq_le (A : Finset ℤ) (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    √(∑ k ∈ A, a k ^ 2) ≤ ∑ k ∈ A, a k :=
  Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun k _ ↦ ha k,
    Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ ha k⟩

/-- `Π_r^{1/2}` is at most the limit of its linearized partial sums. -/
private theorem exists_tendsto_sqrt_psi (s : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℤ → ShellField d)
    (x : Vec d) (r : ℤ) : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 √(countPsiS s γ ∅ ω x r).toReal) ∧
      ∀ N, c N ≤ √γ * ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (3 : ℝ) ^ (-(s * |(r : ℝ) - k|)) * (countZeta γ ∅ ω x r k).toReal := by
  have hterm (k : ℤ) : 0 ≤ (3 : ℝ) ^ (-(s * |(r : ℝ) - k|)) * (countZeta γ ∅ ω x r k).toReal :=
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  by_cases htop : countPsiS s γ ∅ ω x r = ∞
  · refine ⟨fun _ ↦ 0, ?_, fun N ↦
      mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ ↦ hterm k)⟩
    rw [htop, ENNReal.toReal_top, Real.sqrt_zero]
    exact tendsto_const_nhds
  let a (k : ℤ) := √γ * ((3 : ℝ) ^ (-(s * |(r : ℝ) - k|)) * (countZeta γ ∅ ω x r k).toReal)
  have hsum : HasSum (fun k ↦ a k ^ 2) (countPsiS s γ ∅ ω x r).toReal := by
    rw [countPsiS, ← ENNReal.tsum_mul_left] at htop ⊢
    have hs := ENNReal.hasSum_toReal htop
    rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top htop)]
    refine hs.congr_fun fun k ↦ ?_
    have e : ((3 : ℝ) ^ (-(s * |(r : ℝ) - k|))) ^ 2 = 3 ^ (-(2 * s * |(r : ℝ) - k|)) := by
      rw [← Real.rpow_mul_natCast zero_le_three]
      congr 1
      push_cast
      ring
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ,
      ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _), ENNReal.toReal_pow, mul_pow,
      mul_pow, Real.sq_sqrt hγ, e]
  have hS : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun _ _ h ↦ Finset.Icc_subset_Icc (by omega) (by omega))
      fun k ↦ ⟨k.natAbs, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  refine ⟨fun N ↦ √(∑ k ∈ Finset.Icc (-(N : ℤ)) N, a k ^ 2),
    (Real.continuous_sqrt.tendsto _).comp (hsum.comp hS), fun N ↦ ?_⟩
  refine (sqrt_sum_sq_le _ a fun k ↦ mul_nonneg (Real.sqrt_nonneg _) (hterm k)).trans_eq ?_
  rw [Finset.mul_sum]

/-- The exponential moments of `∑_r w_r Π_r^{1/2}` over a finite set of scales, with weights in
`[0, 1]`, for any exponent `s > 0` in `Π_r`. -/
theorem exists_piSum_exp_moment_le (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x : Vec d) (I : Finset ℤ) (w : ℤ → ℝ),
      (∀ r ∈ I, w r ∈ Set.Icc 0 1) → ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, w r * √(countPsiS s M.gamma ∅ ω x r).toReal))
        ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (C * (t * √M.gamma + t ^ 2 * M.gamma) * ∑ r ∈ I, w r)) := by
  obtain ⟨C, hC, hζ⟩ := exists_psi2Norm_countZeta_le d
  let ρ : ℝ := 3 ^ (-s)
  have hρ : 0 < ρ := by positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  let h (n : ℕ) : ℝ := ρ ^ n * (1 + n)
  have h₀ (n : ℕ) : 0 ≤ h n := by positivity
  have hsum : Summable h := by
    have h₁ := summable_geometric_of_lt_one hρ.le hρ₁
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hρ.le] : ‖ρ‖ < 1)
    refine (h₁.add h₂).congr fun n ↦ ?_
    dsimp only [h]
    ring
  let G : ℝ := 2 * ∑' n, h n
  have hG : 0 ≤ G := mul_nonneg zero_le_two (tsum_nonneg h₀)
  refine ⟨6 * (C * G + (C * G) ^ 2) + 1, by positivity, fun M x I w hw t ht ↦ ?_⟩
  have hγ := M.shellPrefix.gamma_pos
  let W := ∑ r ∈ I, w r
  have hW : 0 ≤ W := Finset.sum_nonneg fun r hr ↦ (hw r hr).1
  let c (r k : ℤ) : ℝ := 3 ^ (-(s * |(r : ℝ) - k|))
  have hc (r k : ℤ) : c r k = ρ ^ (r - k).natAbs := by
    dsimp only [c, ρ]
    rw [← Real.rpow_mul_natCast zero_le_three, Nat.cast_natAbs]
    push_cast
    rw [neg_mul]
  let V (k : ℤ) (ω : ℤ → ShellField d) :=
    ∑ r ∈ I, w r * (c r k * (countZeta M.gamma ∅ ω x r k).toReal)
  let β (k : ℤ) := ∑ r ∈ I, w r * h (r - k).natAbs
  have hβ₀ (k : ℤ) : 0 ≤ β k := Finset.sum_nonneg fun r hr ↦ mul_nonneg (hw r hr).1 (h₀ _)
  have hβG (k : ℤ) : β k ≤ G := by
    refine (Finset.sum_le_sum fun r hr ↦ mul_le_of_le_one_left (h₀ _) (hw r hr).2).trans ?_
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ ↦ ?_) (sum_natAbs_le h₀ hsum I k)
    rw [show (r - k).natAbs = (k - r).natAbs by omega]
  have hβs (A : Finset ℤ) : ∑ k ∈ A, β k ≤ G * W := by
    dsimp only [β, W]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [← Finset.mul_sum, mul_comm G]
    exact mul_le_mul_of_nonneg_left (sum_natAbs_le h₀ hsum A r) (hw r hr).1
  have hVm (k : ℤ) : Measurable (V k) := Finset.measurable_fun_sum _ fun r _ ↦
    ((measurable_countZeta M.gamma ∅ x r k).ennreal_toReal.const_mul _).const_mul _
  have hVψ (k : ℤ) : psi2Norm (V k) M.P.toMeasure ≤ ENNReal.ofReal (C * β k) := by
    refine (psi2Norm_sum_le I fun r _ ↦ (((measurable_countZeta M.gamma ∅ x r
      k).ennreal_toReal.const_mul _).const_mul _).aestronglyMeasurable).trans ?_
    have hβ : C * β k = ∑ r ∈ I, C * (w r * h (r - k).natAbs) := Finset.mul_sum _ _ _
    rw [hβ, ENNReal.ofReal_sum_of_nonneg fun r hr ↦
      mul_nonneg hC.le (mul_nonneg (hw r hr).1 (h₀ _))]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hwc : 0 ≤ w r * c r k := mul_nonneg (hw r hr).1 (Real.rpow_nonneg zero_le_three _)
    simp only [← mul_assoc]
    refine (psi2Norm_const_smul (w r * c r k) _).trans_le ?_
    refine (mul_le_mul_right (hζ M x r k) _).trans_eq ?_
    rw [abs_of_nonneg hwc, ← ENNReal.ofReal_mul hwc, hc]
    congr 1
    dsimp only [h]
    ring
  have hind : iIndepFun V M.P.toMeasure := (iIndepFun_countZeta_columns M M.gamma ∅ x).comp
    (fun k f ↦ ∑ r ∈ I, w r * (c r k * (f r).toReal)) fun k ↦
      Finset.measurable_fun_sum _ fun r _ ↦
        (((measurable_pi_apply r).ennreal_toReal).const_mul _).const_mul _
  let S (N : ℕ) := Finset.Icc (-(N : ℤ)) N
  have hN (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * √M.gamma * ∑ k ∈ S N, V k ω))
      ∂M.P.toMeasure ≤ ENNReal.ofReal (Real.exp ((6 * (C * G + (C * G) ^ 2) + 1) *
        (t * √M.gamma + t ^ 2 * M.gamma) * W)) := by
    refine (lintegral_exp_sum_le_of_psi2Norm hind hVm (fun k ↦ mul_nonneg hC.le (hβ₀ k)) hVψ
      (S N) (by positivity)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have h₁ : ∑ k ∈ S N, C * β k ≤ C * G * W := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hβs _) hC.le
    have h₂ : ∑ k ∈ S N, (C * β k) ^ 2 ≤ (C * G) ^ 2 * W := by
      calc _ ≤ ∑ k ∈ S N, C * G * (C * β k) := Finset.sum_le_sum fun k _ ↦ by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβG k) hC.le)
              (mul_nonneg hC.le (hβ₀ k))
        _ ≤ C * G * (C * G * W) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = _ := by ring
    rw [mul_pow, Real.sq_sqrt hγ.le]
    have hτ : 0 ≤ t * √M.gamma := by positivity
    have hτ₂ : 0 ≤ t ^ 2 * M.gamma := by positivity
    have p₁ := mul_le_mul_of_nonneg_left h₁ hτ
    have p₂ := mul_le_mul_of_nonneg_left h₂ hτ₂
    have p₃ : 0 ≤ C * G * (t ^ 2 * M.gamma) * W := by positivity
    have p₄ : 0 ≤ (C * G) ^ 2 * (t * √M.gamma) * W := by positivity
    have p₅ : 0 ≤ (t * √M.gamma + t ^ 2 * M.gamma) * W := by positivity
    linarith only [p₁, p₂, p₃, p₄, p₅]
  refine le_trans (lintegral_mono fun ω ↦ ?_)
    ((lintegral_liminf_le fun N ↦ ((Finset.measurable_fun_sum (S N) fun k _ ↦
      hVm k).const_mul (t * √M.gamma)).exp.ennreal_ofReal).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall (f := atTop) hN)))
  choose b hb hble using exists_tendsto_sqrt_psi s hγ.le ω x
  have hlim : Tendsto (fun N ↦ ∑ r ∈ I, w r * b r N) atTop
      (𝓝 (∑ r ∈ I, w r * √(countPsiS s M.gamma ∅ ω x r).toReal)) :=
    tendsto_finsetSum _ fun r _ ↦ (hb r).const_mul _
  refine (ENNReal.tendsto_ofReal (hlim.const_mul t).rexp).liminf_eq.symm.trans_le
    (liminf_le_liminf (.of_forall fun N ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ht
  refine (Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hble r N) (hw r hr).1).trans_eq ?_
  dsimp only [V]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_left_comm, ← Finset.mul_sum]

end QuenchedIntermittency.OrderBlock
