module

public import AnomalousScaling.Prelim.CountGeo.Variables
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Count.ShellMoments
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Probability.Independence.Integration
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterMoment
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterTail

/-! # The exponential moments of the sums of `Π_r`

For Steps 5f(e) and 5f(f) of Section 11 (`sections/12-order.tex:250–262`). The failures of
`Π_r ≤ t` are counted by `Π_r / t`, and the product `h_j` is at most a sum of terms of this size.
A sum of `Π_r` over scales is at most `γ ∑_k V_k²` with independent sub-Gaussian variables `V_k`,
each depending on one shell. Therefore it has an exponential moment at every charge up to a small
multiple of `γ⁻¹`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.IndependentSums Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.SubGaussian
open scoped ENNReal Topology

namespace QuenchedIntermittency.OrderMoment

variable {d : ℕ}

/-- The sub-Gaussian size of a shell on a cube, with the square root of the scale difference. -/
private theorem exists_subGaussian_countZeta (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x : Vec d) (l k : ℤ),
      psi2Norm (fun ω ↦ (countZeta M.gamma ∅ ω x l k).toReal) M.P.toMeasure ≤
        ENNReal.ofReal (C * √(1 + |(l - k : ℤ)| : ℤ)) := by
  let D := 1 + (d : ℝ) * Real.log 3 + gammaMomentConst 1
  have hg : 0 ≤ gammaMomentConst 1 := (gammaMomentConst_pos one_pos).le
  have hdl : 0 ≤ (d : ℝ) * Real.log 3 := mul_nonneg d.cast_nonneg (Real.log_nonneg (by norm_num))
  have hD : 0 < D := by positivity
  refine ⟨4 * √D, by positivity, fun M x l k ↦ ?_⟩
  let u : ℝ := ((1 + |l - k| : ℤ) : ℝ)
  have hn : ((l - k).toNat : ℝ) ≤ u - 1 := by
    have : ((l - k).toNat : ℤ) ≤ 1 + |l - k| - 1 := by
      rw [add_sub_cancel_left, Int.toNat_eq_max]
      exact max_le (le_abs_self _) (abs_nonneg _)
    dsimp only [u]
    exact_mod_cast this
  have hu : 1 ≤ u := by
    have : (0 : ℝ) ≤ (l - k).toNat := Nat.cast_nonneg _
    linarith only [this, hn]
  rw [mul_assoc, ← Real.sqrt_mul hD.le]
  refine OrderBlock.psi2Norm_countZeta_le_of_moments M x l k fun q hq ↦
    (OrderBlock.eLpNorm_countZeta_le M x l k hq).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hq₀ := zero_le_one.trans hq
  have huq : 1 ≤ u * q := one_le_mul_of_one_le_of_one_le hu hq
  have h₁ : (d : ℝ) * Real.log 3 * (l - k).toNat ≤ d * Real.log 3 * (u * q) :=
    mul_le_mul_of_nonneg_left (hn.trans ((sub_le_self u zero_le_one).trans
      (le_mul_of_one_le_right (zero_le_one.trans hu) hq))) hdl
  have h₂ : gammaMomentConst 1 * q ≤ gammaMomentConst 1 * (u * q) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hq₀ hu) hg
  change _ ≤ D * u * q
  dsimp only [D]
  linarith only [huq, h₁, h₂]

private theorem summable_natAbs_weight {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    Summable fun j : ℤ ↦ ρ ^ j.natAbs * (1 + (j.natAbs : ℝ)) := by
  have hN : Summable fun n : ℕ ↦ ρ ^ n * (1 + (n : ℝ)) := by
    refine ((summable_geometric_of_lt_one hρ.le hρ₁).add
      (summable_pow_mul_geometric_of_norm_lt_one 1
        (by rwa [Real.norm_of_nonneg hρ.le] : ‖ρ‖ < 1))).congr fun n ↦ ?_
    ring
  refine Summable.of_nat_of_neg (hN.congr fun n ↦ ?_) (hN.congr fun n ↦ ?_)
  · rw [Int.natAbs_natCast]
  · rw [Int.natAbs_neg, Int.natAbs_natCast]

/-- Almost surely, `Π_r` is finite. -/
theorem ae_countPsiS_ne_top (M : ABKModel d) {s : ℝ} (hs : 0 < s) (x : Vec d) (r : ℤ) :
    ∀ᵐ ω ∂M.P.toMeasure, countPsiS s M.gamma ∅ ω x r ≠ ∞ := by
  let D := 1 + (d : ℝ) * Real.log 3 + gammaMomentConst 1
  have hg : 0 ≤ gammaMomentConst 1 := (gammaMomentConst_pos one_pos).le
  have hdl : 0 ≤ (d : ℝ) * Real.log 3 := mul_nonneg d.cast_nonneg (Real.log_nonneg (by norm_num))
  have hD : 0 < D := by positivity
  let ρ : ℝ := 3 ^ (-(2 * s))
  have hρ : 0 < ρ := by positivity
  have hρ₁ : ρ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
  let h (j : ℤ) : ℝ := D * (ρ ^ j.natAbs * (1 + (j.natAbs : ℝ)))
  have hsum : Summable fun k : ℤ ↦ h (r - k) :=
    ((summable_natAbs_weight hρ hρ₁).mul_left D).comp_injective sub_right_injective
  have hm (k : ℤ) : Measurable fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s * |(r : ℝ) - k|))) *
      countZeta M.gamma ∅ ω x r k ^ 2 :=
    ((measurable_countZeta M.gamma ∅ x r k).pow_const 2).const_mul _
  have hterm (k : ℤ) : ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s * |(r : ℝ) - k|))) *
      countZeta M.gamma ∅ ω x r k ^ 2 ∂M.P.toMeasure ≤ ENNReal.ofReal (h (r - k)) := by
    have h₁ := countZeta_square_moment M ∅ x r k (q := 1) le_rfl
    simp only [ENNReal.rpow_one, div_one, mul_one] at h₁
    rw [lintegral_const_mul _ ((measurable_countZeta M.gamma ∅ x r k).pow_const 2)]
    refine (mul_le_mul_right h₁ _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (3 : ℝ) ^ (-(2 * s * |(r : ℝ) - k|)) = ρ ^ (r - k).natAbs := by
      dsimp only [ρ]
      rw [← Real.rpow_mul_natCast zero_le_three, Nat.cast_natAbs]
      push_cast
      rw [neg_mul]
    have hn : ((r - k).toNat : ℝ) ≤ (r - k).natAbs :=
      Nat.cast_le.2 (by lia : (r - k).toNat ≤ (r - k).natAbs)
    have hn₀ : (0 : ℝ) ≤ (r - k).natAbs := Nat.cast_nonneg _
    rw [e]
    calc _ ≤ ρ ^ (r - k).natAbs * (D * (1 + ((r - k).natAbs : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h₂ := mul_le_mul_of_nonneg_left hn hdl
          have h₃ := mul_nonneg hg hn₀
          dsimp only [D]
          linarith only [h₂, h₃, hn₀, hdl]
      _ = _ := by dsimp only [h]; ring
  have hfin : ∫⁻ ω, ∑' k : ℤ, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s * |(r : ℝ) - k|))) *
      countZeta M.gamma ∅ ω x r k ^ 2 ∂M.P.toMeasure ≠ ∞ := by
    rw [lintegral_tsum fun k ↦ (hm k).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hfin] with ω hω
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω.ne

private theorem sum_shift_le {h : ℤ → ℝ} (h₀ : ∀ n, 0 ≤ h n) (hs : Summable h) (A : Finset ℤ)
    {f : ℤ → ℤ} (hf : Function.Injective f) : ∑ k ∈ A, h (f k) ≤ ∑' n, h n := by
  rw [← Finset.sum_image (f := h) hf.injOn]
  exact hs.sum_le_tsum _ fun n _ ↦ h₀ n

/-- The exponential moment of a square at a small charge. -/
private theorem lintegral_exp_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (htb : t * b ^ 2 ≤ 1) (h : psi2Norm X μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω ^ 2)) ∂μ ≤ ENNReal.ofReal (Real.exp (t * b ^ 2)) := by
  have h₁ := lintegral_exp_sq_le_two_of_le hX.aestronglyMeasurable hb h
  simp only [Real.norm_eq_abs, sq_abs] at h₁
  let θ := t * b ^ 2
  have hθ : 0 ≤ θ := by positivity
  let f (ω : Ω) := ENNReal.ofReal (Real.exp (X ω ^ 2 / b ^ 2))
  have hf : Measurable f := ((hX.pow_const 2).div_const _).exp.ennreal_ofReal
  have e (ω : Ω) : ENNReal.ofReal (Real.exp (t * X ω ^ 2)) = f ω ^ θ := by
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    dsimp only [θ]
    field_simp
  simp only [e]
  rcases hθ.eq_or_lt with h0 | h0
  · simp [← h0, show t * b ^ 2 = 0 from h0.symm]
  have h₂ := eLpNorm'_le_eLpNorm'_of_exponent_le h0 htb μ hf.aestronglyMeasurable
  simp only [eLpNorm', enorm_eq_self, ENNReal.rpow_one, div_one, one_div] at h₂
  have h₃ := (ENNReal.rpow_inv_le_iff h0).1 (h₂.trans h₁)
  refine h₃.trans ?_
  rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two,
    Real.rpow_def_of_pos zero_lt_two]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_of_le_one_left hθ ?_))
  linarith only [Real.log_two_lt_d9]

/-- The exponential moments of `∑_r Π_r` over a finite set of scales, for any exponent `s > 0` in
`Π_r` and any charge at most a small multiple of `γ⁻¹`. -/
theorem exists_piLinear_exp_moment_le (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (x : Vec d) (I : Finset ℤ) (t : ℝ), 0 ≤ t →
      C * t * M.gamma ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, (countPsiS s M.gamma ∅ ω x r).toReal))
        ∂M.P.toMeasure ≤ ENNReal.ofReal (Real.exp (C * t * M.gamma * I.card)) := by
  obtain ⟨C₀, hC₀, hζ⟩ := exists_subGaussian_countZeta d
  let ρ : ℝ := 3 ^ (-s)
  have hρ : 0 < ρ := by positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  let h (j : ℤ) : ℝ := ρ ^ j.natAbs * (1 + j.natAbs)
  have h₀ (n : ℤ) : 0 ≤ h n := by positivity
  have hsum : Summable h := summable_natAbs_weight hρ hρ₁
  let G : ℝ := 1 + ∑' n, h n
  have hG : 1 ≤ G := le_add_of_nonneg_right (tsum_nonneg h₀)
  have hG0 := zero_lt_one.trans_le hG
  let K := (C₀ * G) ^ 2
  have hK : 0 < K := by positivity
  refine ⟨K + 1, by linarith only [hK], fun M x I t ht htC ↦ ?_⟩
  have hγ := M.shellPrefix.gamma_pos
  have htK : t * M.gamma * K ≤ 1 := by
    have : 0 ≤ t * M.gamma := by positivity
    linarith only [htC, this]
  let ζ (r k : ℤ) (ω : ℤ → ShellField d) := (countZeta M.gamma ∅ ω x r k).toReal
  let c (r k : ℤ) : ℝ := ρ ^ (r - k).natAbs
  have hc (r k : ℤ) : 0 ≤ c r k := by positivity
  have hcc (r k : ℤ) : (3 : ℝ) ^ (-(2 * s * |(r : ℝ) - k|)) = c r k ^ 2 := by
    dsimp only [c, ρ]
    rw [← pow_mul, ← Real.rpow_mul_natCast zero_le_three]
    congr 1
    push_cast
    rw [Nat.cast_natAbs]
    push_cast
    ring
  let V (k : ℤ) (ω : ℤ → ShellField d) := ∑ r ∈ I, c r k * ζ r k ω
  have hζm (r k : ℤ) : Measurable (ζ r k) := (measurable_countZeta M.gamma ∅ x r k).ennreal_toReal
  have hVm (k : ℤ) : Measurable (V k) :=
    Finset.measurable_fun_sum _ fun r _ ↦ (hζm r k).const_mul _
  let β (k : ℤ) := ∑ r ∈ I, h (r - k)
  have hβ₀ (k : ℤ) : 0 ≤ β k := Finset.sum_nonneg fun r _ ↦ h₀ _
  have hβG (k : ℤ) : β k ≤ G := (sum_shift_le h₀ hsum I (f := fun r ↦ r - k)
    (sub_left_injective)).trans (le_add_of_nonneg_left zero_le_one)
  have hβs (A : Finset ℤ) : ∑ k ∈ A, β k ≤ G * I.card := by
    dsimp only [β]
    rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun r _ ↦ (sum_shift_le h₀ hsum A (f := fun k ↦ r - k)
      (sub_right_injective)).trans (le_add_of_nonneg_left zero_le_one)
  have hVψ (k : ℤ) : psi2Norm (V k) M.P.toMeasure ≤ ENNReal.ofReal (C₀ * β k) := by
    refine (psi2Norm_sum_le I fun r _ ↦ ((hζm r k).const_mul _).aestronglyMeasurable).trans ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg hC₀.le (h₀ _)]
    refine Finset.sum_le_sum fun r _ ↦ (psi2Norm_const_smul (c r k) (ζ r k)).trans_le ?_
    refine (mul_le_mul_right (hζ M x r k) _).trans ?_
    rw [abs_of_nonneg (hc r k), ← ENNReal.ofReal_mul (hc r k)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : ((1 + |r - k| : ℤ) : ℝ) = 1 + ((r - k).natAbs : ℝ) := by
      rw [Nat.cast_natAbs]
      push_cast
      rfl
    have h₂ : √((1 + |r - k| : ℤ) : ℝ) ≤ 1 + ((r - k).natAbs : ℝ) := by
      rw [h₁]
      exact Real.sqrt_le_self_iff.2 (.inr (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    calc _ ≤ c r k * (C₀ * (1 + ((r - k).natAbs : ℝ))) := by gcongr
      _ = _ := by dsimp only [h, c]; ring
  have hind : iIndepFun V M.P.toMeasure := (iIndepFun_countZeta_columns M M.gamma ∅ x).comp
    (fun k f ↦ ∑ r ∈ I, c r k * (f r).toReal) fun k ↦
      Finset.measurable_fun_sum _ fun r _ ↦ (measurable_pi_apply r).ennreal_toReal.const_mul _
  have hfin (A : Finset ℤ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ k ∈ A, M.gamma * V k ω ^ 2))
      ∂M.P.toMeasure ≤ ENNReal.ofReal (Real.exp ((K + 1) * t * M.gamma * I.card)) := by
    have e (ω : ℤ → ShellField d) : ENNReal.ofReal (Real.exp (t * ∑ k ∈ A, M.gamma * V k ω ^ 2)) =
        ∏ k ∈ A, ENNReal.ofReal (Real.exp (t * M.gamma * V k ω ^ 2)) := by
      rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      simp only [mul_assoc]
    simp only [e]
    have hmk (k : ℤ) : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (t * M.gamma * y ^ 2)) :=
      ((measurable_id.pow_const 2).const_mul _).exp.ennreal_ofReal
    refine (lintegral_prod_eq_prod_lintegral_of_indepFun A _ (hind.comp _ hmk)
      fun k ↦ (hmk k).comp (hVm k)).trans_le ?_

    have hone (k : ℤ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * M.gamma * V k ω ^ 2)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (t * M.gamma * (C₀ ^ 2 * G * β k))) := by
      rcases (hβ₀ k).eq_or_lt with h0 | h0
      · have h₁ := hVψ k
        rw [← h0, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
          psi2Norm_eq_zero_iff (hVm k).aestronglyMeasurable] at h₁
        rw [lintegral_congr_ae (h₁.mono fun ω hω ↦ by rw [hω])]
        simp [← h0]
      · have hbK : (C₀ * β k) ^ 2 ≤ K :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hβG k) hC₀.le) 2
        refine (lintegral_exp_sq_le (hVm k) (by positivity) (by positivity)
          ((mul_le_mul_of_nonneg_left hbK (by positivity)).trans htK) (hVψ k)).trans
            (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_right (hβG k) (hβ₀ k)
        have := mul_le_mul_of_nonneg_left this (sq_nonneg C₀)
        linarith only [this]
    refine (Finset.prod_le_prod fun k _ ↦ hone k).trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (hβs A) (show 0 ≤ t * M.gamma * (C₀ ^ 2 * G) by positivity)
    have h₂ : 0 ≤ t * M.gamma * I.card := by positivity
    calc _ ≤ t * M.gamma * (C₀ ^ 2 * G) * (G * I.card) := by linarith only [h₁]
      _ = K * (t * M.gamma * I.card) := by dsimp only [K]; ring
      _ ≤ _ := by linarith only [h₂]
  let S (N : ℕ) := Finset.Icc (-(N : ℤ)) N
  have hS : Tendsto S atTop atTop := tendsto_atTop_finset_of_monotone
      (fun _ _ h ↦ Finset.Icc_subset_Icc (by lia) (by lia))
      fun k ↦ ⟨k.natAbs, Finset.mem_Icc.2 ⟨by lia, by lia⟩⟩
  refine le_trans (lintegral_mono fun ω ↦ ?_)
    ((lintegral_liminf_le fun N ↦ ((Finset.measurable_fun_sum (S N) fun k _ ↦
      ((hVm k).pow_const 2).const_mul M.gamma).const_mul t).exp.ennreal_ofReal).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall (f := atTop) fun N ↦ hfin (S N))))
  let Q₀ : ℝ := ∑ r ∈ I, (countPsiS s M.gamma ∅ ω x r).toReal
  let T (k : ℤ) : ℝ≥0∞ := ENNReal.ofReal (M.gamma * V k ω ^ 2)
  have hQT : ENNReal.ofReal Q₀ ≤ ∑' k, T k := by
    calc ENNReal.ofReal Q₀ ≤ ∑ r ∈ I, countPsiS s M.gamma ∅ ω x r := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
          exact Finset.sum_le_sum fun _ _ ↦ ENNReal.ofReal_toReal_le
      _ = ∑' k : ℤ, ∑ r ∈ I, ENNReal.ofReal M.gamma * (ENNReal.ofReal ((3 : ℝ) ^
            (-(2 * s * |(r : ℝ) - k|))) * countZeta M.gamma ∅ ω x r k ^ 2) := by
          rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
          simp only [countPsiS, ENNReal.tsum_mul_left]
      _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun k ↦ ?_
          have e (r : ℤ) : ENNReal.ofReal M.gamma * (ENNReal.ofReal ((3 : ℝ) ^
              (-(2 * s * |(r : ℝ) - k|))) * countZeta M.gamma ∅ ω x r k ^ 2) =
              ENNReal.ofReal (M.gamma * (c r k * ζ r k ω) ^ 2) := by
            rw [hcc, mul_pow, ENNReal.ofReal_mul hγ.le, ENNReal.ofReal_mul (sq_nonneg _),
              ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (countZeta_lt_top M.gamma ∅ ω x r k).ne]
          simp only [e]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg hγ.le (sq_nonneg _),
            ← Finset.mul_sum]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Finset.sum_sq_le_sq_sum_of_nonneg fun r _ ↦
              mul_nonneg (hc r k) ENNReal.toReal_nonneg) hγ.le)
  have hQ0 : 0 ≤ Q₀ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hlim : Tendsto (fun N ↦ (min (ENNReal.ofReal Q₀) (∑ k ∈ S N, T k)).toReal) atTop (𝓝 Q₀) := by
    have h₁ : Tendsto (fun N ↦ min (ENNReal.ofReal Q₀) (∑ k ∈ S N, T k)) atTop
        (𝓝 (ENNReal.ofReal Q₀)) := by
      have h₂ := tendsto_const_nhds (x := ENNReal.ofReal Q₀).min
        ((ENNReal.summable (f := T)).hasSum.comp hS)
      rwa [min_eq_left hQT] at h₂
    have h₃ := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h₁
    rwa [ENNReal.toReal_ofReal hQ0] at h₃
  refine (ENNReal.tendsto_ofReal (hlim.const_mul t).rexp).liminf_eq.symm.trans_le
    (liminf_le_liminf (.of_forall fun N ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ ht))))
  have h₄ : ∑ k ∈ S N, T k = ENNReal.ofReal (∑ k ∈ S N, M.gamma * V k ω ^ 2) :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg hγ.le (sq_nonneg _)).symm
  refine ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hγ.le (sq_nonneg _)) ((min_le_right _ _).trans h₄.le)

end QuenchedIntermittency.OrderMoment
