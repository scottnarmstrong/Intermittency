module

public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.sepM
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.ae_energyLimit_eq_zero
import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
import MatrixChaos.Frozen.exists_isEnergyLimit
import MatrixChaos.Frozen.integral_funPairing_sepM_sq_le
import MatrixChaos.Frozen.tendsto_condExp_funPairing_sq
import MatrixChaos.Noise.Var.FunPairing
import MatrixChaos.Noise.Zero.Chebyshev
import MatrixChaos.Noise.Zero.Energy
import Mathlib.MeasureTheory.Measure.Prod

/-! Proof of `MatrixChaos.tendstoInMeasure_sepM`: Theorem 4.6(ii), 10:58–59 (step 6). Bounded `Φ`
are treated first (conditional Chebyshev and `𝓜_∞ = 0`); `f ∈ L²` follows from its truncations and
the uniform second-moment bound, so no continuous approximation is needed. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.6(ii): if `γ ≥ d(d + 2)/2`, then `ρ_t⁻¹ M_t(f) → 0` in probability (entrywise) for
every `f ∈ L²(ℝ^d)` with compact support, `M_t(f) = ∫ f E_t dx`. -/
theorem tendstoInMeasure_sepM (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {β : ℝ} (hγ : d * (d + 2) / 2 ≤ β ^ 2)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf2 : MemLp f 2)
    (hfs : HasCompactSupport f) (i j : Fin d) :
    TendstoInMeasure P (fun (t : ℝ≥0) ω => (noiseRho d (β ^ 2) t)⁻¹ * sepM E' t f ω i j) atTop
      0 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hγd : (d : ℝ) < β ^ 2 := by nlinarith
  have hβ : β ≠ 0 := by
    rintro rfl
    nlinarith
  have hk1 := MatrixChaos.SatisfiesK2.satisfiesK1 hd hk₀
  have hk0 := MatrixChaos.SatisfiesK2.apply_zero hd hk₀
  -- the version of `E` which is continuous in `t`, and the vanishing energy limit
  obtain ⟨V, hV⟩ := MatrixChaos.exists_isContJointVersion_sepChaos hd (σS2 := 1 / 2)
    (σΩ2 := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hk1 hk0 hX β
  obtain ⟨ν, dens, hν⟩ := MatrixChaos.exists_isEnergyLimit hd (σS2 := 1 / 2) (σΩ2 := 1 / 2)
    (by norm_num) (by norm_num) hk₀ hX hβ
  have haE : 2 * (d : ℝ) ≤ energyExponent d (1 / 2) β := by
    have h : energyExponent d (1 / 2) β = 4 * β ^ 2 / (d + 2) := by
      rw [energyExponent, tensorB]
      ring
    rw [h, le_div_iff₀ (by positivity)]
    linarith
  have hν0 := MatrixChaos.ae_energyLimit_eq_zero hd (σS2 := 1 / 2) (σΩ2 := 1 / 2)
    (by norm_num) (by norm_num) hk₀ hX hβ haE hν
  have hρ (t : ℝ≥0) : noiseRho d (β ^ 2) t = Real.exp ((β ^ 2 - d) * t / 2) := by
    rw [noiseRho, ite_eq_right hγd.ne']
  have hρ0 : Tendsto (fun t : ℝ≥0 => (noiseRho d (β ^ 2) t)⁻¹) atTop (𝓝 0) := by
    simp only [hρ]
    refine (Real.tendsto_exp_atTop.comp ?_).inv_tendsto_atTop
    exact ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop (sub_pos.2 hγd)).atTop_div_const
      two_pos
  -- a measurable version of `f` which vanishes outside a ball
  obtain ⟨R, hR⟩ := hfs.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  set f' := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator
    (hf2.aestronglyMeasurable.mk f) with hf'
  have hf'm : Measurable f' :=
    hf2.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator measurableSet_ball
  have hff' : f =ᵐ[volume] f' := by
    filter_upwards [hf2.aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases hxR : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
    · rw [hf', Set.indicator_of_mem hxR, hx]
    · rw [hf', Set.indicator_of_notMem hxR]
      exact image_eq_zero_of_notMem_tsupport fun h => hxR (hR h)
  have hf'2 : MemLp f' 2 := hf2.ae_eq hff'
  -- the test fields `h e_i ⊗ e_j`
  set Φ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun h x => h x • Matrix.single i j 1 with hΦ
  have hΦnorm (h : EuclideanSpace ℝ (Fin d) → ℝ) (x) : frobNorm (Φ h x) = |h x| := by
    have h1 : frobNorm (Matrix.single i j (1 : ℝ)) = 1 := by
      rw [frobNorm, frob_eq_sum_entries]
      simp [Matrix.single_apply, ite_and]
    rw [hΦ, frobNorm_smul_eq, h1, mul_one]
  have hΦm (h : EuclideanSpace ℝ (Fin d) → ℝ) (hm : Measurable h) : Measurable (Φ h) :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => hm.mul_const _
  have hΦ2 (h : EuclideanSpace ℝ (Fin d) → ℝ) (h2 : MemLp h 2) (a b : Fin d) :
      MemLp (fun x => Φ h x a b) 2 :=
    h2.mul_const (Matrix.single i j (1 : ℝ) a b)
  have hΦs (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (hs : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, h x = 0) :
      ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Φ h x = 0 := fun x hx => by
    simp [hΦ, hs x hx]
  have hL2 (h : EuclideanSpace ℝ (Fin d) → ℝ) (hm : Measurable h) (h2 : MemLp h 2)
      (hs : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, h x = 0) (t : ℝ≥0) :=
    Noise.noiseVar_funPairing hd hk₀ hV.2.2 t (Φ := Φ h)
      (fun a b => show Measurable fun x => h x * Matrix.single i j (1 : ℝ) a b from hm.mul_const _)
      (hΦ2 h h2) (hΦs h hs)
  -- bounded `h`: conditional Chebyshev
  have hbdd (h : EuclideanSpace ℝ (Fin d) → ℝ) (hm : Measurable h) (h2 : MemLp h 2)
      (hs : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, h x = 0) (C : ℝ)
      (hC : ∀ x, |h x| ≤ C) :
      TendstoInMeasure P (fun (t : ℝ≥0) ω =>
        (noiseRho d (β ^ 2) t)⁻¹ * funPairing (Φ h) (V t ω)) atTop 0 := by
    have hb : ∀ x, frobNorm (Φ h x) ≤ C := fun x => (hΦnorm h x).trans_le (hC x)
    have henergy := Noise.noiseZero_tendsto_integral_energyDensity hd (by norm_num) (by norm_num)
      hk1 hk0 hV hν hν0 hb (hΦs h hs)
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro δ hδ
    refine tendsto_of_seq_tendsto fun τ hτ => ?_
    refine tendstoInMeasure_iff_measureReal_norm.1
      (Noise.noiseZero_tendstoInMeasure (P := P)
        (m := fun s : ℕ => augmentedFiltration P X
          (fun t => measurable_pi_iff.2 (hX.measurable t)) s)
        (fun s => (augmentedFiltration P X _).le _)
        (Z := fun n ω => funPairing (Φ h) (V (τ n) ω))
        (W := fun s ω => funPairing (Φ h) (V s ω))
        (V := fun s ω => noiseConst d (β ^ 2) k₀ / d *
          ∫ x, frob ((Φ h x)ᵀ * Φ h x) (energyDensity (1 / 2) (1 / 2) β V s ω x))
        (r := fun n => (noiseRho d (β ^ 2) (τ n))⁻¹) (hρ0.comp hτ)
        (fun n => (hL2 h hm h2 hs (τ n)).2.1) (fun s => (hL2 h hm h2 hs s).2.1)
        (fun s => MatrixChaos.tendsto_condExp_funPairing_sq hd hk₀ hrad hγd.le hX hV.2.2
          (hΦm h hm) ⟨C, hb⟩ (hΦs h hs) s hτ)
        (by
          filter_upwards [henergy] with ω hω
          simpa using hω.const_mul (noiseConst d (β ^ 2) k₀ / d))) δ hδ
  -- `h = f'`: truncation and the uniform second-moment bound
  have hf's : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, f' x = 0 := fun x hx =>
    Set.indicator_of_notMem hx _
  have hmain : TendstoInMeasure P (fun (t : ℝ≥0) ω =>
      (noiseRho d (β ^ 2) t)⁻¹ * funPairing (Φ f') (V t ω)) atTop 0 := by
    obtain ⟨C, hC⟩ := MatrixChaos.integral_funPairing_sepM_sq_le hd k₀ hγd.le
    set K := C * (1 + (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal)
    set g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun N => {x | |f' x| ≤ N}.indicator f' with hg
    have hset (N : ℕ) : MeasurableSet {x | |f' x| ≤ (N : ℝ)} :=
      measurableSet_le hf'm.norm measurable_const
    have hgm (N : ℕ) : Measurable (g N) := hf'm.indicator (hset N)
    have hg2 (N : ℕ) : MemLp (g N) 2 := hf'2.indicator (hset N)
    have hgs (N : ℕ) : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, g N x = 0 :=
      fun x hx => by simp [hg, hf's x hx]
    have hgb (N : ℕ) (x) : |g N x| ≤ N := by
      by_cases hx : |f' x| ≤ N
      · simpa [hg, Set.indicator_of_mem (s := {x | |f' x| ≤ (N : ℝ)}) hx] using hx
      · simp [hg, Set.indicator_of_notMem (s := {x | |f' x| ≤ (N : ℝ)}) hx]
    set e : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N => f' - g N
    have hem (N : ℕ) : Measurable (e N) := hf'm.sub (hgm N)
    have he2 (N : ℕ) : MemLp (e N) 2 := hf'2.sub (hg2 N)
    have hes (N : ℕ) : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, e N x = 0 :=
      fun x hx => by simp [e, hf's x hx, hgs N x hx]
    have htail : Tendsto (fun N => ∫ x, e N x ^ 2) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (μ := volume) (fun x => f' x ^ 2)
        (F := fun N x => e N x ^ 2) (f := fun _ => 0)
        (fun N => ((hem N).pow_const 2).aestronglyMeasurable) hf'2.integrable_sq
        (fun N => .of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : |f' x| ≤ N
          · simp [e, hg, Set.indicator_of_mem (s := {x | |f' x| ≤ (N : ℝ)}) hx, sq_nonneg]
          · simp [e, hg, Set.indicator_of_notMem (s := {x | |f' x| ≤ (N : ℝ)}) hx])
        (.of_forall fun x => tendsto_const_nhds.congr' (by
          filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |f' x|] with N hN
          simp [e, hg, Set.indicator_of_mem (s := {x | |f' x| ≤ (N : ℝ)}) hN]))
      simpa using h
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro δ hδ
    simp only [Pi.zero_apply, sub_zero]
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun t => ha.trans_le measureReal_nonneg,
      fun ε hε => ?_⟩
    have hsmall : Tendsto (fun N => K * (∫ x, e N x ^ 2) / (δ / 2) ^ 2) atTop (𝓝 0) := by
      simpa using (htail.const_mul K).div_const ((δ / 2) ^ 2)
    obtain ⟨N, hN⟩ := (hsmall.eventually_lt_const (half_pos hε)).exists
    have hgN := tendstoInMeasure_iff_measureReal_norm.1
      (hbdd (g N) (hgm N) (hg2 N) (hgs N) N (hgb N)) (δ / 2) (half_pos hδ)
    simp only [Pi.zero_apply, sub_zero] at hgN
    filter_upwards [hgN.eventually_lt_const (half_pos hε), eventually_ge_atTop 1] with t ht ht1
    set r := (noiseRho d (β ^ 2) t)⁻¹ with hr
    -- the tail term
    have htailt : P.real {ω | δ / 2 ≤ ‖r * funPairing (Φ (e N)) (V t ω)‖} < ε / 2 := by
      obtain ⟨hi, hle⟩ := hC φ hk₀ hrad β rfl P X hX V hV.2.2 (Φ (e N)) 0 R (hΦm _ (hem N))
        (by simpa only [hΦnorm, ← Real.norm_eq_abs] using (he2 N).norm)
        (hΦs _ (hes N)) t ht1
      simp only [hΦnorm, sq_abs] at hle
      have hρpos : 0 < noiseRho d (β ^ 2) t := by
        rw [hρ]
        exact Real.exp_pos _
      have hsq : ∫ ω, (r * funPairing (Φ (e N)) (V t ω)) ^ 2 ∂P ≤ K * ∫ x, e N x ^ 2 := by
        simp only [mul_pow]
        rw [integral_const_mul, hr, inv_pow, inv_mul_le_iff₀ (pow_pos hρpos 2)]
        exact hle.trans_eq (by simp only [K]; ring)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
        (f := fun ω => (r * funPairing (Φ (e N)) (V t ω)) ^ 2)
        (.of_forall fun ω => sq_nonneg _)
        (by simpa only [mul_pow] using hi.const_mul (r ^ 2)) ((δ / 2) ^ 2)
      have hsub : {ω | δ / 2 ≤ ‖r * funPairing (Φ (e N)) (V t ω)‖} ⊆
          {ω | (δ / 2) ^ 2 ≤ (r * funPairing (Φ (e N)) (V t ω)) ^ 2} := fun ω hω => by
        have h := pow_le_pow_left₀ (half_pos hδ).le hω 2
        rwa [Real.norm_eq_abs, sq_abs] at h
      refine lt_of_le_of_lt ?_ hN
      rw [le_div_iff₀' (pow_pos (half_pos hδ) 2)]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans
        (hmarkov.trans hsq)
    -- splitting `f' = g_N + e_N`
    have hsplit : ∀ᵐ ω ∂P, funPairing (Φ f') (V t ω) =
        funPairing (Φ (g N)) (V t ω) + funPairing (Φ (e N)) (V t ω) := by
      filter_upwards [(hL2 _ (hgm N) (hg2 N) (hgs N) t).1, (hL2 _ (hem N) (he2 N) (hes N) t).1]
        with ω h1 h2
      rw [funPairing, funPairing, funPairing, ← integral_add h1 h2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [frob_eq_sum_entries, ← Finset.sum_add_distrib, ← add_mul, hΦ, e,
        Matrix.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel]
    have hsub : {ω | δ ≤ ‖r * funPairing (Φ f') (V t ω)‖} ≤ᵐ[P]
        ({ω | δ / 2 ≤ ‖r * funPairing (Φ (g N)) (V t ω)‖} ∪
          {ω | δ / 2 ≤ ‖r * funPairing (Φ (e N)) (V t ω)‖} : Set Ω) := by
      filter_upwards [hsplit] with ω hω
      intro (h : δ ≤ ‖r * funPairing (Φ f') (V t ω)‖)
      change δ / 2 ≤ ‖r * funPairing (Φ (g N)) (V t ω)‖ ∨
        δ / 2 ≤ ‖r * funPairing (Φ (e N)) (V t ω)‖
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      rw [hω, mul_add] at h
      linarith [norm_add_le (r * funPairing (Φ (g N)) (V t ω))
        (r * funPairing (Φ (e N)) (V t ω)), hc.1, hc.2]
    have hmono : P.real {ω | δ ≤ ‖r * funPairing (Φ f') (V t ω)‖} ≤
        P.real ({ω | δ / 2 ≤ ‖r * funPairing (Φ (g N)) (V t ω)‖} ∪
          {ω | δ / 2 ≤ ‖r * funPairing (Φ (e N)) (V t ω)‖}) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    linarith [hmono.trans (measureReal_union_le _ _)]
  -- back to `sepM E' t f`
  refine hmain.congr_left fun t => ?_
  have hm : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin d) | V t p.1 p.2 i j = E' t p.1 p.2 i j} :=
    measurableSet_eq_fun
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hV.2.2.1 t)))
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hE'.1 t)))
  have hae : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, V t ω x i j = E' t ω x i j := by
    refine (Measure.ae_ae_comm (μ := P) (ν := volume) hm).2 (.of_forall fun x => ?_)
    filter_upwards [hV.2.2.2 t x, hE'.2 t x] with ω h1 h2
    rw [h1, h2]
  filter_upwards [hae] with ω hω
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hω, hff'] with x h1 h2
  simp [frob_eq_sum_entries, hΦ, Matrix.single_apply, ite_and, h1, h2]

end MatrixChaos.Provider
