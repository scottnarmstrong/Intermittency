module

public import MatrixChaos.Comparisons.CRVTwoPoint.Model
public import MatrixChaos.Comparisons.CRVTwoPoint.Psi
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Comparisons.CRVTwoPoint.ShiftedH
import MatrixChaos.Comparisons.CRVTwoPoint.Tilt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # Limit and uniform bound of the two-point function

`crvTwoPoint d θ s k → crvPsi d θ k` as `s → ∞` for fixed `k`, and
`crvTwoPoint d θ s k ≤ C e^{|k|}` for `s ≥ 1` and `|k| ≤ s`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos.Comparisons

variable {d : ℕ} {θ : ℝ}

private abbrev MatPair (d : ℕ) := Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ

/-- The rescaled integrand of the two-point function, on the product of two spheres and the
model. -/
private noncomputable def twoInt (θ s k : ℝ) (q : ((Fin d → ℝ) × (Fin d → ℝ)) × MatPair d) : ℝ :=
  Real.exp (k * ((1 + θ) * (q.1.1 ⬝ᵥ q.1.2) ^ 2 - θ)) *
    (((s ^ (((d : ℝ) - 1) / 2))⁻¹ * (s ^ (((d : ℝ) - 1) / 2))⁻¹) *
      (crvH ((crvCoupling s k q.2).1 + s • crvA θ q.1.1 + k • crvA θ q.1.2) *
        crvH ((crvCoupling s k q.2).2 + k • crvA θ q.1.1 + s • crvA θ q.1.2)).trace)

/-- The rescaled integrand of the one-point function. -/
private noncomputable def oneInt (θ s : ℝ) (q : (Fin d → ℝ) × MatPair d) : ℝ :=
  (s ^ (((d : ℝ) - 1) / 2))⁻¹ * (crvH ((crvCoupling s s q.2).1 + s • crvA θ q.1)).trace

private theorem continuous_crvA (θ : ℝ) : Continuous (crvA (d := d) θ) := by
  unfold crvA
  have h1 : Continuous fun u : Fin d → ℝ => vecMulVec u u :=
    continuous_id.matrix_vecMulVec continuous_id
  have h2 : Continuous fun u : Fin d → ℝ => (θ * (u ⬝ᵥ u)) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    (continuous_crvDot.const_mul θ).smul continuous_const
  exact (h1.const_smul (1 + θ)).sub h2

private theorem continuous_crvCoupling (s k : ℝ) : Continuous (crvCoupling (d := d) s k) := by
  unfold crvCoupling; fun_prop

private theorem measurable_twoInt (s k : ℝ) : Measurable (twoInt (d := d) θ s k) := by
  have hsec := crv_secondCountable_matrix (d := d)
  have hA := continuous_crvA (d := d) θ
  have hc := continuous_crvCoupling (d := d) s k
  have h1 : Continuous fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × MatPair d =>
      Real.exp (k * ((1 + θ) * (q.1.1 ⬝ᵥ q.1.2) ^ 2 - θ)) := by
    have : Continuous fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × MatPair d => q.1.1 ⬝ᵥ q.1.2 :=
      Continuous.dotProduct (by fun_prop) (by fun_prop)
    fun_prop
  have h2 : Continuous fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × MatPair d =>
      (crvCoupling s k q.2).1 + s • crvA θ q.1.1 + k • crvA θ q.1.2 := by fun_prop
  have h3 : Continuous fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × MatPair d =>
      (crvCoupling s k q.2).2 + k • crvA θ q.1.1 + s • crvA θ q.1.2 := by fun_prop
  exact h1.measurable.mul
    ((measurable_crvH_trace_mul.comp (h2.measurable.prodMk h3.measurable)).const_mul _)

private theorem measurable_oneInt (s : ℝ) : Measurable (oneInt (d := d) θ s) := by
  have hsec := crv_secondCountable_matrix (d := d)
  have hA := continuous_crvA (d := d) θ
  have hc := continuous_crvCoupling (d := d) s s
  have h2 : Continuous fun q : (Fin d → ℝ) × MatPair d =>
      (crvCoupling s s q.2).1 + s • crvA θ q.1 := by fun_prop
  exact (measurable_crvH_trace.comp h2.measurable).const_mul _

/-- The exponent of the two-point function is at most one in absolute value. -/
private theorem abs_crvKernel_le (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1)))
    {u v : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    |(1 + θ) * (u ⬝ᵥ v) ^ 2 - θ| ≤ 1 := by
  have h2 : (2 : ℝ) ≤ d := mod_cast hd
  have h1 : θ ≤ 1 := hθ.2.trans ((div_le_one (by linarith)).2 (by linarith))
  have h3 := crvDot_sq_le hu hv
  have h4 := sq_nonneg (u ⬝ᵥ v)
  have h5 : 0 < 1 + θ := by linarith [hθ.1]
  have h6 := mul_le_mul_of_nonneg_left h3 h5.le
  have h7 := mul_nonneg h5.le h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem exp_kernel_le (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1)))
    {u v : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (k : ℝ) :
    Real.exp (k * ((1 + θ) * (u ⬝ᵥ v) ^ 2 - θ)) ≤ Real.exp |k| := by
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_crvKernel_le hd hθ hu hv)

private noncomputable abbrev twoMeas (d : ℕ) (θ : ℝ) :
    Measure (((Fin d → ℝ) × (Fin d → ℝ)) × MatPair d) :=
  ((crvSphere d).prod (crvSphere d)).prod (crvModel d θ)

private noncomputable abbrev oneMeas (d : ℕ) (θ : ℝ) : Measure ((Fin d → ℝ) × MatPair d) :=
  (crvSphere d).prod (crvModel d θ)

private theorem ae_twoMeas (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∀ᵐ q ∂twoMeas d θ, q.1.1 ⬝ᵥ q.1.1 = 1 ∧ q.1.2 ⬝ᵥ q.1.2 = 1 ∧
      q.2.1ᵀ = q.2.1 ∧ q.2.2ᵀ = q.2.2 := by
  have h := ae_crvSphere (d := d) (by omega)
  have h1 : ∀ᵐ p ∂(crvSphere d).prod (crvSphere d), p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with p h2 h3
    exact ⟨h2, h3⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae (ae_symm_crvModel hd hθ)] with q h2 h3
  exact ⟨h2.1, h2.2, h3.1, h3.2⟩

private theorem ae_oneMeas (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∀ᵐ q ∂oneMeas d θ, q.1 ⬝ᵥ q.1 = 1 ∧ q.2.1ᵀ = q.2.1 ∧ q.2.2ᵀ = q.2.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_crvSphere (d := d) (by omega)),
    Measure.quasiMeasurePreserving_snd.ae (ae_symm_crvModel hd hθ)] with q h2 h3
  exact ⟨h2, h3⟩

private theorem coupling_symm (s k : ℝ) {z : MatPair d} (h1 : z.1ᵀ = z.1) (h2 : z.2ᵀ = z.2) :
    (crvCoupling s k z).1ᵀ = (crvCoupling s k z).1 ∧
      (crvCoupling s k z).2ᵀ = (crvCoupling s k z).2 := by
  constructor <;>
    simp only [crvCoupling, transpose_add, transpose_sub, transpose_smul, h1, h2]

private theorem sqrt_le_self {s : ℝ} (hs : 1 ≤ s) : √s ≤ s :=
  (Real.sqrt_le_sqrt (le_mul_of_one_le_left (by linarith) hs)).trans_eq
    (Real.sqrt_mul_self (by linarith))

/-- Uniform domination of the rescaled integrands. -/
private theorem exists_int_le (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∃ b : MatPair d → ℝ, Integrable b (crvModel d θ) ∧
      (∀ s k : ℝ, 1 ≤ s → |k| ≤ s →
        ∀ᵐ q ∂twoMeas d θ, ‖twoInt θ s k q‖ ≤ Real.exp |k| * b q.2) ∧
      ∀ s : ℝ, 1 ≤ s → ∀ᵐ q ∂oneMeas d θ, ‖oneInt θ s q‖ ≤ b q.2 := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, c, hC, hc, hH⟩ := exists_crvH_shift_le hd0 θ
  set A : ℝ := |1 + θ| + |θ| * √d with hA
  have hA0 : 0 ≤ A := by positivity
  -- entries of the two rescaled matrices
  let e (z : MatPair d) : ℝ := C * Real.exp (c * (frobNorm z.1 + frobNorm z.2 + A))
  have he (z : MatPair d) : 0 < e z := by positivity
  have hn (z : MatPair d) : 0 ≤ frobNorm z.1 + frobNorm z.2 :=
    add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  have hsh {s k : ℝ} (hs : 1 ≤ s) (hk : |k| ≤ s) {X : Matrix (Fin d) (Fin d) ℝ} {z : MatPair d}
      (hX : frobNorm X ≤ √s * (frobNorm z.1 + frobNorm z.2)) {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) :
      frobNorm (X + k • crvA θ v) ≤ s * (frobNorm z.1 + frobNorm z.2 + A) := by
    refine (frobNorm_add_le _ _).trans ?_
    rw [frobNorm_smul_eq, mul_add]
    exact add_le_add (hX.trans (mul_le_mul_of_nonneg_right (sqrt_le_self hs) (hn z)))
      (mul_le_mul hk (frobNorm_crvA_le θ hv) (frobNorm_nonneg _) (by linarith))
  refine ⟨fun z => d ^ 2 * (e z * e z) + d * e z, ?_, fun s k hs hk => ?_, fun s hs => ?_⟩
  · have h1 := (integrable_exp_crvModel hd hθ (2 * c)).const_mul
      (d ^ 2 * (C * C * Real.exp (2 * c * A)))
    have h2 := (integrable_exp_crvModel hd hθ c).const_mul (d * (C * Real.exp (c * A)))
    refine (h1.add h2).congr (Eventually.of_forall fun z => ?_)
    have e1 : Real.exp (2 * c * A) * Real.exp (2 * c * (frobNorm z.1 + frobNorm z.2)) =
        Real.exp (c * (frobNorm z.1 + frobNorm z.2 + A)) *
          Real.exp (c * (frobNorm z.1 + frobNorm z.2 + A)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (c * A) * Real.exp (c * (frobNorm z.1 + frobNorm z.2)) =
        Real.exp (c * (frobNorm z.1 + frobNorm z.2 + A)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Pi.add_apply, e]
    linear_combination (d ^ 2 * (C * C)) * e1 + d * C * e2
  · filter_upwards [ae_twoMeas hd hθ] with q hq
    obtain ⟨hu, hv, h1, h2⟩ := hq
    obtain ⟨s1, s2⟩ := coupling_symm s k h1 h2
    obtain ⟨n1, n2⟩ := frobNorm_crvCoupling_le hk q.2
    have b1 := hH s _ _ q.1.1 hs (add_nonneg (hn q.2) hA0) (crvAdd_transpose s1 k q.1.2)
      (hsh hs hk n1 hv) hu
    have b2 := hH s _ _ q.1.2 hs (add_nonneg (hn q.2) hA0) (crvAdd_transpose s2 k q.1.1)
      (hsh hs hk n2 hu) hv
    rw [add_right_comm] at b1
    have h3 := crv_abs_trace_mul_le
      (A := (s ^ (((d : ℝ) - 1) / 2))⁻¹ •
        crvH ((crvCoupling s k q.2).1 + s • crvA θ q.1.1 + k • crvA θ q.1.2))
      (B := (s ^ (((d : ℝ) - 1) / 2))⁻¹ •
        crvH ((crvCoupling s k q.2).2 + k • crvA θ q.1.1 + s • crvA θ q.1.2))
      (he q.2).le b1 b2
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc] at h3
    rw [twoInt, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine mul_le_mul (exp_kernel_le hd hθ hu hv k) (h3.trans ?_) (abs_nonneg _)
      (Real.exp_pos _).le
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg d) (he q.2).le)
  · filter_upwards [ae_oneMeas hd hθ] with q hq
    obtain ⟨hu, h1, h2⟩ := hq
    have hss : |s| ≤ s := (abs_of_nonneg (by linarith)).le
    have h3 := frobNorm_crvCoupling_le hss q.2
    have b1 := hH s _ _ q.1 hs (add_nonneg (hn q.2) hA0) (coupling_symm s s h1 h2).1
      ((h3.1.trans (mul_le_mul_of_nonneg_right (sqrt_le_self hs) (hn q.2))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA0) (by linarith))) hu
    have h4 := crv_abs_trace_le
      (A := (s ^ (((d : ℝ) - 1) / 2))⁻¹ • crvH ((crvCoupling s s q.2).1 + s • crvA θ q.1)) b1
    rw [trace_smul, smul_eq_mul] at h4
    exact h4.trans (le_add_of_nonneg_left
      (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)))

private theorem tendsto_ints (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ k : ℝ, Tendsto (fun s => ∫ q, twoInt θ s k q ∂twoMeas d θ) atTop
        (𝓝 (κ ^ 2 * (crvPsi d θ k / d ^ 2)))) ∧
      Tendsto (fun s => ∫ q, oneInt θ s q ∂oneMeas d θ) atTop (𝓝 κ) := by
  have hd0 : 0 < d := by omega
  have hd' : (d : ℝ) ≠ 0 := by positivity
  obtain ⟨κ, hκ, hlim⟩ := exists_tendsto_crvH_shift (θ := θ) hd0 hθ.1
  obtain ⟨b, hb, hb2, hb1⟩ := exists_int_le hd hθ
  refine ⟨κ, hκ, fun k => ?_, ?_⟩
  · have hval : κ ^ 2 * (crvPsi d θ k / d ^ 2) = ∫ q, κ ^ 2 * ((q.1.1 ⬝ᵥ q.1.2) ^ 2 *
        Real.exp (k * ((1 + θ) * (q.1.1 ⬝ᵥ q.1.2) ^ 2 - θ))) ∂twoMeas d θ := by
      have hc : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => (p.1 ⬝ᵥ p.2) ^ 2 *
          Real.exp (k * ((1 + θ) * (p.1 ⬝ᵥ p.2) ^ 2 - θ)) := by
        have : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 ⬝ᵥ p.2 :=
          Continuous.dotProduct continuous_fst continuous_snd
        fun_prop
      have hi : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (p.1 ⬝ᵥ p.2) ^ 2 *
          Real.exp (k * ((1 + θ) * (p.1 ⬝ᵥ p.2) ^ 2 - θ)))
          ((crvSphere d).prod (crvSphere d)) := by
        refine Integrable.of_bound hc.aestronglyMeasurable (Real.exp |k|) ?_
        have h := ae_crvSphere hd0
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
          Measure.quasiMeasurePreserving_snd.ae h] with p h1 h2
        rw [Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (Real.exp_pos _).le (crvDot_sq_le h1 h2)).trans
          (exp_kernel_le hd hθ h1 h2 k)
      have h1 := integral_fun_fst (μ := (crvSphere d).prod (crvSphere d)) (ν := crvModel d θ)
        (fun p => (p.1 ⬝ᵥ p.2) ^ 2 * Real.exp (k * ((1 + θ) * (p.1 ⬝ᵥ p.2) ^ 2 - θ)))
      rw [probReal_univ, one_smul] at h1
      rw [integral_const_mul, h1, integral_prod _ hi, crvPsi, mul_div_cancel_left₀ _
        (pow_ne_zero 2 hd')]
    rw [hval]
    refine tendsto_integral_filter_of_dominated_convergence (fun q => Real.exp |k| * b q.2)
      (Eventually.of_forall fun s => (measurable_twoInt s k).aestronglyMeasurable) ?_
      ((hb.comp_snd _).const_mul _) ?_
    · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop |k|] with s hs hk
      exact hb2 s k hs hk
    · filter_upwards [ae_twoMeas hd hθ] with q hq
      obtain ⟨hu, hv, h1, h2⟩ := hq
      have hB {X : ℝ → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ᶠ s in atTop, (X s)ᵀ = X s ∧
          frobNorm (X s) ≤ √s * (frobNorm q.2.1 + frobNorm q.2.2)) {v : Fin d → ℝ}
          (hv : v ⬝ᵥ v = 1) : ∀ᶠ s in atTop, (X s + k • crvA θ v)ᵀ = X s + k • crvA θ v ∧
          frobNorm (X s + k • crvA θ v) ≤
            √s * (frobNorm q.2.1 + frobNorm q.2.2 + |k| * (|1 + θ| + |θ| * √d)) := by
        filter_upwards [hX, eventually_ge_atTop 1] with s hs hs1
        refine ⟨crvAdd_transpose hs.1 k v, (frobNorm_add_le _ _).trans ?_⟩
        rw [frobNorm_smul_eq, mul_add]
        refine add_le_add hs.2 ((mul_le_mul_of_nonneg_left (frobNorm_crvA_le θ hv)
          (abs_nonneg k)).trans (le_mul_of_one_le_left (by positivity) ?_))
        exact Real.one_le_sqrt.2 hs1
      have hX1 : ∀ᶠ s in atTop, (crvCoupling s k q.2).1ᵀ = (crvCoupling s k q.2).1 ∧
          frobNorm (crvCoupling s k q.2).1 ≤ √s * (frobNorm q.2.1 + frobNorm q.2.2) := by
        filter_upwards [eventually_ge_atTop |k|] with s hs
        exact ⟨(coupling_symm s k h1 h2).1, (frobNorm_crvCoupling_le hs q.2).1⟩
      have hX2 : ∀ᶠ s in atTop, (crvCoupling s k q.2).2ᵀ = (crvCoupling s k q.2).2 ∧
          frobNorm (crvCoupling s k q.2).2 ≤ √s * (frobNorm q.2.1 + frobNorm q.2.2) := by
        filter_upwards [eventually_ge_atTop |k|] with s hs
        exact ⟨(coupling_symm s k h1 h2).2, (frobNorm_crvCoupling_le hs q.2).2⟩
      have l1 := hlim _ _ q.1.1 hu (hB hX1 hv)
      have l2 := hlim _ _ q.1.2 hv (hB hX2 hu)
      have l3 := (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => (l1 i j).mul (l2 j i)).const_mul
          (Real.exp (k * ((1 + θ) * (q.1.1 ⬝ᵥ q.1.2) ^ 2 - θ)))
      have hsum : ∑ i, ∑ j, κ * (q.1.1 i * q.1.1 j) * (κ * (q.1.2 j * q.1.2 i)) =
          κ ^ 2 * (q.1.1 ⬝ᵥ q.1.2) ^ 2 := by
        rw [sq (q.1.1 ⬝ᵥ q.1.2), dotProduct, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, mul_left_comm, mul_comm (Real.exp _)] at l3
      refine l3.congr fun s => ?_
      rw [twoInt, Matrix.trace]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diag_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_right_comm (crvCoupling s k q.2).1]
      ring
  · have hval : κ = ∫ _ : (Fin d → ℝ) × MatPair d, κ ∂oneMeas d θ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [show 𝓝 κ = 𝓝 (∫ _ : (Fin d → ℝ) × MatPair d, κ ∂oneMeas d θ) from congrArg 𝓝 hval]
    refine tendsto_integral_filter_of_dominated_convergence (fun q => b q.2)
      (Eventually.of_forall fun s => (measurable_oneInt s).aestronglyMeasurable) ?_
      (hb.comp_snd _) ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs
      exact hb1 s hs
    · filter_upwards [ae_oneMeas hd hθ] with q hq
      obtain ⟨hu, h1, h2⟩ := hq
      have hX : ∀ᶠ s in atTop, (crvCoupling s s q.2).1ᵀ = (crvCoupling s s q.2).1 ∧
          frobNorm (crvCoupling s s q.2).1 ≤ √s * (frobNorm q.2.1 + frobNorm q.2.2) := by
        filter_upwards [eventually_ge_atTop 0] with s hs
        exact ⟨(coupling_symm s s h1 h2).1, (frobNorm_crvCoupling_le (abs_of_nonneg hs).le q.2).1⟩
      have l1 := hlim _ _ q.1 hu hX
      have l3 := tendsto_finsetSum Finset.univ fun i _ => l1 i i
      have hsum : ∑ i, κ * (q.1 i * q.1 i) = κ := by
        rw [← Finset.mul_sum]
        exact (congrArg _ hu).trans (mul_one κ)
      rw [hsum] at l3
      refine l3.congr fun s => ?_
      rw [oneInt, Matrix.trace, Finset.mul_sum]
      rfl

/-- `crvTwoPoint` in terms of the rescaled integrals. -/
private theorem crvTwoPoint_eq (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1)))
    {s k : ℝ} (hs : 1 ≤ s) (hk : |k| ≤ s) :
    crvTwoPoint d θ s k = d ^ 2 * (∫ q, twoInt θ s k q ∂twoMeas d θ) /
      (∫ q, oneInt θ s q ∂oneMeas d θ) ^ 2 := by
  obtain ⟨b, hb, hb2, hb1⟩ := exists_int_le hd hθ
  have i2 : Integrable (twoInt θ s k) (twoMeas d θ) :=
    ((hb.comp_snd _).const_mul _).mono' (measurable_twoInt s k).aestronglyMeasurable
      (hb2 s k hs hk)
  have i1 : Integrable (oneInt θ s) (oneMeas d θ) :=
    (hb.comp_snd _).mono' (measurable_oneInt s).aestronglyMeasurable (hb1 s hs)
  have hr : 0 < s ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
  set r := s ^ (((d : ℝ) - 1) / 2) with hrd
  have e2 : ∫ q, twoInt θ s k q ∂twoMeas d θ = r⁻¹ * r⁻¹ *
      ∫ p, Real.exp (k * ((1 + θ) * (p.1 ⬝ᵥ p.2) ^ 2 - θ)) *
      ∫ z, (crvH ((crvCoupling s k z).1 + s • crvA θ p.1 + k • crvA θ p.2) *
        crvH ((crvCoupling s k z).2 + k • crvA θ p.1 + s • crvA θ p.2)).trace ∂crvModel d θ
      ∂(crvSphere d).prod (crvSphere d) := by
    rw [integral_prod _ i2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [twoInt, integral_const_mul]
    ring
  have e1 : ∫ q, oneInt θ s q ∂oneMeas d θ = r⁻¹ *
      ∫ u, ∫ z, (crvH ((crvCoupling s s z).1 + s • crvA θ u)).trace ∂crvModel d θ
        ∂crvSphere d := by
    rw [integral_prod _ i1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [oneInt, integral_const_mul, hrd]
  rw [crvTwoPoint, integral_crvModel_two hd hθ hk, integral_crvModel_one hd hθ (by linarith), e1, e2]
  have h3 : Real.exp s = Real.exp (s / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 := (Real.exp_pos (s / 2)).ne'
  have h5 : (d : ℝ) ≠ 0 := by positivity
  rw [h3, mul_pow, mul_pow, mul_pow, inv_pow]
  field_simp

/-- **Limit of the two-point function**: `F(s, k) → Ψ(k)` as `s → ∞` for fixed `k`. -/
theorem tendsto_crvTwoPoint (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) (k : ℝ) :
    Tendsto (fun s => crvTwoPoint d θ s k) atTop (𝓝 (crvPsi d θ k)) := by
  obtain ⟨κ, hκ, h2, h1⟩ := tendsto_ints hd hθ
  have h := ((h2 k).const_mul ((d : ℝ) ^ 2)).div (h1.pow 2) (pow_ne_zero 2 hκ.ne')
  have h5 : (d : ℝ) ≠ 0 := by positivity
  have e : (d : ℝ) ^ 2 * (κ ^ 2 * (crvPsi d θ k / d ^ 2)) / κ ^ 2 = crvPsi d θ k := by
    have := hκ.ne'
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop |k|] with s hs hk
  exact (crvTwoPoint_eq hd hθ hs hk).symm

/-- The rescaled one-point function is bounded below for `s ≥ 1`. -/
private theorem exists_le_one (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 1 ≤ s → c ≤ ∫ q, oneInt θ s q ∂oneMeas d θ := by
  obtain ⟨κ, hκ, -, h1⟩ := tendsto_ints hd hθ
  obtain ⟨b, hb, -, hb1⟩ := exists_int_le hd hθ
  obtain ⟨S, hS⟩ := eventually_atTop.1
    ((h1.eventually (lt_mem_nhds (half_lt_self hκ))).and (eventually_ge_atTop 1))
  have hS1 := (hS S le_rfl).2
  have hρ : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ d := mod_cast hd
    linarith
  have hr : 0 < S ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨min (κ / 2) (S ^ (((d : ℝ) - 1) / 2))⁻¹, lt_min (by positivity) (inv_pos.2 hr),
    fun s hs => ?_⟩
  rcases le_total S s with h | h
  · exact (min_le_left _ _).trans (hS s h).1.le
  · refine (min_le_right _ _).trans ?_
    have hc : ∫ _ : (Fin d → ℝ) × MatPair d, (S ^ (((d : ℝ) - 1) / 2))⁻¹ ∂oneMeas d θ =
        (S ^ (((d : ℝ) - 1) / 2))⁻¹ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hc]
    refine integral_mono_ae (integrable_const _) ((hb.comp_snd _).mono'
      (measurable_oneInt s).aestronglyMeasurable (hb1 s hs)) ?_
    filter_upwards [ae_oneMeas hd hθ] with q hq
    have h2 := one_le_trace_crvH (by omega)
      (crvAdd_transpose (θ := θ) (coupling_symm s s hq.2.1 hq.2.2).1 s q.1)
    have hrs : 0 < s ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
    have h3 : (S ^ (((d : ℝ) - 1) / 2))⁻¹ ≤ (s ^ (((d : ℝ) - 1) / 2))⁻¹ :=
      inv_anti₀ hrs (Real.rpow_le_rpow (by linarith) h hρ)
    exact h3.trans (le_mul_of_one_le_right (inv_pos.2 hrs).le h2)

/-- **Uniform bound of the two-point function**: `F(s, k) ≤ C e^{|k|}` for `s ≥ 1` and
`|k| ≤ s`, with `C` depending on `d` and `θ` only. -/
theorem exists_crvTwoPoint_le (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ s k : ℝ, 1 ≤ s → |k| ≤ s → crvTwoPoint d θ s k ≤ C * Real.exp |k| := by
  obtain ⟨c, hc, h1⟩ := exists_le_one hd hθ
  obtain ⟨b, hb, hb2, -⟩ := exists_int_le hd hθ
  refine ⟨d ^ 2 * (|∫ z, b z ∂crvModel d θ| + 1) / c ^ 2, by positivity, fun s k hs hk => ?_⟩
  have h2 : ∫ q, twoInt θ s k q ∂twoMeas d θ ≤
      Real.exp |k| * (|∫ z, b z ∂crvModel d θ| + 1) := by
    have hi := (hb.comp_snd ((crvSphere d).prod (crvSphere d))).const_mul (Real.exp |k|)
    have h3 := (le_abs_self _).trans (norm_integral_le_of_norm_le hi (hb2 s k hs hk))
    have h4 := integral_fun_snd (μ := (crvSphere d).prod (crvSphere d)) (ν := crvModel d θ) b
    rw [probReal_univ, one_smul] at h4
    rw [integral_const_mul, h4] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    linarith [le_abs_self (∫ z, b z ∂crvModel d θ)]
  rw [crvTwoPoint_eq hd hθ hs hk]
  calc _ ≤ d ^ 2 * (Real.exp |k| * (|∫ z, b z ∂crvModel d θ| + 1)) / c ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (by positivity)
          (pow_le_pow_left₀ hc.le (h1 s hs) 2)
    _ = _ := by ring

end MatrixChaos.Comparisons
