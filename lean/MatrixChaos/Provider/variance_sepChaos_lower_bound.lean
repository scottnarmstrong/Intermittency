module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.Probability.Moments.Variance
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Separable.Var.Kernel
import MatrixChaos.Separable.Var.Pairing
import MatrixChaos.Separable.Var.SpatialL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Proof of `MatrixChaos.variance_sepChaos_lower_bound`: Theorem 5.1(i), variance part: the lower bound (e.cmp.div)
for `Var(∫ v · (E_t e))`, its positivity, and `Var Z > 0` for every `L²` limit `Z`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

private theorem spatial_kernelK_eq_time_integral
    {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : Continuous k₀)
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : Continuous v) (hvc : HasCompactSupport v)
    (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) :
    (∫ x, ∫ y, kernelK k₀ t x y * (v x ⬝ᵥ (A *ᵥ v y))) =
      ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) * (v x ⬝ᵥ (A *ᵥ v y)) := by
  let S := EuclideanSpace ℝ (Fin d)
  let μ := (volume : Measure S).restrict (tsupport v)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ))
  let f (p : (S × S) × ℝ) :=
    k₀ (Real.exp p.2 • (p.1.1 - p.1.2)) * (v p.1.1 ⬝ᵥ (A *ᵥ v p.1.2))
  have hf : Continuous f := by
    dsimp only [f, dotProduct, mulVec]
    fun_prop
  have hfi : Integrable f ((μ.prod μ).prod ν) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact
      ((hvc.prod hvc).prod (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))))).mono_set
        (prod_mono_right Ioc_subset_Icc_self)
  have hy (x : S) (s : ℝ) : (∫ y, f ((x, y), s) ∂μ) = ∫ y, f ((x, y), s) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [f, image_eq_zero_of_notMem_tsupport hy]
  have hx (s : ℝ) : (∫ x, (∫ y, f ((x, y), s)) ∂μ) = ∫ x, ∫ y, f ((x, y), s) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [f, image_eq_zero_of_notMem_tsupport hx]
  have hy' (x : S) :
      (∫ y, (∫ s, f ((x, y), s) ∂ν) ∂μ) = ∫ y, ∫ s, f ((x, y), s) ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [f, image_eq_zero_of_notMem_tsupport hy]
  have hx' : (∫ x, (∫ y, ∫ s, f ((x, y), s) ∂ν) ∂μ) =
      ∫ x, ∫ y, ∫ s, f ((x, y), s) ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [f, image_eq_zero_of_notMem_tsupport hx]
  have hswap :
      (∫ x, (∫ y, (∫ s, f ((x, y), s) ∂ν) ∂μ) ∂μ) =
        ∫ s, (∫ x, (∫ y, f ((x, y), s) ∂μ) ∂μ) ∂ν := by
    calc
      _ = ∫ p, (∫ s, f (p, s) ∂ν) ∂(μ.prod μ) := integral_integral hfi.integral_prod_left
      _ = ∫ s, (∫ p, f (p, s) ∂(μ.prod μ)) ∂ν := integral_integral_swap hfi
      _ = _ := integral_congr_ae (hfi.prod_left_ae.mono fun s hs =>
        (integral_integral (f := fun x y => f ((x, y), s)) hs).symm)
  simp_rw [hy', hx', hy, hx] at hswap
  simp only [kernelK, ← intervalIntegral.integral_mul_const]
  simpa only [f, ν, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)] using hswap

/-- Theorem 5.1(i), variance part: let `β ≠ 0`, `𝖢 = Ĉ`, `k₀` satisfy (K2) with `κ₀ = 1`, `e ∈ S^{d-1}`, and
`v ∈ C_c^∞(ℝ^d; ℝ^d)` with `div v = 0`, `v ≠ 0`. For every `t > 0`, (e.cmp.div):
`Var(∫ v · (E_t e) dx) ≥ β² ∫_0^t ∬ k₀(e^s(x - y)) v(x) · E[(Ge) ⊗ (Ge)] v(y) dx dy ds > 0`, with
`E[(Ge) ⊗ (Ge)]_ik = ∑_{j,l} Ĉ_ijkl e_j e_l` for `G` of covariance `Ĉ`. If `γ = β² < d`, then `Var Z > 0` for every
`L²(P)` limit `Z` of `∫ v · (E_t e) dx` as `t → ∞` (this is `Var(⟨v, M e⟩)` for the limit `M` of Theorem 4.4). Stated
for every jointly measurable version `E'` of `E`. -/
theorem variance_sepChaos_lower_bound (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hvc : HasCompactSupport v) (_hdiv : ∀ x, (jacobian v x).trace = 0) (hv0 : v ≠ 0) :
    (∀ t : ℝ≥0, 0 < t →
      β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y)) ≤
        variance (fun ω => ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) P ∧
      0 < β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y))) ∧
    (β ^ 2 < d → ∀ Z : Ω → ℝ, MemLp Z 2 P →
      Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => (∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) - Z ω) 2 P)
        atTop (𝓝 0) →
      0 < variance Z P) := by
  let A := Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l)
  let q (s : ℝ) := ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) * (v x ⬝ᵥ (A *ᵥ v y))
  have hq : Continuous q ∧ ∀ s, 0 < q s :=
    Separable.sep_variance_spatial_form hd hk₀ he hv hvc hv0
  have hk := hk₀.satisfiesK1 hd
  have hK (t : ℝ≥0) := Separable.sep_variance_kernelK hd hk (hk₀.apply_zero hd)
    hX hE' t e hv.continuous hvc
  let U (t : ℝ≥0) (ω : Ω) := ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)
  have hbound (t : ℝ≥0) (ht : 0 < t) :
      β ^ 2 * (∫ s in (0 : ℝ)..t, q s) ≤ variance (U t) P := by
    have hh := (hK t).2 ht
    rw [spatial_kernelK_eq_time_integral hk.1 hv.continuous hvc A t] at hh
    exact hh
  have hpos (t : ℝ≥0) (ht : 0 < t) : 0 < β ^ 2 * (∫ s in (0 : ℝ)..t, q s) :=
    mul_pos (sq_pos_of_ne_zero hβ)
      (intervalIntegral.intervalIntegral_pos_of_pos (hq.1.intervalIntegrable 0 t) hq.2
        (NNReal.coe_pos.mpr ht))
  refine ⟨fun t ht => ⟨hbound t ht, hpos t ht⟩, ?_⟩
  intro _ Z hZ hlim
  have hconv := Separable.tendsto_variance_of_eLpNorm_sub (u := U) (fun t => (hK t).1) hZ hlim
  refine (hpos 1 zero_lt_one).trans_le (ge_of_tendsto hconv ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  apply le_trans _ (hbound t (zero_lt_one.trans_le ht))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg β)
  exact intervalIntegral.integral_mono_interval le_rfl zero_le_one ht'
    (.of_forall fun s => (hq.2 s).le) (hq.1.intervalIntegrable 0 t)

end MatrixChaos.Provider
