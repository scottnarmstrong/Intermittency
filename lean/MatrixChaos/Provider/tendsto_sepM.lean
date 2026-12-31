module

public import MatrixChaos.Frozen.Defs.IsContJointVersion
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.sepM
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Frozen.integral_frobNorm_sepM_sq
import MatrixChaos.Frozen.martingale_sepM
import MatrixChaos.Common.ContMart.L2.Matrix
import MatrixChaos.Separable.ContVersion.Pairing
import MatrixChaos.Separable.KernelEst.Integrability
import MatrixChaos.Separable.KernelEst.Log
import MatrixChaos.Separable.Mart.Moments
import MatrixChaos.Triadic.Mart.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Proof of `MatrixChaos.tendsto_sepM`: Theorem 4.4(i), first sentence: for `α_β < d` the martingale `M_t(f)` is
bounded in `L²`, hence converges in `L²` and almost surely. -/

/-! Theorem 4.4(i), first sentence (`sections/08-pf-separable.tex:30`): if `α_β < d`, the matrix
martingale `M_t(f)` is bounded in `L²`, by the second-moment formula and the estimate
`e^{α K_t(x, y)} ≤ C (|x - y| ∧ 1)^{-α}`; hence it converges in `L²`, and almost surely for
versions continuous in `t`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `∬ f(x) f(y) e^{α K_t(x, y)}` is bounded uniformly in `t` if `0 ≤ α < d`. -/
private theorem exists_integral_pairing_exp_kernelK_le (hd : 1 ≤ d) (hk₀ : SatisfiesK1 k₀)
    (hk₀1 : k₀ 0 = 1) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    (hfs : Bornology.IsBounded (Function.support f)) :
    ∃ B, ∀ t : ℝ≥0, ∫ x, ∫ y, f x * f y * Real.exp (α * kernelK k₀ t x y) ≤ B := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C, hC⟩ := hfb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨C₂, hC₂⟩ := Separable.exp_kernelK_bounds hk₀ hk₀1
  set S := closure (Function.support f)
  have hS : IsCompact S := hfs.isCompact_closure
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    (S ×ˢ S).indicator fun p => C * C * Real.exp (α * C₂) * (min ‖p.1 - p.2‖ 1) ^ (-α)
  have hg : Integrable g (volume.prod volume) := by
    refine (integrable_indicator_iff (hS.measurableSet.prod hS.measurableSet)).2 ?_
    rw [← Measure.volume_eq_prod]
    exact (Separable.integrableOn_min_norm_sub_rpow_neg hd hS hα).const_mul _
  have hdiag : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
      ∂volume.prod volume, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (.of_forall fun x => (Measure.ae_ne volume x).mono fun _ h => h.symm)
  refine ⟨∫ p, g p ∂volume.prod volume, fun t => ?_⟩
  let F (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    f p.1 * f p.2 * Real.exp (α * kernelK k₀ t p.1 p.2)
  have hK : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      kernelK k₀ t p.1 p.2 :=
    (Separable.continuous_kernelK hk₀.1).comp (continuous_const.prodMk continuous_id)
  have hFm : Measurable F :=
    ((hfm.comp measurable_fst).mul (hfm.comp measurable_snd)).mul
      (hK.measurable.const_mul α).exp
  have hFg : ∀ᵐ p ∂volume.prod volume, ‖F p‖ ≤ g p := by
    filter_upwards [hdiag] with p hp
    by_cases h : p ∈ S ×ˢ S
    · simp only [g, Set.indicator_of_mem h, F, norm_mul, Real.norm_eq_abs, Real.abs_exp]
      rw [mul_assoc (C * C)]
      exact mul_le_mul (mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0)
        (hC₂ α hα0 t _ _ hp).2 (Real.exp_pos _).le (mul_nonneg hC0 hC0)
    · have h0 : f p.1 * f p.2 = 0 := by
        rcases not_and_or.1 h with h | h
        · rw [Function.notMem_support.1 fun hx => h (subset_closure hx), zero_mul]
        · rw [Function.notMem_support.1 fun hx => h (subset_closure hx), mul_zero]
      simp only [g, Set.indicator_of_notMem h, F, h0, zero_mul, norm_zero, le_refl]
  have hF : Integrable F (volume.prod volume) := hg.mono' hFm.aestronglyMeasurable hFg
  rw [integral_integral (f := fun x y => f x * f y * Real.exp (α * kernelK k₀ t x y)) hF]
  exact integral_mono_ae hF hg (hFg.mono fun p h => (Real.le_norm_self _).trans h)

/-- `M_t(f)` does not depend on the jointly measurable version, almost surely. -/
private theorem sepM_ae_eq_of_isJointVersion {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
    {E' E'' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') (hE'' : IsJointVersion hX β E'') (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : sepM E' t f =ᵐ[P] sepM E'' t f := by
  have h (i j : Fin d) : ∀ᵐ ω ∂P, ∀ᵐ x, E' t ω x i j = E'' t ω x i j := by
    refine (Measure.ae_ae_comm ?_).2 (.of_forall fun x => ?_)
    · exact measurableSet_eq_fun
        ((Separable.sepMart_measurable_entry hE' t i j).comp measurable_swap)
        ((Separable.sepMart_measurable_entry hE'' t i j).comp measurable_swap)
    · filter_upwards [hE'.2 t x, hE''.2 t x] with ω h1 h2
      rw [h1, h2]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h i)] with ω hω
  ext i j
  refine integral_congr_ae ((hω i j).mono fun x hx => ?_)
  simp only [Matrix.smul_apply, hx]

/-- Theorem 4.4(i), first sentence: if `α_β < d`, then for every bounded Borel function `f` with
bounded support, `M_t(f)` converges in `L²(P)` and almost surely as `t → ∞` to a limit `M(f)`
with `E[M(f)] = (∫ f) Id`. The limit does not depend on the version: `L²` convergence holds for
every jointly measurable version, almost sure convergence for every version which is moreover
continuous in `t`. -/
theorem tendsto_sepM (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f)) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      (∀ i j, MemLp (fun ω => L ω i j) 2 P) ∧
      (∀ E', IsJointVersion hX β E' → TendstoInL2 P (fun t : ℝ≥0 => sepM E' t f) atTop L) ∧
      (∀ E', IsContJointVersion hX β E' →
        ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => sepM E' t f ω) atTop (𝓝 (L ω))) ∧
      matrixIntegral P L = (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨E₀, -, hE₀⟩ := exists_isJointVersion_sepChaos hd hS hΩ hne hk₀ hk₀1 hX β
  have hmart {E'} (hE' : IsJointVersion hX β E') :=
    martingale_sepM hd hS hΩ hne hk₀ hk₀1 hX β hE' hfm hfb hfs
  have hα0 : 0 ≤ β ^ 2 * tensorC σS2 σΩ2 := mul_nonneg (sq_nonneg _) (add_nonneg hS hΩ)
  obtain ⟨B, hB⟩ := exists_integral_pairing_exp_kernelK_le (by omega : 1 ≤ d) hk₀ hk₀1 hα0 hα
    hfm hfb hfs
  -- the martingale is bounded in `L²`
  have hsq (t : ℝ≥0) (i j : Fin d) : MemLp (fun ω => sepM E₀ t f ω i j) 2 P ∧
      ∫ ω, sepM E₀ t f ω i j ^ 2 ∂P ≤ d * B := by
    have h := integral_frobNorm_sepM_sq hd hS hΩ hne hk₀ hk₀1 hX β hE₀ hfm hfb hfs t
    have hm := (((hmart hE₀).1 i j).integrable t).aestronglyMeasurable
    have hle (ω : Ω) : sepM E₀ t f ω i j ^ 2 ≤ frobNorm (sepM E₀ t f ω) ^ 2 :=
      sq_le_sq.2 ((Triadic.abs_entry_le_frobNorm _ i j).trans (le_abs_self _))
    have hi : Integrable (fun ω => sepM E₀ t f ω i j ^ 2) P :=
      h.1.mono' (hm.pow 2) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle ω)
    refine ⟨(memLp_two_iff_integrable_sq hm).2 hi, (integral_mono hi h.1 hle).trans ?_⟩
    rw [h.2]
    exact mul_le_mul_of_nonneg_left (hB t) (Nat.cast_nonneg d)
  obtain ⟨L, hL, -, -⟩ := ContMart.tendstoInL2_of_martingale_bdd (hmart hE₀).1
    (fun t i j => (hsq t i j).1) ⟨_, fun t i j => (hsq t i j).2⟩
  have hL' (E') (hE' : IsJointVersion hX β E') :
      TendstoInL2 P (fun t : ℝ≥0 => sepM E' t f) atTop L := by
    refine ⟨hL.1, fun i j => (hL.2 i j).congr fun t => eLpNorm_congr_ae ?_⟩
    filter_upwards [sepM_ae_eq_of_isJointVersion hE₀ hE' t f] with ω hω
    rw [hω]
  refine ⟨L, hL.1, hL', fun E' hE' => ?_, ?_⟩
  · exact ContMart.ae_tendsto_of_martingale_tendstoInL2 (hmart hE'.2.2).1
      (Separable.ae_continuous_sepM hd hS hΩ hne hk₀ hk₀1 hE'
        (Separable.sepMart_integrable_test hfm hfb hfs)) (hL' E' hE'.2.2)
  · rw [← (hmart hE₀).2 0]
    ext i j
    have h := (ContMart.bdd_of_tendstoInL2 (hmart hE₀).1 hL 0 i j).1
    exact (integral_condExp ((augmentedFiltration P X
      fun t => measurable_pi_iff.2 (hX.measurable t)).le 0)).symm.trans (integral_congr_ae h)

end MatrixChaos.Provider
