module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MatrixChaos.Separable.KernelEst.K2
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Multi-index derivatives of the kernel of condition (K2)

`multiPDeriv μ f` is the partial derivative `∂^μ f`, `μ : Fin d → ℕ`. Under (K2) the kernel
`k₀` is smooth with compact support, so every `∂^μ k₀` is bounded. `derivKernel k₀ α τ z` is
`∫_0^τ e^{s|α|} ∂^α k₀(e^s z) ds`, the `α`-th derivative in `z` of the kernel `K_τ`
(`sections/08-pf-separable.tex:20`).
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace MatrixChaos.Smooth

variable {d : ℕ}

/-- The partial derivative `∂^μ f`: for each `i`, differentiate `μ i` times in the direction of
the `i`-th coordinate vector. -/
@[expose] noncomputable def multiPDeriv (μ : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (List.finRange d).foldr
    (fun j g => (fun h z => fderiv ℝ h z (EuclideanSpace.single j 1))^[μ j] g) f

private noncomputable def coordDeriv (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun z => fderiv ℝ f z (EuclideanSpace.single i 1)

private theorem contDiff_coordDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin d) : ContDiff ℝ ∞ (coordDeriv i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem contDiff_iterate_coordDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : ∀ n, ContDiff ℝ ∞ ((coordDeriv i)^[n] f)
  | 0 => hf
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact contDiff_coordDeriv (contDiff_iterate_coordDeriv hf i n) i

private theorem coordDeriv_comm {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin d) : coordDeriv i (coordDeriv j f) = coordDeriv j (coordDeriv i f) := by
  funext z
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have h (v w : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y => fderiv ℝ f y w) z v = fderiv ℝ (fderiv ℝ f) z v w := by
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  change fderiv ℝ (fun y => fderiv ℝ f y _) z _ = fderiv ℝ (fun y => fderiv ℝ f y _) z _
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)).eq _ _

private theorem coordDeriv_iterate_comm {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin d) : ∀ n, (coordDeriv j)^[n] (coordDeriv i f) = coordDeriv i ((coordDeriv j)^[n] f)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', coordDeriv_iterate_comm hf i j n,
      Function.iterate_succ_apply', coordDeriv_comm (contDiff_iterate_coordDeriv hf j n)]

private theorem contDiff_foldr_coordDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (μ : Fin d → ℕ) :
    ∀ L : List (Fin d), ContDiff ℝ ∞ (L.foldr (fun j g => (coordDeriv j)^[μ j] g) f)
  | [] => hf
  | j :: L => contDiff_iterate_coordDeriv (contDiff_foldr_coordDeriv hf μ L) j _

/-- Multi-index derivatives of a smooth function are smooth. -/
theorem contDiff_multiPDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (μ : Fin d → ℕ) : ContDiff ℝ ∞ (multiPDeriv μ f) :=
  contDiff_foldr_coordDeriv hf μ _

/-- The derivative of order `0` is the function. -/
@[simp] theorem multiPDeriv_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) : multiPDeriv 0 f = f := by
  have h : ∀ L : List (Fin d), L.foldr (fun _ g => g) f = f := fun L => by
    induction L with
    | nil => rfl
    | cons _ _ ih => exact ih
  exact h _

/-- Differentiating `∂^μ f` in the `i`-th direction gives `∂^{μ + e_i} f`. -/
theorem fderiv_multiPDeriv_single {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (μ : Fin d → ℕ) (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (multiPDeriv μ f) z (EuclideanSpace.single i 1) =
      multiPDeriv (μ + Pi.single i 1) f z := by
  suffices h : ∀ L : List (Fin d), L.Nodup → i ∈ L →
      L.foldr (fun j g => (coordDeriv j)^[(μ + Pi.single i 1 : Fin d → ℕ) j] g) f =
        coordDeriv i (L.foldr (fun j g => (coordDeriv j)^[μ j] g) f) from
    (congrFun (h _ (List.nodup_finRange d) (List.mem_finRange i)) z).symm
  have hne : ∀ L : List (Fin d), i ∉ L →
      L.foldr (fun j g => (coordDeriv j)^[(μ + Pi.single i 1 : Fin d → ℕ) j] g) f =
        L.foldr (fun j g => (coordDeriv j)^[μ j] g) f := fun L hL =>
    List.foldr_ext _ _ _ fun j hj g => by
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hL), add_zero]
  intro L
  induction L with
  | nil => simp
  | cons j L ih =>
    intro hnd hi
    obtain ⟨hj, hnd'⟩ := List.nodup_cons.1 hnd
    simp only [List.foldr_cons]
    by_cases hji : j = i
    · subst hji
      rw [hne L hj, Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
    · have hiL : i ∈ L := (List.mem_cons.1 hi).resolve_left (Ne.symm hji)
      rw [ih hnd' hiL, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero,
        coordDeriv_iterate_comm (contDiff_foldr_coordDeriv hf μ L)]

private theorem hasCompactSupport_multiPDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasCompactSupport f) (μ : Fin d → ℕ) : HasCompactSupport (multiPDeriv μ f) := by
  have h1 : ∀ (i : Fin d) (n : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ), HasCompactSupport g →
      HasCompactSupport ((coordDeriv i)^[n] g) := by
    intro i n
    induction n with
    | zero => exact fun _ hg => hg
    | succ n ih => exact fun g hg => ih _ (hg.fderiv_apply ℝ _)
  have h : ∀ L : List (Fin d),
      HasCompactSupport (L.foldr (fun j g => (coordDeriv j)^[μ j] g) f) := fun L => by
    induction L with
    | nil => exact hf
    | cons j L ih => exact h1 j _ _ ih
  exact h _

/-- Every derivative of a (K2) kernel is bounded. -/
theorem exists_abs_multiPDeriv_k2_le {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}
    (h : SatisfiesK2 k₀ κ₀ φ) (μ : Fin d → ℕ) : ∃ M : ℝ, ∀ z, |multiPDeriv μ k₀ z| ≤ M := by
  exact (hasCompactSupport_multiPDeriv (Separable.hasCompactSupport_of_satisfiesK2 h) μ).exists_bound_of_continuous
    (contDiff_multiPDeriv (Separable.contDiff_of_satisfiesK2 h) μ).continuous

/-- `∫_0^τ e^{s|α|} ∂^α k₀(e^s z) ds`, the derivative `∂^α_z` of `∫_0^τ k₀(e^s z) ds`. -/
@[expose] noncomputable def derivKernel (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℕ)
    (τ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..τ, Real.exp (s * (∑ i, α i : ℕ)) * multiPDeriv α k₀ (Real.exp s • z)

/-- The integrand of `derivKernel` is continuous in time. -/
theorem continuous_derivKernel_integrand {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (α : Fin d → ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    Continuous fun s : ℝ =>
      Real.exp (s * (∑ i, α i : ℕ)) * multiPDeriv α k₀ (Real.exp s • z) :=
  (Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
    ((contDiff_multiPDeriv hk α).continuous.comp (Real.continuous_exp.smul continuous_const))

private theorem hasDerivAt_expKernel_integral {g g' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) (hg' : Continuous g') (v : EuclideanSpace ℝ (Fin d))
    (hv : ∀ w, fderiv ℝ g w v = g' w) {M : ℝ} (hM : ∀ w, |g' w| ≤ M) (n : ℕ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..τ, Real.exp (s * n) * g (Real.exp s • (z + r • v)))
      (∫ s in (0 : ℝ)..τ, Real.exp (s * (n + 1 : ℕ)) * g' (Real.exp s • (z + r • v))) r := by
  have he (n : ℕ) : Continuous fun s : ℝ => Real.exp (s * n) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const)
  have hw (r : ℝ) : Continuous fun s : ℝ => Real.exp s • (z + r • v) :=
    Real.continuous_exp.smul continuous_const
  have h1 (r : ℝ) : Continuous fun s : ℝ => Real.exp (s * n) * g (Real.exp s • (z + r • v)) :=
    (he n).mul (hg.continuous.comp (hw r))
  have h2 (r : ℝ) : Continuous fun s : ℝ =>
      Real.exp (s * (n + 1 : ℕ)) * g' (Real.exp s • (z + r • v)) :=
    (he (n + 1)).mul (hg'.comp (hw r))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (x₀ := r)
    (F := fun r s => Real.exp (s * n) * g (Real.exp s • (z + r • v)))
    (F' := fun r s => Real.exp (s * (n + 1 : ℕ)) * g' (Real.exp s • (z + r • v)))
    (bound := fun s => Real.exp (s * (n + 1 : ℕ)) * M)
    univ_mem (.of_forall fun r => (h1 r).aestronglyMeasurable)
    ((h1 r).intervalIntegrable _ _) (h2 r).aestronglyMeasurable
    (.of_forall fun s _ x _ => ?_) (((he (n + 1)).mul continuous_const).intervalIntegrable _ _)
    (.of_forall fun s _ x _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_nonneg _)
  · have hline : HasDerivAt (fun x : ℝ => Real.exp s • (z + x • v)) (Real.exp s • v) x := by
      have h0 : HasDerivAt (fun x : ℝ => z + x • v) v x := by
        simpa using ((hasDerivAt_id x).smul_const v).const_add z
      exact h0.const_smul (Real.exp s)
    have hf := (hg (Real.exp s • (z + x • v))).hasFDerivAt.comp_hasDerivAt x hline
    rw [map_smul, hv, smul_eq_mul] at hf
    refine (hf.const_mul (Real.exp (s * n))).congr_deriv ?_
    rw [← mul_assoc, ← Real.exp_add, Nat.cast_add_one, mul_add_one]

/-- Differentiating `derivKernel` in a coordinate direction raises the multi-index. -/
theorem hasDerivAt_derivKernel {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}
    (h : SatisfiesK2 k₀ κ₀ φ) (α : Fin d → ℕ) (τ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (r : ℝ) :
    HasDerivAt (fun r : ℝ => derivKernel k₀ α τ (z + r • EuclideanSpace.single i 1))
      (derivKernel k₀ (α + Pi.single i 1) τ (z + r • EuclideanSpace.single i 1)) r := by
  have hk := Separable.contDiff_of_satisfiesK2 h
  obtain ⟨M, hM⟩ := exists_abs_multiPDeriv_k2_le h (α + Pi.single i 1)
  have hord : ∑ j, (α + Pi.single i 1 : Fin d → ℕ) j = (∑ j, α j) + 1 := by
    simp [Finset.sum_add_distrib]
  unfold derivKernel
  rw [hord]
  exact hasDerivAt_expKernel_integral ((contDiff_multiPDeriv hk α).differentiable (by simp))
    (contDiff_multiPDeriv hk _).continuous _ (fun w => fderiv_multiPDeriv_single hk α i w) hM
    _ τ z r

end MatrixChaos.Smooth
