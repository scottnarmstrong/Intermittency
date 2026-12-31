module

public import IntermittentField.Signed.Dual.Calculus
import MatrixChaos.Common.Sobolev.Basic.Test
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The embedding `v ↦ v ηᵀ` and the dual norm

For a (homogeneous) functional `ℓ` on vector test functions, the matrix functional
`Φ ↦ ℓ (Φ η)` is the pairing with the matrix field `v ηᵀ` when `ℓ = ⟨·, v⟩`. Its dual norm is
`|η|` times the dual norm of the functional `Φ ↦ ℓ (Φ e_{j₀})` (the field `v e_{j₀}ᵀ`), for every
index `j₀`. In particular one is `⊤` iff the other is, when `η ≠ 0`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform MatrixChaos
open scoped ENNReal SchwartzMap

variable {d : ℕ}

/-- The Fourier transform of a real combination of test functions. -/
theorem sgdual_fourier_comb {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    (φ : ι → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x => ((∑ k ∈ t, c k * φ k x : ℝ) : ℂ)) ξ =
      ∑ k ∈ t, (c k : ℂ) * 𝓕 (fun x => ((φ k x : ℝ) : ℂ)) ξ := by
  have h : (fun x => ((∑ k ∈ t, c k * φ k x : ℝ) : ℂ)) =
      ⇑(∑ k ∈ t, (c k : ℂ) • testSchwartz (φ k)) := by
    funext x
    simp [testSchwartz_coe]
  rw [h, ← SchwartzMap.fourier_coe]
  simp [SchwartzMap.fourier_coe]
  exact Finset.sum_congr rfl fun k _ => rfl

/-- Evaluation of a finite combination of test functions. -/
theorem sgdual_testFun_sum_apply {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    (φ : ι → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) : (∑ k ∈ t, c k • φ k) x = ∑ k ∈ t, c k * φ k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private theorem sgdual_enorm_sq_mul (a : ℝ) (z : ℂ) :
    ‖(a : ℂ) * z‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) * ‖z‖ₑ ^ 2 := by
  rw [enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

private theorem sgdual_cs (η : Fin d → ℝ) (a : Fin d → ℂ) :
    ‖∑ k, (η k : ℂ) * a k‖ₑ ^ 2 ≤ ENNReal.ofReal (∑ k, η k ^ 2) * ∑ k, ‖a k‖ₑ ^ 2 := by
  have h : ‖∑ k, (η k : ℂ) * a k‖ ^ 2 ≤ (∑ k, η k ^ 2) * ∑ k, ‖a k‖ ^ 2 := by
    calc ‖∑ k, (η k : ℂ) * a k‖ ^ 2 ≤ (∑ k, |η k| * ‖a k‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by
          refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
          simp only [sq_abs]
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- Pointwise comparison of Fourier integrands gives a comparison of test norms. -/
theorem sgdual_normSq_le_of_pointwise (s : ℝ)
    (Φ Φ' : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (c : ℝ) (h : ∀ ξ : EuclideanSpace ℝ (Fin d), ∑ i, ∑ j,
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((Φ' i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal c * ∑ i, ∑ j, ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2) :
    sobolevNormSq s Φ' ≤ ENNReal.ofReal c * sobolevNormSq s Φ := by
  unfold sobolevNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (h ξ)

private theorem sgdual_fourier_smul (c : ℝ)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x => (((c • φ) x : ℝ) : ℂ)) ξ = (c : ℂ) * 𝓕 (fun x => ((φ x : ℝ) : ℂ)) ξ := by
  simpa using sgdual_fourier_comb (Finset.univ : Finset Unit) (fun _ => c) (fun _ => φ) ξ

private theorem sgdual_fourier_vecSum (η : Fin d → ℝ)
    (φ : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x => (((∑ k, η k • φ k) x : ℝ) : ℂ)) ξ =
      ∑ k, (η k : ℂ) * 𝓕 (fun x => ((φ k x : ℝ) : ℂ)) ξ := by
  simp only [sgdual_testFun_sum_apply]
  exact sgdual_fourier_comb Finset.univ η φ ξ

/-- The Fourier energy of the rank-one test matrix `(u_j ψ_i)_{ij}`. -/
private theorem sgdual_rank_one (u : Fin d → ℝ)
    (ψ : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ i, ∑ j, ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (((u j • ψ i) x : ℝ) : ℂ)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal (∑ j, u j ^ 2) * ∑ i, ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
        ((ψ i x : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
  simp only [sgdual_fourier_smul, sgdual_enorm_sq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_mul, Finset.sum_comm]
  simp only [Finset.mul_sum]

private theorem sgdual_transfer {s : ℝ}
    {L L' : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ} {r : ℝ≥0∞}
    (τ : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin d))) ℝ ⊤))
    (hτ : ∀ Φ, sobolevNormSq s Φ ≤ 1 → sobolevNormSq s (τ Φ) ≤ 1)
    (h : ∀ Φ, ‖L' Φ‖ₑ ≤ r * ‖L (τ Φ)‖ₑ) : sobolevNegNorm s L' ≤ r * sobolevNegNorm s L :=
  iSup₂_le fun Φ hΦ => (h Φ).trans
    (mul_le_mul' le_rfl (le_iSup₂_of_le (τ Φ) (hτ Φ hΦ) le_rfl))

/-- **The embedding `v ↦ v ηᵀ`.** For a homogeneous functional `ℓ` on vector test functions, the
dual norm of the matrix functional `Φ ↦ ℓ (Φ η)` is `|η|` times that of `Φ ↦ ℓ (Φ e_{j₀})`,
for any index `j₀` (an equality in `ℝ≥0∞`, including the value `⊤`). -/
theorem sgdual_vecMulVec (s : ℝ)
    (ℓ : (Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ)
    (hℓ : ∀ (c : ℝ) ψ, ℓ (c • ψ) = c * ℓ ψ) (η : Fin d → ℝ) (j₀ : Fin d) :
    sobolevNegNorm s (fun Φ ↦ ℓ (fun i ↦ ∑ k, η k • Φ i k)) =
      ENNReal.ofReal (Real.sqrt (∑ k, η k ^ 2)) * sobolevNegNorm s (fun Φ ↦ ℓ (fun i ↦ Φ i j₀)) := by
  set N := ∑ k, η k ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : N = 0
  · have hη : ∀ k, η k = 0 := fun k =>
      pow_eq_zero_iff two_ne_zero |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz k (Finset.mem_univ _))
    have h0 : ℓ 0 = 0 := by simpa using hℓ 0 0
    have h1 : ∀ Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin d))) ℝ ⊤, ℓ (fun i => ∑ k, η k • Φ i k) = 0 := fun Φ => by
      simp only [hη, zero_smul, Finset.sum_const_zero]
      exact h0
    simp [hz, h1, sobolevNegNorm]
  have hpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hz)
  set n := Real.sqrt N with hn
  have hn0 : 0 < n := Real.sqrt_pos.mpr hpos
  have hnn : n ^ 2 = N := Real.sq_sqrt hN0
  apply le_antisymm
  · refine sgdual_transfer (L := fun Φ => ℓ (fun i => Φ i j₀)) (r := ENNReal.ofReal n)
      (fun Φ i j => (if j = j₀ then n⁻¹ else 0) • ∑ k, η k • Φ i k) ?_ ?_
    · intro Φ hΦ
      have hu : ∑ j, (if j = j₀ then n⁻¹ else 0) ^ 2 = N⁻¹ := by
        simp [ite_pow, ← hnn]
      refine le_trans (sgdual_normSq_le_of_pointwise s Φ _ 1 fun ξ => ?_) (by simpa using hΦ)
      rw [sgdual_rank_one (fun j => if j = j₀ then n⁻¹ else 0) (fun i => ∑ k, η k • Φ i k) ξ, hu]
      simp only [sgdual_fourier_vecSum]
      calc _ ≤ ENNReal.ofReal N⁻¹ * ∑ i, ENNReal.ofReal N * ∑ k, ‖𝓕 (fun x : EuclideanSpace ℝ
              (Fin d) => ((Φ i k x : ℝ) : ℂ)) ξ‖ₑ ^ 2 :=
            mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => sgdual_cs η _)
        _ = _ := by
            rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hN0),
              inv_mul_cancel₀ hz, ENNReal.ofReal_one, one_mul]
    · intro Φ
      show ‖ℓ (fun i => ∑ k, η k • Φ i k)‖ₑ ≤ ENNReal.ofReal n * ‖ℓ (fun i =>
        (if j₀ = j₀ then n⁻¹ else 0) • ∑ k, η k • Φ i k)‖ₑ
      rw [show (if j₀ = j₀ then n⁻¹ else 0) = n⁻¹ by simp, show (fun i => n⁻¹ • ∑ k, η k • Φ i k) = n⁻¹ • fun i => ∑ k, η k • Φ i k
        from rfl, hℓ, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr hn0.le), ← mul_assoc,
        ← ENNReal.ofReal_mul hn0.le, mul_inv_cancel₀ hn0.ne', ENNReal.ofReal_one, one_mul]
  · have key : sobolevNegNorm s (fun Φ => ℓ (fun i => Φ i j₀)) ≤
        ENNReal.ofReal n⁻¹ * sobolevNegNorm s (fun Φ => ℓ (fun i => ∑ k, η k • Φ i k)) := by
      refine sgdual_transfer (L := fun Φ => ℓ (fun i => ∑ k, η k • Φ i k))
        (r := ENNReal.ofReal n⁻¹) (fun Φ i j => (η j * n⁻¹) • Φ i j₀) ?_ ?_
      · intro Φ hΦ
        have hu : ∑ j, (η j * n⁻¹) ^ 2 = 1 := by
          simp only [mul_pow, ← Finset.sum_mul, ← hN, inv_pow, hnn]
          exact mul_inv_cancel₀ hz
        refine le_trans (sgdual_normSq_le_of_pointwise s Φ _ 1 fun ξ => ?_) (by simpa using hΦ)
        rw [sgdual_rank_one (fun j => η j * n⁻¹) (fun i => Φ i j₀) ξ, hu]
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => Finset.single_le_sum
          (f := fun j => ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2)
          (fun _ _ => zero_le) (Finset.mem_univ j₀))
      · intro Φ
        have e : (fun i => ∑ k, η k • (η k * n⁻¹) • Φ i j₀) = n • fun i => Φ i j₀ := by
          funext i
          simp only [smul_smul, ← Finset.sum_smul, Pi.smul_apply]
          congr 1
          calc ∑ k, η k * (η k * n⁻¹) = N * n⁻¹ := by
                simp only [← mul_assoc, ← Finset.sum_mul, ← sq, ← hN]
            _ = n := by rw [← hnn]; field_simp
        show ‖ℓ (fun i => Φ i j₀)‖ₑ ≤ ENNReal.ofReal n⁻¹ * ‖ℓ (fun i =>
          ∑ k, η k • (η k * n⁻¹) • Φ i j₀)‖ₑ
        rw [e, hℓ, enorm_mul, Real.enorm_eq_ofReal hn0.le, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hn0.le), inv_mul_cancel₀ hn0.ne',
          ENNReal.ofReal_one, one_mul]
    calc ENNReal.ofReal n * sobolevNegNorm s (fun Φ => ℓ (fun i => Φ i j₀)) ≤
          ENNReal.ofReal n * (ENNReal.ofReal n⁻¹ * sobolevNegNorm s
            (fun Φ => ℓ (fun i => ∑ k, η k • Φ i k))) := mul_le_mul' le_rfl key
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hn0.le, mul_inv_cancel₀ hn0.ne',
            ENNReal.ofReal_one, one_mul]

/-- For `η ≠ 0` the matrix functional of `v ηᵀ` has infinite dual norm iff that of `v e_{j₀}ᵀ`
does. -/
theorem sgdual_vecMulVec_eq_top_iff (s : ℝ)
    (ℓ : (Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ)
    (hℓ : ∀ (c : ℝ) ψ, ℓ (c • ψ) = c * ℓ ψ) {η : Fin d → ℝ} (hη : η ≠ 0) (j₀ : Fin d) :
    sobolevNegNorm s (fun Φ ↦ ℓ (fun i ↦ ∑ k, η k • Φ i k)) = ⊤ ↔
      sobolevNegNorm s (fun Φ ↦ ℓ (fun i ↦ Φ i j₀)) = ⊤ := by
  have hpos : 0 < Real.sqrt (∑ k, η k ^ 2) := by
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => hη ?_)
    funext k
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h.symm k (Finset.mem_univ _))
  rw [sgdual_vecMulVec s ℓ hℓ η j₀, ENNReal.mul_eq_top]
  simp [hpos]

end IntermittentField
