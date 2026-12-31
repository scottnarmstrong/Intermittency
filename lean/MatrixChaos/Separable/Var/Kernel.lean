module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.chat
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MatrixChaos.Frozen.chat_apply
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Common.FourierPos.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The spatial quadratic form in the separable variance bound -/

public section

open MeasureTheory Matrix Set
open scoped Matrix

namespace MatrixChaos.Separable

variable {d : ℕ}

private theorem chat_column_eq (hd : 2 ≤ d) (e : Fin d → ℝ) :
    Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) =
      (1 / (((d : ℝ) - 1) * (d + 2))) •
        ((((d : ℝ) + 1) * (e ⬝ᵥ e)) • (1 : Matrix (Fin d) (Fin d) ℝ)
          - (2 : ℝ) • vecMulVec e e) := by
  classical
  ext i k
  simp only [Matrix.of_apply, chat_apply hd, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, dotProduct]
  let D := ((d : ℝ) - 1) * (d + 2)
  change (∑ j, ∑ l, _ / D * e j * e l) = (1 / D) * _
  simp_rw [div_eq_mul_inv, one_mul, show ∀ a b c r : ℝ, a * r * b * c = r * (a * b * c) from
    fun a b c r => by ring, ← Finset.mul_sum]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib]
  split_ifs with h
  · subst k
    simp [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
    ring
  · simp [mul_assoc, mul_comm]
    ring

private theorem chat_column_posDef (hd : 2 ≤ d) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l)).PosDef := by
  rw [chat_column_eq hd, he, mul_one]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun u hu => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
  · have hCS : (e ⬝ᵥ u) ^ 2 ≤ u ⬝ᵥ u := by
      have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e u
      simp only [pow_two] at hh
      change ((e ⬝ᵥ u) * (e ⬝ᵥ u)) ≤ (e ⬝ᵥ e) * (u ⬝ᵥ u) at hh
      rw [← pow_two] at hh
      simpa only [he, one_mul] using hh
    have hu₂ : 0 < u ⬝ᵥ u := by
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra! h
        exact hu (funext h)
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (u j)) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
    simp only [star_trivial, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_smul,
      dotProduct_sub, vecMulVec_mulVec, dotProduct_comm u e, op_smul_eq_smul, smul_eq_mul, ← pow_two]
    have hD : 0 < ((d : ℝ) - 1) * (d + 2) := mul_pos (by linarith) (by positivity)
    apply mul_pos (one_div_pos.mpr hD)
    nlinarith only [hCS, hu₂, mul_nonneg (show 0 ≤ (d : ℝ) - 2 by linarith) hu₂.le]

private theorem continuous_spatial_form {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : Continuous k₀) {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hv : Continuous v) (hvc : HasCompactSupport v) (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun s : ℝ => ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
      (v x ⬝ᵥ (A *ᵥ v y))) := by
  let f (s : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :=
    k₀ (Real.exp s • (x - y)) * (v x ⬝ᵥ (A *ᵥ v y))
  have hf : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      f p.1.1 p.1.2 p.2) := by
    simp only [f, dotProduct, mulVec]
    fun_prop
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support hvc ?_ ?_
  · exact continuousOn_integral_of_compact_support
      (f := fun (p : ℝ × EuclideanSpace ℝ (Fin d)) y => f p.1 p.2 y) hvc
      hf.continuousOn (fun p y _ hy => by
        simp [f, image_eq_zero_of_notMem_tsupport hy])
  · intro s x _ hx
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- At every time the spatial quadratic form of (e.cmp.div) is strictly positive,
and the form is continuous in the scale parameter. -/
theorem sep_variance_spatial_form (hd : 2 ≤ d)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hvc : HasCompactSupport v) (hv0 : v ≠ 0) :
    let q := fun s : ℝ => ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
      (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y))
    Continuous q ∧ ∀ s, 0 < q s := by
  dsimp only
  refine ⟨continuous_spatial_form (hk.satisfiesK1 hd).1 hv.continuous hvc _, fun s => ?_⟩
  obtain ⟨_, hφ, hφc, hφ₀, _, hnorm, hker⟩ := hk
  have hn : φ ≠ 0 := by
    intro hz
    simp [hz] at hnorm
  simp_rw [hker, one_mul]
  exact FourierPos.integral_integral_convKernel_pos hφ hφc hφ₀ hn hv hvc hv0
    (Real.exp_pos _) (chat_column_posDef hd he)

end MatrixChaos.Separable
