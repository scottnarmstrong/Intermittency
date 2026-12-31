module

public import IntermittentField.Genealogy.Split.Basic
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Equipartition.Measurable

/-! # Polarization of symmetric matrices over `e_a`, `(e_a ± e_b)/√2` (`06:100`)

A symmetric matrix is determined by the quadratic form on the unit vectors `e_a` and `(e_a ± e_b)/√2`:
`|D_ab| ≤ |e·De| + |e'·De'|` for suitable unit `e, e'`. The energy tensor is symmetric. -/

public section

open scoped Matrix.Norms.Elementwise
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

/-- The unit directions of the polarization: `e_a` if `a = b`, and `(e_a ± e_b)/√2` otherwise. -/
@[expose] noncomputable def gncellsDir (a b : Fin d) (σ : Bool) : Vec d :=
  if a = b then Pi.single a 1
  else (Real.sqrt 2)⁻¹ • (Pi.single a 1 + (if σ then (1 : ℝ) else -1) • (Pi.single b 1 : Vec d))

theorem gncells_vecNorm_dir (a b : Fin d) (σ : Bool) : vecNorm (gncellsDir a b σ) = 1 := by
  have h : vecNorm (gncellsDir a b σ) ^ 2 = 1 := by
    rw [vecNorm_sq_eq_vecNormSq]
    by_cases hab : a = b
    · subst hab; simp [gncellsDir, vecNormSq, vecDot, Pi.single_apply]
    · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      cases σ <;> simp [gncellsDir, hab, vecNormSq, vecDot, Pi.single_apply, Finset.sum_add_distrib,
        Ne.symm hab, mul_add, add_mul, mul_comm] <;> (rw [← two_mul, ← mul_inv, h2]; norm_num)
  nlinarith [vecNorm_nonneg (gncellsDir a b σ)]

theorem gncells_quad {D : Mat d} {a b : Fin d} (c s : ℝ) :
    vecDot (c • (Pi.single a 1 + s • (Pi.single b 1 : Vec d))) (matVecMul D
      (c • (Pi.single a 1 + s • (Pi.single b 1 : Vec d)))) =
      c ^ 2 * (D a a + s * D a b + s * D b a + s ^ 2 * D b b) := by
  simp [vecDot, matVecMul, Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Polarization: a symmetric matrix is recovered from its quadratic form on the directions of `(a, b)`. -/
theorem gncells_entry_eq {D : Mat d} (hD : ∀ a b, D a b = D b a) (a b : Fin d) :
    D a b = if a = b then vecDot (gncellsDir a b true) (matVecMul D (gncellsDir a b true))
      else (vecDot (gncellsDir a b true) (matVecMul D (gncellsDir a b true)) -
        vecDot (gncellsDir a b false) (matVecMul D (gncellsDir a b false))) / 2 := by
  by_cases hab : a = b
  · subst hab
    simp [gncellsDir, vecDot, matVecMul, Pi.single_apply]
  · simp only [gncellsDir, hab, ite_false, ite_true, Bool.false_eq_true]
    rw [gncells_quad, gncells_quad, hD b a]
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h2]
    ring

/-- `|D_ab| ≤ |e·De| + |e'·De'|` for the unit directions `e, e'` of `(a, b)`. -/
theorem gncells_abs_entry_le {D : Mat d} (hD : ∀ a b, D a b = D b a) (a b : Fin d) :
    |D a b| ≤ |vecDot (gncellsDir a b true) (matVecMul D (gncellsDir a b true))| +
      |vecDot (gncellsDir a b false) (matVecMul D (gncellsDir a b false))| := by
  rw [gncells_entry_eq hD a b]
  split_ifs with hab
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · have key : ∀ p q : ℝ, |(p - q) / 2| ≤ |p| + |q| := fun p q ↦ by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le p, le_abs_self p, neg_abs_le q, le_abs_self q,
        abs_nonneg p, abs_nonneg q]
    exact key _ _

/-- The energy tensor is symmetric. -/
theorem gncells_energyTensor_symm (M : ABKModel d) (m : ℤ) (Q : Set (Vec d)) (ω : ℤ → ShellField d)
    (a b : Fin d) : energyTensor M m Q ω a b = energyTensor M m Q ω b a := by
  simp only [energyTensor, volumeAverageMat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply]
  congr 2
  funext x
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem gncells_quad_gram (B : Mat d) (e : Vec d) :
    vecDot e (matVecMul (B.transpose * B) e) = vecNorm (matVecMul B e) ^ 2 := by
  rw [vecNorm_sq_eq_vecNormSq]
  simp only [vecDot, matVecMul, vecNormSq, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  calc _ = ∑ x, ∑ i, ∑ x_1, e x * (B i x * B i x_1 * e x_1) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ x_1, e x * (B i x * B i x_1 * e x_1) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **(e.gen.energy), pointwise**: `|E - c BᵗB|` is at most the sum over the unit directions `e` of the
directional errors `|e·Ee - c |Be|²|`. -/
theorem gncells_norm_le (E B : Mat d) (hE : ∀ a b, E a b = E b a) (c : ℝ) :
    ‖E - c • (B.transpose * B)‖ ≤ ∑ ι : Fin d × Fin d × Bool,
      |vecDot (gncellsDir ι.1 ι.2.1 ι.2.2) (matVecMul E (gncellsDir ι.1 ι.2.1 ι.2.2)) -
        c * vecNorm (matVecMul B (gncellsDir ι.1 ι.2.1 ι.2.2)) ^ 2| := by
  set f : Fin d × Fin d × Bool → ℝ := fun ι ↦
    |vecDot (gncellsDir ι.1 ι.2.1 ι.2.2) (matVecMul E (gncellsDir ι.1 ι.2.1 ι.2.2)) -
        c * vecNorm (matVecMul B (gncellsDir ι.1 ι.2.1 ι.2.2)) ^ 2| with hf
  have hsym : ∀ a b, (E - c • (B.transpose * B)) a b = (E - c • (B.transpose * B)) b a := fun a b ↦ by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, hE a b,
      smul_eq_mul]
    congr 3; funext i; exact mul_comm _ _
  have hq : ∀ e : Vec d, vecDot e (matVecMul (E - c • (B.transpose * B)) e) =
      vecDot e (matVecMul E e) - c * vecNorm (matVecMul B e) ^ 2 := fun e ↦ by
    rw [← gncells_quad_gram]
    simp only [vecDot, matVecMul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine (Matrix.norm_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun a b ↦ ?_
  rw [Real.norm_eq_abs]
  refine (gncells_abs_entry_le hsym a b).trans ?_
  simp only [hq]
  have hne : ((a, b, true) : Fin d × Fin d × Bool) ≠ (a, b, false) := by simp
  calc _ = ∑ ι ∈ ({(a, b, true), (a, b, false)} : Finset (Fin d × Fin d × Bool)), f ι := by
        rw [Finset.sum_pair hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _

/-- The entries of the energy tensor of a cube are measurable in the shells. -/
theorem gncells_measurable_energyTensor (M : ABKModel d) (m l : ℤ) (x : Vec d) (hQ : cube x l ⊆ cube 0 m)
    (a b : Fin d) : Measurable fun ω ↦ energyTensor M m (cube x l) ω a b := by
  have h : ∀ σ, Measurable fun ω ↦ vecDot (gncellsDir a b σ)
      (matVecMul (energyTensor M m (cube x l) ω) (gncellsDir a b σ)) :=
    fun σ ↦ equi_measurable_energyTensor M m l x _ hQ
  have : (fun ω ↦ energyTensor M m (cube x l) ω a b) = fun ω ↦ if a = b then
      vecDot (gncellsDir a b true) (matVecMul (energyTensor M m (cube x l) ω) (gncellsDir a b true))
      else (vecDot (gncellsDir a b true) (matVecMul (energyTensor M m (cube x l) ω) (gncellsDir a b true)) -
        vecDot (gncellsDir a b false) (matVecMul (energyTensor M m (cube x l) ω) (gncellsDir a b false))) / 2 :=
    funext fun ω ↦ gncells_entry_eq (gncells_energyTensor_symm M m _ ω) a b
  rw [this]
  split_ifs
  · exact h true
  · exact ((h true).sub (h false)).div_const 2

end IntermittentField

