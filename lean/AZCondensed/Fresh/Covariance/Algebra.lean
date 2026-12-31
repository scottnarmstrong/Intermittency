module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Directional covariance of isotropic random matrices

The algebraic portion of the one-shell covariance argument, independent of the
construction of the stationary field. The reflection proof is adapted from
`AnomalousScaling/Prelim/Shared/OrthogonalReflection.lean`.
-/

public section

open Homogenization MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Fresh.Covariance

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem exists_rotation (x w : Vec d) (h : x ⬝ᵥ x = w ⬝ᵥ w) :
    ∃ R : Matrix.orthogonalGroup (Fin d) ℝ, R.1 *ᵥ x = w := by
  set v : Vec d := x - w with hv
  set c : ℝ := 2 / (v ⬝ᵥ v) with hc
  set H : Mat d := 1 - c • vecMulVec v v with hH
  have hcc : c * c * (v ⬝ᵥ v) = c + c := by
    rw [hc]
    rcases eq_or_ne (v ⬝ᵥ v) 0 with h0 | h0
    · simp [h0]
    · field_simp
      ring
  have hsymm : Hᵀ = H := by simp [hH, transpose_vecMulVec]
  have hmem : H ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff, hsymm, hH]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
    rw [smul_sub c, smul_smul, ← mul_assoc, hcc, add_smul]
    abel
  refine ⟨⟨H, hmem⟩, ?_⟩
  have hvx : v ⬝ᵥ v = 2 * (v ⬝ᵥ x) := by
    simp only [hv, sub_dotProduct, dotProduct_sub, dotProduct_comm w x, ← h]
    ring
  change H *ᵥ x = w
  rw [hH, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rcases eq_or_ne (v ⬝ᵥ v) 0 with h0 | h0
  · have hxw : x = w := sub_eq_zero.1 (hv ▸ dotProduct_self_eq_zero.1 h0)
    simp [hc, h0, hxw]
  · have hvx0 : v ⬝ᵥ x ≠ 0 := fun h' => h0 (by rw [hvx, h', mul_zero])
    have h1 : c * (v ⬝ᵥ x) = 1 := by
      rw [hc, hvx]
      field_simp
    rw [h1, one_smul, sub_sub_cancel]

private theorem rotation_dot (R : Matrix.orthogonalGroup (Fin d) ℝ) (x y : Vec d) :
    (R.1 *ᵥ x) ⬝ᵥ (R.1 *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    (mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2, one_mulVec]

private theorem integral_conjugate (A : Ω → Mat d) (hA : AEMeasurable A μ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (hR : Measure.map (fun ω ↦ R.1ᵀ * A ω * R.1) μ = Measure.map A μ)
    (f : Mat d → ℝ) (hf : Continuous f) :
    (∫ ω, f (R.1ᵀ * A ω * R.1) ∂μ) = ∫ ω, f (A ω) ∂μ := by
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have hc : Continuous (fun B : Mat d ↦ R.1ᵀ * B * R.1) := by fun_prop
  have hm : AEMeasurable (fun ω ↦ R.1ᵀ * A ω * R.1) μ := hc.measurable.comp_aemeasurable hA
  rw [← integral_map hm hf.aestronglyMeasurable, hR, integral_map hA hf.aestronglyMeasurable]

/-- The quartic directional moment of a conjugation-invariant random matrix is radial. -/
theorem integral_quadratic_sq_eq_of_isotropic (A : Ω → Mat d) (hA : AEMeasurable A μ)
    (hiso : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      Measure.map (fun ω ↦ R.1ᵀ * A ω * R.1) μ = Measure.map A μ)
    (η : Vec d) (hη : vecNormSq η = 1) (y : Vec d) :
    (∫ ω, vecDot y (matVecMul (A ω) y) ^ 2 ∂μ) =
      vecNormSq y ^ 2 * ∫ ω, vecDot η (matVecMul (A ω) η) ^ 2 ∂μ := by
  by_cases hy : y = 0
  · subst y
    simp [vecNormSq, vecDot, matVecMul]
  have hs : 0 < vecNormSq y := lt_of_le_of_ne (vecNormSq_nonneg y)
    (fun h ↦ hy (vecNormSq_eq_zero h.symm))
  let r := Real.sqrt (vecNormSq y)
  have hr : r ^ 2 = vecNormSq y := Real.sq_sqrt hs.le
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hunit : η ⬝ᵥ η = (r⁻¹ • y) ⬝ᵥ (r⁻¹ • y) := by
    change vecNormSq η = _
    rw [hη, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    change 1 = r⁻¹ * (r⁻¹ * vecNormSq y)
    rw [← hr]
    field_simp
  obtain ⟨R, hR⟩ := exists_rotation η (r⁻¹ • y) hunit
  have hyR : y = r • (R.1 *ᵥ η) := by rw [hR, smul_smul, mul_inv_cancel₀ hr0, one_smul]
  let f (B : Mat d) := (η ⬝ᵥ (B *ᵥ η)) ^ 2
  have hf : Continuous f := by fun_prop
  have he (ω : Ω) : vecDot y (matVecMul (A ω) y) ^ 2 =
      r ^ 4 * f (R.1ᵀ * A ω * R.1) := by
    change (y ⬝ᵥ (A ω *ᵥ y)) ^ 2 = _
    rw [hyR, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, f]
    have hform : η ⬝ᵥ ((R.1ᵀ * A ω * R.1) *ᵥ η) =
        (R.1 *ᵥ η) ⬝ᵥ (A ω *ᵥ (R.1 *ᵥ η)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
      exact dotProduct_comm _ _
    rw [hform]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_conjugate A hA R (hiso R) f hf, show r ^ 4 = vecNormSq y ^ 2 by rw [← hr]; ring]
  rfl

/-- The column energies of a conjugation-invariant matrix have the same directional
average as its row energies. -/
theorem integral_transpose_energy_eq_of_isotropic [NeZero d] (A : Ω → Mat d)
    (hA : AEMeasurable A μ) (hentry : ∀ i j, MemLp (fun ω ↦ A ω i j) 2 μ)
    (hiso : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      Measure.map (fun ω ↦ R.1ᵀ * A ω * R.1) μ = Measure.map A μ)
    (η : Vec d) (hη : vecNormSq η = 1) :
    (∫ ω, vecNormSq (matVecMul (A ω).transpose η) ∂μ) =
      ∫ ω, vecNormSq (matVecMul (A ω) η) ∂μ := by
  have horbit (B : Mat d) (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
      vecNormSq ((R.1ᵀ * B * R.1) *ᵥ x) = vecNormSq (B *ᵥ (R.1 *ᵥ x)) := by
    change ((R.1ᵀ * B * R.1) *ᵥ x) ⬝ᵥ ((R.1ᵀ * B * R.1) *ᵥ x) = _
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    let Rt : Matrix.orthogonalGroup (Fin d) ℝ := ⟨R.1ᵀ,
      (mem_orthogonalGroup_iff _ _).2 (by simpa using (mem_orthogonalGroup_iff' _ _).1 R.2)⟩
    exact rotation_dot Rt _ _
  have hrow (i : Fin d) :
      (∫ ω, vecNormSq ((A ω)ᵀ *ᵥ Pi.single i 1) ∂μ) =
        ∫ ω, vecNormSq ((A ω)ᵀ *ᵥ η) ∂μ := by
    have hs : η ⬝ᵥ η = (Pi.single i (1 : ℝ)) ⬝ᵥ Pi.single i 1 := by
      change vecNormSq η = _
      rw [hη, single_dotProduct, Pi.single_eq_same, mul_one]
    obtain ⟨R, hR⟩ := exists_rotation η (Pi.single i 1) hs
    let f (B : Mat d) := vecNormSq (Bᵀ *ᵥ η)
    have hf : Continuous f := by unfold f vecNormSq vecDot; fun_prop
    have he (ω : Ω) : f (R.1ᵀ * A ω * R.1) = vecNormSq ((A ω)ᵀ *ᵥ Pi.single i 1) := by
      dsimp [f]
      rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, horbit, hR]
    simpa only [he, f] using integral_conjugate A hA R (hiso R) f hf
  have hcol (i : Fin d) :
      (∫ ω, vecNormSq ((A ω) *ᵥ Pi.single i 1) ∂μ) =
        ∫ ω, vecNormSq ((A ω) *ᵥ η) ∂μ := by
    have hs : η ⬝ᵥ η = (Pi.single i (1 : ℝ)) ⬝ᵥ Pi.single i 1 := by
      change vecNormSq η = _
      rw [hη, single_dotProduct, Pi.single_eq_same, mul_one]
    obtain ⟨R, hR⟩ := exists_rotation η (Pi.single i 1) hs
    let f (B : Mat d) := vecNormSq (B *ᵥ η)
    have hf : Continuous f := by unfold f vecNormSq vecDot; fun_prop
    have he (ω : Ω) : f (R.1ᵀ * A ω * R.1) = vecNormSq ((A ω) *ᵥ Pi.single i 1) := by
      dsimp [f]
      rw [horbit, hR]
    simpa only [he, f] using integral_conjugate A hA R (hiso R) f hf
  have hsum : ∑ i : Fin d, (∫ ω, vecNormSq ((A ω)ᵀ *ᵥ Pi.single i 1) ∂μ) =
      ∑ i : Fin d, (∫ ω, vecNormSq ((A ω) *ᵥ Pi.single i 1) ∂μ) := by
    have hi (i j : Fin d) := (hentry i j).integrable_mul (hentry i j)
    simp only [mulVec_single_one, vecNormSq, vecDot]
    change (∑ i : Fin d, ∫ ω, ∑ j : Fin d, A ω i j * A ω i j ∂μ) =
      ∑ i : Fin d, ∫ ω, ∑ j : Fin d, A ω j i * A ω j i ∂μ
    have h₁ (i : Fin d) : (∫ ω, ∑ j : Fin d, A ω i j * A ω i j ∂μ) =
        ∑ j : Fin d, ∫ ω, A ω i j * A ω i j ∂μ :=
      integral_finsetSum _ (fun j _ ↦ hi i j)
    have h₂ (i : Fin d) : (∫ ω, ∑ j : Fin d, A ω j i * A ω j i ∂μ) =
        ∑ j : Fin d, ∫ ω, A ω j i * A ω j i ∂μ :=
      integral_finsetSum _ (fun j _ ↦ hi j i)
    simp_rw [h₁, h₂]
    exact Finset.sum_comm
  simp only [hrow, hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne d) hsum

private theorem memLp_mulVec_entry (A : Ω → Mat d)
    (hentry : ∀ i j, MemLp (fun ω ↦ A ω i j) 2 μ) (x : Vec d) (i : Fin d) :
    MemLp (fun ω ↦ (A ω *ᵥ x) i) 2 μ := by
  change MemLp (fun ω ↦ ∑ j, A ω i j * x j) 2 μ
  exact memLp_finsetSum _ fun j _ ↦ (hentry i j).mul_const (x j)

private theorem memLp_quadratic (A : Ω → Mat d)
    (hentry : ∀ i j, MemLp (fun ω ↦ A ω i j) 2 μ) (x : Vec d) :
    MemLp (fun ω ↦ x ⬝ᵥ (A ω *ᵥ x)) 2 μ := by
  change MemLp (fun ω ↦ ∑ i, x i * (A ω *ᵥ x) i) 2 μ
  exact memLp_finsetSum _ fun i _ ↦ (memLp_mulVec_entry A hentry x i).const_mul (x i)

/-- The Laplacian identity for an isotropic, traceless matrix, obtained by exact
second differences of its quartic moment. -/
theorem integral_symm_energy_eq_of_isotropic (A : Ω → Mat d) (hA : AEMeasurable A μ)
    (hentry : ∀ i j, MemLp (fun ω ↦ A ω i j) 2 μ)
    (hiso : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      Measure.map (fun ω ↦ R.1ᵀ * A ω * R.1) μ = Measure.map A μ)
    (htrace : ∀ᵐ ω ∂μ, ∑ i, A ω i i = 0)
    (η : Vec d) (hη : vecNormSq η = 1) :
    ((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (A ω) η) ^ 2 ∂μ) =
      (1 / 2 : ℝ) * ∫ ω, vecNormSq (matVecMul (A ω + (A ω)ᵀ) η) ∂μ := by
  let q (x : Vec d) (ω : Ω) := x ⬝ᵥ (A ω *ᵥ x)
  let b (i : Fin d) (ω : Ω) := ((A ω + (A ω)ᵀ) *ᵥ η) i
  let Q := ∫ ω, q η ω ^ 2 ∂μ
  have hq (x : Vec d) : MemLp (q x) 2 μ := memLp_quadratic A hentry x
  have hb (i : Fin d) : MemLp (b i) 2 μ :=
    memLp_mulVec_entry (fun ω ↦ A ω + (A ω)ᵀ) (fun i j ↦ (hentry i j).add (hentry j i)) η i
  have hcross (i : Fin d) : Integrable (fun ω ↦ q η ω * A ω i i) μ :=
    (hq η).integrable_mul (hentry i i)
  have hquartic (x : Vec d) : (∫ ω, q x ω ^ 2 ∂μ) = vecNormSq x ^ 2 * Q :=
    integral_quadratic_sq_eq_of_isotropic A hA hiso η hη x
  have hcoeff (i : Fin d) : (2 + 4 * η i ^ 2) * Q =
      (∫ ω, b i ω ^ 2 ∂μ) + 2 * ∫ ω, q η ω * A ω i i ∂μ := by
    let e : Vec d := Pi.single i 1
    have he : vecNormSq e = 1 := by
      change e ⬝ᵥ e = 1
      simp [e]
    have hηe : η ⬝ᵥ e = η i := by simp [e]
    have heη : e ⬝ᵥ η = η i := by rw [dotProduct_comm, hηe]
    have hplus : vecNormSq (η + e) = 2 + 2 * η i := by
      change (η + e) ⬝ᵥ (η + e) = _
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hηe, heη,
        show η ⬝ᵥ η = 1 from hη, show e ⬝ᵥ e = 1 from he]
      ring
    have hminus : vecNormSq (η - e) = 2 - 2 * η i := by
      change (η - e) ⬝ᵥ (η - e) = _
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hηe, heη,
        show η ⬝ᵥ η = 1 from hη, show e ⬝ᵥ e = 1 from he]
      ring
    have h₁ (ω : Ω) : η ⬝ᵥ (A ω *ᵥ e) = ((A ω)ᵀ *ᵥ η) i := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
      exact dotProduct_single_one _ _
    have h₂ (ω : Ω) : e ⬝ᵥ (A ω *ᵥ η) = (A ω *ᵥ η) i := by simp [e, single_dotProduct]
    have h₃ (ω : Ω) : e ⬝ᵥ (A ω *ᵥ e) = A ω i i := by simp [e, single_dotProduct]
    have hqplus (ω : Ω) : q (η + e) ω = q η ω + b i ω + A ω i i := by
      simp only [q, b, mulVec_add, add_dotProduct, dotProduct_add, h₁, h₂, h₃,
        add_mulVec, Pi.add_apply]
      ring
    have hqminus (ω : Ω) : q (η - e) ω = q η ω - b i ω + A ω i i := by
      simp only [q, b, mulVec_sub, sub_dotProduct, dotProduct_sub, h₁, h₂, h₃,
        add_mulVec, Pi.add_apply]
      ring
    have hpoint (ω : Ω) :
        q (η + e) ω ^ 2 + q (η - e) ω ^ 2 - 2 * q η ω ^ 2 - 2 * A ω i i ^ 2 =
          2 * b i ω ^ 2 + 4 * (q η ω * A ω i i) := by
      rw [hqplus, hqminus]
      ring
    have hInt := integral_congr_ae (μ := μ) (ae_of_all _ hpoint)
    have hηsq := (hq η).integrable_sq
    have hp := (hq (η + e)).integrable_sq
    have hm := (hq (η - e)).integrable_sq
    have hi₁ : Integrable (fun ω ↦ q (η + e) ω ^ 2 + q (η - e) ω ^ 2) μ := hp.add hm
    have hi₂ : Integrable (fun ω ↦ q (η + e) ω ^ 2 + q (η - e) ω ^ 2 - 2 * q η ω ^ 2) μ :=
      hi₁.sub (hηsq.const_mul 2)
    rw [integral_sub hi₂ ((hentry i i).integrable_sq.const_mul 2),
      integral_sub hi₁ (hηsq.const_mul 2), integral_add hp hm,
      integral_add ((hb i).integrable_sq.const_mul 2) ((hcross i).const_mul 4)] at hInt
    simp only [integral_const_mul] at hInt
    rw [hquartic (η + e), hquartic (η - e), hplus, hminus] at hInt
    have hdiag : (∫ ω, A ω i i ^ 2 ∂μ) = Q := by
      have h := hquartic e
      rw [he, one_pow, one_mul] at h
      simpa [q, e, single_dotProduct] using h
    rw [hdiag] at hInt
    change (2 + 2 * η i) ^ 2 * Q + (2 - 2 * η i) ^ 2 * Q - 2 * Q - 2 * Q =
      2 * (∫ ω, b i ω ^ 2 ∂μ) + 4 * (∫ ω, q η ω * A ω i i ∂μ) at hInt
    nlinarith only [hInt]
  have hsum := congrArg (fun f : Fin d → ℝ ↦ ∑ i, f i) (funext hcoeff)
  change (∑ i, (2 + 4 * η i ^ 2) * Q) =
    ∑ i, ((∫ ω, b i ω ^ 2 ∂μ) + 2 * ∫ ω, q η ω * A ω i i ∂μ) at hsum
  have hnorm : (∑ i, η i ^ 2) = 1 := by simpa [vecNormSq, vecDot, pow_two] using hη
  have htr : (∑ i, ∫ ω, q η ω * A ω i i ∂μ) = 0 := by
    rw [← integral_finsetSum _ (fun i _ ↦ hcross i)]
    apply integral_eq_zero_of_ae
    filter_upwards [htrace] with ω hw
    change (∑ i, q η ω * A ω i i) = 0
    rw [← Finset.mul_sum, hw, mul_zero]
  have henergy : (∑ i, ∫ ω, b i ω ^ 2 ∂μ) =
      ∫ ω, vecNormSq (matVecMul (A ω + (A ω)ᵀ) η) ∂μ := by
    rw [← integral_finsetSum _ (fun i _ ↦ (hb i).integrable_sq)]
    simp only [vecNormSq, vecDot, pow_two, b]
    rfl
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, htr, mul_zero, add_zero, henergy] at hsum
  change ((d : ℝ) + 2) * Q = _
  linarith only [hsum]

/-- The expected mixed term in the symmetrized energy vanishes when the
expected matrix product `A * A` vanishes. -/
theorem integral_symm_energy_eq_add_of_integral_square_eq_zero (A : Ω → Mat d)
    (hentry : ∀ i j, MemLp (fun ω ↦ A ω i j) 2 μ)
    (hsquare : ∀ i j, (∫ ω, (A ω * A ω) i j ∂μ) = 0) (η : Vec d) :
    (∫ ω, vecNormSq (matVecMul (A ω + (A ω)ᵀ) η) ∂μ) =
      (∫ ω, vecNormSq (matVecMul (A ω) η) ∂μ) +
        ∫ ω, vecNormSq (matVecMul (A ω)ᵀ η) ∂μ := by
  let u (ω : Ω) := A ω *ᵥ η
  let v (ω : Ω) := (A ω)ᵀ *ᵥ η
  have hu (i : Fin d) : MemLp (fun ω ↦ u ω i) 2 μ := memLp_mulVec_entry A hentry η i
  have hv (i : Fin d) : MemLp (fun ω ↦ v ω i) 2 μ :=
    memLp_mulVec_entry (fun ω ↦ (A ω)ᵀ) (fun i j ↦ hentry j i) η i
  have hu2 : Integrable (fun ω ↦ vecNormSq (u ω)) μ := by
    change Integrable (fun ω ↦ ∑ i, u ω i * u ω i) μ
    exact integrable_finsetSum _ fun i _ ↦ (hu i).integrable_mul (hu i)
  have hv2 : Integrable (fun ω ↦ vecNormSq (v ω)) μ := by
    change Integrable (fun ω ↦ ∑ i, v ω i * v ω i) μ
    exact integrable_finsetSum _ fun i _ ↦ (hv i).integrable_mul (hv i)
  have huv : Integrable (fun ω ↦ u ω ⬝ᵥ v ω) μ :=
    integrable_finsetSum _ fun i _ ↦ (hu i).integrable_mul (hv i)
  have hAA (i j : Fin d) : Integrable (fun ω ↦ (A ω * A ω) i j) μ := by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun k _ ↦ (hentry i k).integrable_mul (hentry k j)
  have hz : (∫ ω, u ω ⬝ᵥ v ω ∂μ) = 0 := by
    have he (ω : Ω) : u ω ⬝ᵥ v ω = η ⬝ᵥ ((A ω * A ω) *ᵥ η) := by
      dsimp only [u, v]
      rw [dotProduct_transpose_mulVec, mulVec_mulVec]
    simp_rw [he]
    change (∫ ω, ∑ i, η i * ∑ j, (A ω * A ω) i j * η j ∂μ) = 0
    rw [integral_finsetSum _ (fun i _ ↦ (integrable_finsetSum _
      (fun j _ ↦ (hAA i j).mul_const (η j))).const_mul (η i))]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ (hAA i j).mul_const (η j))]
    simp only [integral_mul_const, hsquare, zero_mul, Finset.sum_const_zero, mul_zero]
  have hpoint (ω : Ω) : vecNormSq (matVecMul (A ω + (A ω)ᵀ) η) =
      vecNormSq (u ω) + vecNormSq (v ω) + 2 * (u ω ⬝ᵥ v ω) := by
    change ((A ω + (A ω)ᵀ) *ᵥ η) ⬝ᵥ ((A ω + (A ω)ᵀ) *ᵥ η) = _
    rw [add_mulVec]
    change (u ω + v ω) ⬝ᵥ (u ω + v ω) =
      (u ω ⬝ᵥ u ω) + (v ω ⬝ᵥ v ω) + 2 * (u ω ⬝ᵥ v ω)
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (v ω) (u ω)]
    ring
  simp_rw [hpoint]
  have hsum : Integrable (fun ω ↦ vecNormSq (u ω) + vecNormSq (v ω)) μ := hu2.add hv2
  rw [integral_add hsum (huv.const_mul 2), integral_add hu2 hv2,
    integral_const_mul, hz, mul_zero, add_zero]
  rfl

/-- The two isotropic contractions of a traceless random matrix whose
expected matrix square vanishes, expressed in terms of its directional energy. -/
theorem integral_isotropic_contractions_eq [NeZero d]
    (A : Ω → Mat d) (hA : AEMeasurable A μ)
    (hentry : ∀ i j, MemLp (fun ω ↦ A ω i j) 2 μ)
    (hiso : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      Measure.map (fun ω ↦ R.1ᵀ * A ω * R.1) μ = Measure.map A μ)
    (htrace : ∀ᵐ ω ∂μ, ∑ i, A ω i i = 0)
    (hsquare : ∀ i j, (∫ ω, (A ω * A ω) i j ∂μ) = 0)
    (η : Vec d) (hη : vecNormSq η = 1) {c : ℝ}
    (hc : (∫ ω, vecNormSq (matVecMul (A ω) η) ∂μ) = c) :
    ((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (A ω) η) ^ 2 ∂μ) = c ∧
      (∫ ω, vecNormSq (matVecMul (A ω)ᵀ η) ∂μ) = c := by
  have ht := (integral_transpose_energy_eq_of_isotropic A hA hentry hiso η hη).trans hc
  refine ⟨?_, ht⟩
  rw [integral_symm_energy_eq_of_isotropic A hA hentry hiso htrace η hη,
    integral_symm_energy_eq_add_of_integral_square_eq_zero A hentry hsquare η, hc, ht]
  ring

end AZCondensed.Fresh.Covariance
