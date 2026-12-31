module

public import IntermittentField.Second.Dirichlet.Skew
public import IntermittentField.Second.Pathwise.Tools
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Second.Dirichlet.Linear

/-!
# Algebra of the weak equations (`sections/10-second.tex:44-52`, Steps 1 and 2)

`IsDivFormWeakSolutionOn A D w g` is `-∇·A∇w = ∇·g` tested with `H¹₀(D)`. For `A` with bounded entries and
`L²` forcing, the relation is stable under differences and linear combinations in `(w, g)`
(`sopath_divForm_sub`, `sopath_divForm_add`, `sopath_divForm_smul`), changes with the coefficient
`A' = A + 2T` for antisymmetric `C²` `T` as `g ↦ g - 2 w ∇·T` (`sopath_divForm_shift`, from
(e.second.skew)), and holds for `z ∈ H¹₀(D)` with `∫ A(e + ∇z)·∇φ = 0` and forcing `A e`
(`sopath_divForm_base`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ}

/-- `matVecMul` is `Matrix.mulVec`. -/
theorem sopath_matVecMul_eq (A : Mat d) (v : Vec d) : matVecMul A v = A *ᵥ v := by
  funext i
  simp [matVecMul, Matrix.mulVec, dotProduct]

/-- `vecDot` is `dotProduct`. -/
theorem sopath_vecDot_eq (u v : Vec d) : vecDot u v = u ⬝ᵥ v := rfl

/-- The flux of a bounded field and an `L²` field is in `L²(D)`. -/
theorem sopath_memLp_flux {A : Vec d → Mat d}
    (hA : ∀ i j, MemLp (fun x ↦ A x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    MemLp (fun x ↦ matVecMul (A x) (F x)) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  refine memLp_pi_iff.2 fun i ↦ ?_
  simp only [matVecMul]
  exact memLp_finsetSum _ fun j _ ↦ by
    have h : MemLp (fun x ↦ A x i j * F x j) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
      (hA i j).fun_mul (memLp_pi_iff.1 hF j)
    exact h

/-- Differences of solutions of `-∇·A∇w = ∇·g`. -/
theorem sopath_divForm_sub {A : Vec d → Mat d}
    (hA : ∀ i j, MemLp (fun x ↦ A x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    {w w' : H10Function (cube (0 : Vec d) 0)} {g g' : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hg' : MemLp g' 2 (volume.restrict (cube (0 : Vec d) 0)))
    (h : IsDivFormWeakSolutionOn A (cube (0 : Vec d) 0) w.toH1Function g)
    (h' : IsDivFormWeakSolutionOn A (cube (0 : Vec d) 0) w'.toH1Function g') :
    IsDivFormWeakSolutionOn A (cube (0 : Vec d) 0) (w - w').toH1Function
      (fun y ↦ g y - g' y) := fun φ ↦ by
  have hw := memLp_pi_iff.2 w.toH1Function.gradMemL2
  have hw' := memLp_pi_iff.2 w'.toH1Function.gradMemL2
  have hφ := memLp_pi_iff.2 φ.toH1Function.gradMemL2
  have e1 := h φ
  have e2 := h' φ
  have hsub : (w - w').toH1Function.grad = fun y ↦ w.toH1Function.grad y - w'.toH1Function.grad y := by
    rw [show (w - w').toH1Function = w.toH1Function - w'.toH1Function from rfl, H1Function.sub_grad]
  rw [hsub]
  have I1 := sopath_integrable_flux hA hw hφ
  have I2 := sopath_integrable_flux hA hw' hφ
  have I3 := sodir_integrable_vecDot hg hφ
  have I4 := sodir_integrable_vecDot hg' hφ
  simp only [sopath_matVecMul_eq, sopath_vecDot_eq] at e1 e2 I1 I2 I3 I4 ⊢
  simp only [Matrix.mulVec_sub, sub_dotProduct]
  rw [integral_sub I1 I2, integral_sub I3 I4, e1, e2]
  ring

/-- Scalar multiples of solutions of `-∇·A∇w = ∇·g`. -/
theorem sopath_divForm_smul {A : Vec d → Mat d} {w : H10Function (cube (0 : Vec d) 0)}
    {g : Vec d → Vec d} (c : ℝ)
    (h : IsDivFormWeakSolutionOn A (cube (0 : Vec d) 0) w.toH1Function g) :
    IsDivFormWeakSolutionOn A (cube (0 : Vec d) 0) (c • w).toH1Function (fun y ↦ c • g y) :=
    fun φ ↦ by
  have e1 := h φ
  have hsmul : (c • w).toH1Function.grad = fun y ↦ c • w.toH1Function.grad y := by
    rw [show (c • w).toH1Function = c • w.toH1Function from rfl, H1Function.smul_grad]
  rw [hsmul]
  simp only [sopath_matVecMul_eq, sopath_vecDot_eq, Matrix.mulVec_smul, smul_dotProduct,
    smul_eq_mul] at e1 ⊢
  rw [integral_const_mul, integral_const_mul, e1]
  ring

/-- A continuous real function is in `L^∞(D)`. -/
theorem sopath_memLp_top_of_continuous {f : Vec d → ℝ} (hf : Continuous f) :
    MemLp f ⊤ (volume.restrict (cube (0 : Vec d) 0)) := by
  obtain ⟨C, hC⟩ :=
    (((cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure).image hf).isBounded.exists_norm_le
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' (compare_cube_domain (0 : Vec d) 0).1.isOpen.measurableSet).2
      (Filter.Eventually.of_forall fun x hx ↦ hC _ ⟨x, subset_closure hx, rfl⟩))

/-- The divergence `(∇·T)_a = ∑_l ∂_l T_{la}` of a matrix field (`sections/10-second.tex:9`). -/
@[expose] noncomputable def sopathDiv (T : Vec d → Mat d) (x : Vec d) : Vec d :=
  fun a ↦ ∑ l, fderiv ℝ (fun y ↦ T y l a) x (Pi.single l 1)

/-- A `C²` matrix field has continuous entries, bounded on `D`. -/
theorem sopath_entries_memLp_top {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T) (i j : Fin d) :
    MemLp (fun x ↦ T x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)) :=
  sopath_memLp_top_of_continuous (sodir_entry_contDiff hT i j).continuous

/-- The divergence of a `C²` matrix field is continuous. -/
theorem sopath_div_continuous {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T) :
    Continuous (sopathDiv T) :=
  continuous_pi fun a ↦ continuous_finsetSum _ fun l _ ↦
    sodir_continuous_pd (f := fun y ↦ T y l a)
      ((sodir_entry_contDiff hT l a).of_le (by norm_num)) l

/-- The divergence of a `C²` matrix field has entries bounded on `D`. -/
theorem sopath_div_memLp_top {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T) (a : Fin d) :
    MemLp (fun x ↦ sopathDiv T x a) ⊤ (volume.restrict (cube (0 : Vec d) 0)) :=
  sopath_memLp_top_of_continuous ((continuous_apply a).comp (sopath_div_continuous hT))

/-- `h ∇·T ∈ L²(D)` for `h ∈ L²(D)` and `T ∈ C²`. -/
theorem sopath_memLp_mul_div {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T) {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict (cube (0 : Vec d) 0))) :
    MemLp (fun y ↦ h y • sopathDiv T y) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  refine memLp_pi_iff.2 fun a ↦ ?_
  have h1 : MemLp (fun y ↦ sopathDiv T y a * h y) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (sopath_div_memLp_top hT a).fun_mul hh
  exact MemLp.ae_eq (Filter.Eventually.of_forall fun y ↦ by simp [mul_comm]) h1

/-- The weak equation of `z`: `∫ A(e + ∇z)·∇φ = 0` is `-∇·A∇z = ∇·(A e)`. -/
theorem sopath_divForm_base {A : Vec d → Mat d}
    (hA : ∀ i j, MemLp (fun x ↦ A x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    {z : H10Function (cube (0 : Vec d) 0)} (e : Vec d)
    (hz : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ y in cube (0 : Vec d) 0,
        vecDot (matVecMul (A y) (e + z.grad y)) (φ.grad y) = 0) :
    IsDivFormWeakSolutionOn A (cube (0 : Vec d) 0) z.toH1Function
      (fun y ↦ matVecMul (A y) e) := fun φ ↦ by
  have hz' := memLp_pi_iff.2 z.toH1Function.gradMemL2
  have hφ := memLp_pi_iff.2 φ.toH1Function.gradMemL2
  have I1 := sopath_integrable_flux hA (memLp_const e) hφ
  have I2 := sopath_integrable_flux hA hz' hφ
  have e1 := hz φ
  simp only [sopath_matVecMul_eq, sopath_vecDot_eq] at e1 I1 I2 ⊢
  simp only [Matrix.mulVec_add, add_dotProduct] at e1
  rw [integral_add I1 I2] at e1
  linarith

/-- **Change of the coefficient** `A' = A + 2T`, `T` antisymmetric and `C²` (e.second.skew):
`-∇·A∇w = ∇·g` becomes `-∇·A'∇w = ∇·(g - 2 w ∇·T)` for `w ∈ H¹₀(D)`. -/
theorem sopath_divForm_shift {A A' T : Vec d → Mat d}
    (hA : ∀ i j, MemLp (fun x ↦ A x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (hT : ContDiff ℝ 2 T) (hskew : ∀ x, (T x).transpose = -T x)
    (hAA' : ∀ x, A' x = A x + (2 : ℝ) • T x)
    {w : H10Function (cube (0 : Vec d) 0)} {g : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict (cube (0 : Vec d) 0)))
    (h : IsDivFormWeakSolutionOn A (cube (0 : Vec d) 0) w.toH1Function g) :
    IsDivFormWeakSolutionOn A' (cube (0 : Vec d) 0) w.toH1Function
      (fun y ↦ g y - (2 * w.toH1Function.toFun y) • sopathDiv T y) := fun φ ↦ by
  have hw := memLp_pi_iff.2 w.toH1Function.gradMemL2
  have hφ := memLp_pi_iff.2 φ.toH1Function.gradMemL2
  have hb := sopath_memLp_mul_div hT w.toH1Function.memL2
  have hTb : ∀ i j, MemLp (fun x ↦ T x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)) :=
    sopath_entries_memLp_top hT
  have I1 := sopath_integrable_flux hA hw hφ
  have I2 := sopath_integrable_flux hTb hw hφ
  have I3 := sodir_integrable_vecDot hg hφ
  have I4 := sodir_integrable_vecDot hb hφ
  have e1 := h φ
  have e2 : ∫ x in cube (0 : Vec d) 0, vecDot (matVecMul (T x) (w.grad x)) (φ.grad x) =
      ∫ x in cube (0 : Vec d) 0, vecDot (w.toH1Function.toFun x • sopathDiv T x) (φ.grad x) := by
    have := sodir_skew_pairing hT hskew w φ
    simp only [sopath_matVecMul_eq]
    exact this
  simp only [sopath_matVecMul_eq, sopath_vecDot_eq, hAA', Matrix.add_mulVec, Matrix.smul_mulVec,
    add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul] at e1 e2 I1 I2 I3 I4 ⊢
  simp only [mul_assoc] at I4 e2 ⊢
  rw [integral_add I1 (I2.const_mul 2), integral_sub I3 (I4.const_mul 2), integral_const_mul,
    integral_const_mul, e1, e2]
  ring

/-- Boundedness of the entries is stable under `A ↦ A + 2T`. -/
theorem sopath_bdd_shift {A A' T : Vec d → Mat d}
    (hA : ∀ i j, MemLp (fun x ↦ A x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (hT : ContDiff ℝ 2 T) (hAA' : ∀ x, A' x = A x + (2 : ℝ) • T x) (i j : Fin d) :
    MemLp (fun x ↦ A' x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)) := by
  have h := (hA i j).add ((sopath_entries_memLp_top hT i j).const_smul (2 : ℝ))
  exact h.ae_eq (Filter.Eventually.of_forall fun x ↦ by simp [hAA' x])

/-- The flux `A e` of a bounded field is in `L²(D)`. -/
theorem sopath_memLp_Ae {A : Vec d → Mat d}
    (hA : ∀ i j, MemLp (fun x ↦ A x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (e : Vec d) :
    MemLp (fun x ↦ matVecMul (A x) e) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
  sopath_memLp_flux hA (memLp_const e)

/-- `2 w ∇·T ∈ L²(D)`. -/
theorem sopath_memLp_two_mul_div {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T)
    (w : H10Function (cube (0 : Vec d) 0)) :
    MemLp (fun y ↦ (2 * w.toH1Function.toFun y) • sopathDiv T y) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
  MemLp.ae_eq (Filter.Eventually.of_forall fun y ↦ by simp [mul_smul])
    ((sopath_memLp_mul_div hT w.toH1Function.memL2).const_smul (2 : ℝ))

/-- The forcing `A e - 2 w ∇·T` of the shifted equation is in `L²(D)`. -/
theorem sopath_memLp_shiftForce {A T : Vec d → Mat d}
    (hA : ∀ i j, MemLp (fun x ↦ A x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (hT : ContDiff ℝ 2 T) (w : H10Function (cube (0 : Vec d) 0)) (e : Vec d) :
    MemLp (fun y ↦ matVecMul (A y) e - (2 * w.toH1Function.toFun y) • sopathDiv T y) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
  (sopath_memLp_Ae hA e).sub (sopath_memLp_two_mul_div hT w)

/-- **Step 1** (`sections/10-second.tex:46`): if `A' = A + 2T` and `z, z' ∈ H¹₀(D)` solve
`-∇·A∇(ℓ_e + z) = 0`, `-∇·A'∇(ℓ_e + z') = 0`, then `-∇·A'∇(z' - z) = ∇·(2Te + 2z ∇·T)`. -/
theorem sopath_step_first {A A' T : Vec d → Mat d}
    (hA : ∀ i j, MemLp (fun x ↦ A x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (hT : ContDiff ℝ 2 T) (hskew : ∀ x, (T x).transpose = -T x)
    (hAA' : ∀ x, A' x = A x + (2 : ℝ) • T x) (e : Vec d)
    {z z' : H10Function (cube (0 : Vec d) 0)}
    (hz : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A y) (e + z.grad y)) (φ.grad y) = 0)
    (hz' : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A' y) (e + z'.grad y)) (φ.grad y) = 0) :
    IsDivFormWeakSolutionOn A' (cube (0 : Vec d) 0) (z' - z).toH1Function
      (fun y ↦ (2 : ℝ) • (matVecMul (T y) e + z.toH1Function.toFun y • sopathDiv T y)) := by
  have hA' := sopath_bdd_shift hA hT hAA'
  have h1 := sopath_divForm_shift hA hT hskew hAA' (sopath_memLp_Ae hA e)
    (sopath_divForm_base hA e hz)
  have h2 := sopath_divForm_sub hA' (sopath_memLp_Ae hA' e) (sopath_memLp_shiftForce hA hT z e)
    (sopath_divForm_base hA' e hz') h1
  have hf : (fun y ↦ matVecMul (A' y) e -
      (matVecMul (A y) e - (2 * z.toH1Function.toFun y) • sopathDiv T y)) =
      fun y ↦ (2 : ℝ) • (matVecMul (T y) e + z.toH1Function.toFun y • sopathDiv T y) := by
    funext y
    simp only [hAA', sopath_matVecMul_eq, Matrix.add_mulVec, Matrix.smul_mulVec]
    module
  rwa [hf] at h2

/-- **Step 2** (`sections/10-second.tex:50-52`). With `A₀₀ = A₀₁ + 2T₁ = A₁₀ + 2T₀`,
`A₀₁ = A₁₁ + 2T₀`, `A₁₀ = A₁₁ + 2T₁` and the four solutions `z_{b₀b₁} ∈ H¹₀(D)` of
`-∇·A_{b₀b₁}∇(ℓ_e + z) = 0`, the function `z = ¼(z₀₀ - z₀₁ - z₁₀ + z₁₁)` solves
`-∇·A₀₀∇z = ∇·g` with `g = ½((z₁₀ - z₁₁) ∇·T₀ + (z₀₁ - z₁₁) ∇·T₁)`. -/
theorem sopath_step_mixed {A00 A01 A10 A11 T0 T1 : Vec d → Mat d}
    (hA11 : ∀ i j, MemLp (fun x ↦ A11 x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (hT0 : ContDiff ℝ 2 T0) (hT1 : ContDiff ℝ 2 T1)
    (hs0 : ∀ x, (T0 x).transpose = -T0 x) (hs1 : ∀ x, (T1 x).transpose = -T1 x)
    (h01 : ∀ x, A00 x = A01 x + (2 : ℝ) • T1 x) (h10 : ∀ x, A00 x = A10 x + (2 : ℝ) • T0 x)
    (h01' : ∀ x, A01 x = A11 x + (2 : ℝ) • T0 x) (h10' : ∀ x, A10 x = A11 x + (2 : ℝ) • T1 x)
    (e : Vec d) {z00 z01 z10 z11 : H10Function (cube (0 : Vec d) 0)}
    (hz00 : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A00 y) (e + z00.grad y)) (φ.grad y) = 0)
    (hz01 : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A01 y) (e + z01.grad y)) (φ.grad y) = 0)
    (hz10 : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A10 y) (e + z10.grad y)) (φ.grad y) = 0)
    (hz11 : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A11 y) (e + z11.grad y)) (φ.grad y) = 0) :
    IsDivFormWeakSolutionOn A00 (cube (0 : Vec d) 0)
      ((1 / 4 : ℝ) • ((z00 - z01) - (z10 - z11))).toH1Function
      (fun y ↦ (1 / 2 : ℝ) • ((z10.toH1Function.toFun y - z11.toH1Function.toFun y) • sopathDiv T0 y +
        (z01.toH1Function.toFun y - z11.toH1Function.toFun y) • sopathDiv T1 y)) := by
  have hA01 := sopath_bdd_shift hA11 hT0 h01'
  have hA10 := sopath_bdd_shift hA11 hT1 h10'
  have hA00 := sopath_bdd_shift hA10 hT0 h10
  -- `z₀₀ - z₀₁`
  have s1 := sopath_divForm_shift hA01 hT1 hs1 h01 (sopath_memLp_Ae hA01 e)
    (sopath_divForm_base hA01 e hz01)
  have s3 := sopath_divForm_sub hA00 (sopath_memLp_Ae hA00 e) (sopath_memLp_shiftForce hA01 hT1 z01 e)
    (sopath_divForm_base hA00 e hz00) s1
  -- `z₁₀ - z₁₁`
  have s4 := sopath_divForm_shift hA10 hT0 hs0 h10 (sopath_memLp_Ae hA10 e)
    (sopath_divForm_base hA10 e hz10)
  have s5 := sopath_divForm_shift hA11 hT1 hs1 h10' (sopath_memLp_Ae hA11 e)
    (sopath_divForm_base hA11 e hz11)
  have s5' := sopath_divForm_shift hA10 hT0 hs0 h10 (sopath_memLp_shiftForce hA11 hT1 z11 e) s5
  have s6 := sopath_divForm_sub hA00 (sopath_memLp_shiftForce hA10 hT0 z10 e)
    ((sopath_memLp_shiftForce hA11 hT1 z11 e).sub (sopath_memLp_two_mul_div hT0 z11)) s4 s5'
  have s7 := sopath_divForm_sub hA00
    ((sopath_memLp_Ae hA00 e).sub (sopath_memLp_shiftForce hA01 hT1 z01 e))
    ((sopath_memLp_shiftForce hA10 hT0 z10 e).sub
      ((sopath_memLp_shiftForce hA11 hT1 z11 e).sub (sopath_memLp_two_mul_div hT0 z11)))
    s3 s6
  have s8 := sopath_divForm_smul (1 / 4 : ℝ) s7
  convert s8 using 2
  rename_i y
  have k1 : A00 y *ᵥ e = A01 y *ᵥ e + (2 : ℝ) • (T1 y *ᵥ e) := by
    rw [h01 y, Matrix.add_mulVec, Matrix.smul_mulVec]
  have k2 : A10 y *ᵥ e = A11 y *ᵥ e + (2 : ℝ) • (T1 y *ᵥ e) := by
    rw [h10' y, Matrix.add_mulVec, Matrix.smul_mulVec]
  simp only [sopath_matVecMul_eq, Pi.sub_apply]
  rw [k1, k2]
  module

end IntermittentField
