module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.Exports.ABKInputsP3

/-!
# Rescaling a weak solution to the unit cube

If `u ∈ H¹(V)` solves `-∇·A∇u = 0` in `V = z + a U` (`a > 0`), then `v(x) = a⁻¹ u(a x + z)` is in
`H¹(U)`, has gradient `∇u(a x + z)` and solves `-∇·A(a· + z)∇v = 0` in `U` (`lipeu_rescale`).
The cubes `z + □_{l+1}` are the case `U = □_1`, `a = 3^l` (`lipeu_cube_eq`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open scoped Pointwise

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `z + □_{k+l} = z + 3^l □_k`. -/
theorem lipeu_cube_eq (z : Vec d) (k l : ℤ) :
    cube z (k + l) = translateSet z ((3 : ℝ) ^ l • cube (0 : Vec d) k) := by
  rw [← Fresh.zero_cube_dilation k l]
  have htr : cube z (k + l) = z +ᵥ cube (0 : Vec d) (k + l) := by simp [cube]
  ext x
  rw [mem_translateSet_iff_sub_mem, htr, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub]

private theorem lipeu_h10_congr {S S' : Set (Vec d)} (h : S = S') (φ : H10Function S) :
    ∃ φ' : H10Function S', φ'.toH1Function.toFun = φ.toH1Function.toFun ∧
      φ'.toH1Function.grad = φ.toH1Function.grad := by
  subst h; exact ⟨φ, rfl, rfl⟩

/-- **Rescaling of weak solutions** (`z + aU → U`). -/
theorem lipeu_rescale {a : ℝ} (ha : 0 < a) {U V : Set (Vec d)} (z : Vec d)
    (hV : V = translateSet z (a • U)) (u : H1Function V) :
    ∃ v : H1Function U, (∀ x, v.toFun x = a⁻¹ * u.toFun (a • x + z)) ∧
      (∀ x, v.grad x = u.grad (a • x + z)) ∧
      ∀ A : CoeffField d, IsDivFormWeakSolutionOn A V u 0 →
        IsDivFormWeakSolutionOn (fun x ↦ A (a • x + z)) U v 0 := by
  subst hV
  let u1 : H1Function (a • U) := H1Function.untranslate z u
  let v : H1Function U := H1Function.undilateSet ha rfl u1
  have hg : ∀ x, v.grad x = u.grad (a • x + z) := fun x ↦ by
    simp [v, u1]
  refine ⟨v, fun x ↦ by simp [v, u1], hg, fun A hA φ ↦ ?_⟩
  have hU : a⁻¹ • (a • U) = U := by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  obtain ⟨φ1, -, hφ1⟩ := lipeu_h10_congr hU.symm φ
  let ψ : H10Function (translateSet z (a • U)) :=
    (H10Function.unscale (inv_pos.2 ha) φ1).translate z
  have hψ : ∀ y, ψ.toH1Function.grad y = a⁻¹ • φ.toH1Function.grad (a⁻¹ • (y - z)) := fun y ↦ by
    simp [ψ, hφ1]
  have h := hA ψ
  rw [Book.Ch01.setIntegral_translateSet_smul_set_eq_comp_affine_of_pos ha z U] at h
  have h0 : ∀ (W : Set (Vec d)) (g : Vec d → Vec d),
      ∫ x in W, vecDot ((0 : Vec d → Vec d) x) (g x) = 0 := fun W g ↦ by simp [vecDot]
  have hψ' : ∀ x, ψ.toH1Function.grad (a • x + z) = a⁻¹ • φ.toH1Function.grad x := fun x ↦ by
    rw [hψ]; simp [smul_smul, ha.ne']
  simp only [hψ', hg, h0, neg_zero, vecDot_smul_right] at h ⊢
  rw [integral_const_mul, smul_eq_mul] at h
  have h1 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ ha.ne')
  exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero ha.ne')

/-- Almost-everywhere statements transfer along `y ↦ a⁻¹ (y - z)` from `S₀` to `z + a S₀`. -/
theorem lipeu_ae_affine {a : ℝ} (ha : 0 < a) {S₀ : Set (Vec d)} (hS : MeasurableSet S₀) (z : Vec d)
    {P : Vec d → Prop} (h : ∀ᵐ x ∂volume.restrict S₀, P x) :
    ∀ᵐ y ∂volume.restrict (translateSet z (a • S₀)), P (a⁻¹ • (y - z)) := by
  have h1 : MeasurePreserving (fun y : Vec d ↦ y - z)
      (volume.restrict (translateSet z (a • S₀))) (volume.restrict (a • S₀)) := by
    have := (measurePreserving_sub_right (volume : Measure (Vec d)) z).restrict_preimage
      (hS.const_smul₀ a)
    rwa [preimage_subRight_eq_translateSet] at this
  have h2 : Measure.QuasiMeasurePreserving (fun y : Vec d ↦ a⁻¹ • y)
      (volume.restrict (a • S₀)) (volume.restrict S₀) := by
    refine ⟨measurable_const_smul _, ?_⟩
    rw [map_smul_volume_restrict (inv_pos.2 ha), smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    exact Measure.smul_absolutelyContinuous
  exact (h2.comp h1.quasiMeasurePreserving).ae h

private theorem lipeu_volumeAverage_const_mul (U : Set (Vec d)) (c : ℝ) (g : Vec d → ℝ) :
    volumeAverage U (fun x ↦ c * g x) = c * volumeAverage U g := by
  simp only [volumeAverage, integral_const_mul]; ring

/-- **The normalized oscillation under rescaling**: `‖v - (v)‖_{L̲²(U)} = a⁻¹ ‖f - (f)‖_{L̲²(z+aU)}` for
`v(x) = a⁻¹ f(a x + z)`. -/
theorem lipeu_normalizedL2_affine {a : ℝ} (ha : 0 < a) (U : Set (Vec d)) (z : Vec d)
    (f : Vec d → ℝ) :
    normalizedL2On U (fun x ↦ a⁻¹ * f (a • x + z) - volumeAverage U (fun x ↦ a⁻¹ * f (a • x + z))) =
      a⁻¹ * normalizedL2On (translateSet z (a • U))
        (fun y ↦ f y - volumeAverage (translateSet z (a • U)) f) := by
  have hA := Book.Ch01.volumeAverage_translateSet_smul_set_comp_affine_of_pos ha z U f
  have h2 := Book.Ch01.volumeAverage_translateSet_smul_set_comp_affine_of_pos ha z U
    (fun y ↦ (f y - volumeAverage (translateSet z (a • U)) f) ^ 2)
  have hB : volumeAverage U (fun x ↦ a⁻¹ * f (a • x + z)) =
      a⁻¹ * volumeAverage (translateSet z (a • U)) f := by
    rw [lipeu_volumeAverage_const_mul, hA]
  rw [hB]
  generalize volumeAverage (translateSet z (a • U)) f = A at h2 ⊢
  have h3 : volumeAverage U (fun x ↦ (a⁻¹ * f (a • x + z) - a⁻¹ * A) ^ 2) =
      a⁻¹ ^ 2 * volumeAverage (translateSet z (a • U)) (fun y ↦ (f y - A) ^ 2) := by
    rw [h2, ← lipeu_volumeAverage_const_mul]
    congr 1
    funext x
    ring
  unfold normalizedL2On
  rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 ha.le)]

end LagrangianIntermittency
