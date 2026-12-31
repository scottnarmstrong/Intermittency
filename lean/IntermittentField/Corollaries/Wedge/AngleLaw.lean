module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.bK
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import IntermittentField.Corollaries.Wedge.Limit
import MatrixChaos.Frozen.hasLaw_log_wedge_brownianSL
import MatrixChaos.Lengths.Law.Frames

/-! # The law of `log sin θ` for `θ` the angle between `F e₁` and `F e₂`

For `u, v` with `|u|, |v|, |u ∧ v| > 0`: `sin ∠(u, v) = |u ∧ v| / (|u| |v|)`. With Proposition 2.6 of MatrixChaos
at `k = 2` and `k = 1`, `log sin θ` is integrable with mean `(a₂ - 2 a₁) λ` (Corollary 3.8(c), `06:135`). -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace IntermittentField.Corollaries.Wedge

variable {d : ℕ}

private theorem norm_toLp_eq_wedgeNorm (u : Fin d → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ = MatrixChaos.wedgeNorm (fun _ : Fin 1 => u) := by
  simp [MatrixChaos.wedgeNorm, EuclideanSpace.norm_eq, dotProduct, sq]

/-- `sin ∠(u, v) · |u| |v| = |u ∧ v|`. -/
theorem sin_angle_toLp_mul (u v : Fin d → ℝ) :
    Real.sin (InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)) *
      (MatrixChaos.wedgeNorm (fun _ : Fin 1 => u) * MatrixChaos.wedgeNorm (fun _ : Fin 1 => v)) =
      MatrixChaos.wedgeNorm ![u, v] := by
  rw [← norm_toLp_eq_wedgeNorm, ← norm_toLp_eq_wedgeNorm,
    InnerProductGeometry.sin_angle_mul_norm_mul_norm]
  simp only [MatrixChaos.wedgeNorm, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.inner_apply, dotProduct, RCLike.inner_apply, conj_trivial]
  congr 1
  simp only [mul_comm]

private theorem log_sin_angle_eq {u v : Fin d → ℝ} (hu : 0 < MatrixChaos.wedgeNorm (fun _ : Fin 1 => u))
    (hv : 0 < MatrixChaos.wedgeNorm (fun _ : Fin 1 => v)) (huv : 0 < MatrixChaos.wedgeNorm ![u, v]) :
    Real.log (Real.sin (InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 v))) =
      Real.log (MatrixChaos.wedgeNorm ![u, v]) - Real.log (MatrixChaos.wedgeNorm (fun _ : Fin 1 => u)) -
        Real.log (MatrixChaos.wedgeNorm (fun _ : Fin 1 => v)) := by
  have hsin : Real.sin (InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 v)) = MatrixChaos.wedgeNorm ![u, v] /
        (MatrixChaos.wedgeNorm (fun _ : Fin 1 => u) * MatrixChaos.wedgeNorm (fun _ : Fin 1 => v)) := by
    rw [eq_div_iff (by positivity)]
    exact sin_angle_toLp_mul u v
  rw [hsin, Real.log_div huv.ne' (by positivity), Real.log_mul hu.ne' hv.ne']
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem hasLaw_one (hd : 2 ≤ d) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) (t : ℝ≥0) :
    HasLaw (fun ω => Real.log (MatrixChaos.wedgeNorm fun _ : Fin 1 => MatrixChaos.brownianSL hG t ω *ᵥ e))
      (gaussianReal (MatrixChaos.aK d 1 * t) (MatrixChaos.bK d 1 * t).toNNReal) P :=
  (MatrixChaos.hasLaw_log_wedge_brownianSL hd hG (k := 1) le_rfl (by omega)
    (e := fun _ ↦ e) (fun a b ↦ by simp [Subsingleton.elim a b, he]) t).1

/-- `log sin θ` is integrable, with mean `(a₂ - 2 a₁) t`, where `θ` is the angle between `F_t e₁` and `F_t e₂`. -/
theorem integrable_integral_log_sin_brownianSL (hd : 2 ≤ d)
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) {e₁ e₂ : Fin d → ℝ} (h11 : e₁ ⬝ᵥ e₁ = 1)
    (h22 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0) (t : ℝ≥0)
    {ang : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (h1 : ∀ u v, u ≠ 0 → v ≠ 0 → ang u v =
      InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)) :
    Integrable (fun ω ↦ Real.log (Real.sin (ang (MatrixChaos.brownianSL hG t ω *ᵥ e₁)
      (MatrixChaos.brownianSL hG t ω *ᵥ e₂)))) P ∧
    ∫ ω, Real.log (Real.sin (ang (MatrixChaos.brownianSL hG t ω *ᵥ e₁)
      (MatrixChaos.brownianSL hG t ω *ᵥ e₂))) ∂P = (MatrixChaos.aK d 2 - 2 * MatrixChaos.aK d 1) * t := by
  have he2 : ∀ a b : Fin 2, (![e₁, e₂] : Fin 2 → Fin d → ℝ) a ⬝ᵥ ![e₁, e₂] b = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h11, h22, h12, dotProduct_comm]
  have hne : ∀ {e : Fin d → ℝ}, e ⬝ᵥ e = 1 → e ≠ 0 := fun h h0 ↦ by simp [h0] at h
  have L2 := (MatrixChaos.hasLaw_log_wedge_brownianSL hd hG (k := 2) (by norm_num) hd (e := ![e₁, e₂]) he2 t).1
  have L1 := hasLaw_one hd hG h11 t
  have L1' := hasLaw_one hd hG h22 t
  have hgi : Integrable id (gaussianReal (MatrixChaos.aK d 2 * t) (MatrixChaos.bK d 2 * t).toNNReal) :=
    memLp_one_iff_integrable.1 (by simpa using memLp_id_gaussianReal 1)
  have hgi1 : ∀ k : ℕ, Integrable id (gaussianReal (MatrixChaos.aK d k * t) (MatrixChaos.bK d k * t).toNNReal) :=
    fun k ↦ memLp_one_iff_integrable.1 (by simpa using memLp_id_gaussianReal 1)
  have hae : ∀ᵐ ω ∂P, Real.log (Real.sin (ang (MatrixChaos.brownianSL hG t ω *ᵥ e₁)
      (MatrixChaos.brownianSL hG t ω *ᵥ e₂))) =
      Real.log (MatrixChaos.wedgeNorm fun a : Fin 2 => MatrixChaos.brownianSL hG t ω *ᵥ ![e₁, e₂] a) -
        Real.log (MatrixChaos.wedgeNorm fun _ : Fin 1 => MatrixChaos.brownianSL hG t ω *ᵥ e₁) -
        Real.log (MatrixChaos.wedgeNorm fun _ : Fin 1 => MatrixChaos.brownianSL hG t ω *ᵥ e₂) := by
    filter_upwards [ae_det_brownianSL hd hG t, ae_mulVec_ne_zero_brownianSL hd hG t] with ω hdet hne'
    have hU : IsUnit (MatrixChaos.brownianSL hG t ω).det := by rw [hdet]; exact isUnit_one
    have p2 := MatrixChaos.Lengths.wedgeNorm_mulVec_pos hU he2
    have p1 := MatrixChaos.Lengths.wedgeNorm_mulVec_pos (e := fun _ : Fin 1 => e₁) hU
      (fun a b ↦ by simp [Subsingleton.elim a b, h11])
    have p1' := MatrixChaos.Lengths.wedgeNorm_mulVec_pos (e := fun _ : Fin 1 => e₂) hU
      (fun a b ↦ by simp [Subsingleton.elim a b, h22])
    rw [h1 _ _ (hne' _ (hne h11)) (hne' _ (hne h22))]
    refine log_sin_angle_eq p1 p1' ?_
    convert p2 using 2
    ext a
    fin_cases a <;> rfl
  have i2 := L2.integrable hgi
  have i1 := L1.integrable (hgi1 1)
  have i1' := L1'.integrable (hgi1 1)
  have i21 : Integrable (fun ω ↦ Real.log (MatrixChaos.wedgeNorm fun a : Fin 2 =>
      MatrixChaos.brownianSL hG t ω *ᵥ ![e₁, e₂] a) -
      Real.log (MatrixChaos.wedgeNorm fun _ : Fin 1 => MatrixChaos.brownianSL hG t ω *ᵥ e₁)) P := i2.sub i1
  refine ⟨(i21.sub i1').congr (hae.mono fun ω h ↦ h.symm), ?_⟩
  rw [integral_congr_ae hae, integral_sub i21 i1', integral_sub i2 i1, L2.integral_eq,
    L1.integral_eq, L1'.integral_eq, integral_id_gaussianReal, integral_id_gaussianReal]
  ring

end IntermittentField.Corollaries.Wedge
