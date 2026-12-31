module

public import MatrixChaos.Spectra.Tilt.BandField
public import MatrixChaos.Spectra.Tilt.Centering
import MatrixChaos.Spectra.Brownian.Frame
import Mathlib.Topology.Instances.Matrix

/-! The frames of the flow at an integer time and the cocycle of the tilt over them
(`12-spectra.tex:86`). -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

theorem tiltTest_nonneg {v : ℝ} (hv : 0 < v) (t : ℝ≥0) (G : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ tiltTest hd hv θ hθ t G := by
  unfold tiltTest
  split_ifs
  exacts [Real.exp_nonneg _, le_rfl]

/-- The flow at a time `s`, applied to a measurable frame field, is jointly measurable for the
past of `s`. -/
theorem measurable_detOneFlow_mul_frameField_past (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (hΞm : Measurable Ξ) (s : ℝ≥0) :
    @Measurable (Ω × EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)
      (@Prod.instMeasurableSpace _ _
        (augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) s) _) _
      (fun p => detOneFlow σS2 σΩ2 β E' s p.1 p.2 * Ξ p.2) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hx (x : EuclideanSpace ℝ (Fin d)) :=
    Separable.stronglyMeasurable_sepChaos_filtration hX hk₀1 β hE'.1.2.2 s x
  let _ : MeasurableSpace Ω :=
    augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) s
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun x ω => E' s ω x)
    (fun ω => continuous_matrix fun i j => (hE'.2.1 s ω i j).continuous) hx
  have h' : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) => E' s p.1 p.2 :=
    h.measurable.comp measurable_swap
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [detOneFlow, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun a _ =>
    ((h'.eval.eval).const_mul _).mul ((hΞm.comp measurable_snd).eval.eval)

/-- The orthogonal factor of `Γ_n Ξ` at the point `e^{-n} y`. -/
@[expose] noncomputable def restartFrame (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (n : ℕ) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  qrFrame (detOneFlow σS2 σΩ2 β E' n ω (Real.exp (-(n : ℝ)) • y) * Ξ (Real.exp (-(n : ℝ)) • y))
    (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω (Real.exp (-(n : ℝ)) • y))

/-- The frames at time `n` are measurable for the past of `n`, jointly with the point. -/
theorem measurable_restartFrame_past (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (n : ℕ) :
    @Measurable (Ω × EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)
      (@Prod.instMeasurableSpace _ _
        (augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) n) _) _
      (fun p => restartFrame hE' hΞ n p.1 p.2) := by
  have hG := measurable_detOneFlow_mul_frameField_past hk₀1 hE' hΞm n
  have hdet (p : Ω × EuclideanSpace ℝ (Fin d)) :=
    detOneFlow_mul_frame_det_ne_zero hE' hΞ n p.1 (Real.exp (-(n : ℝ)) • p.2)
  let _ : MeasurableSpace Ω :=
    augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) n
  have hs : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      (p.1, Real.exp (-(n : ℝ)) • p.2) :=
    measurable_fst.prodMk ((continuous_const_smul _).measurable.comp measurable_snd)
  exact measurable_qrFrame (hG.comp hs) hdet

/-- The test of a product of an adapted frame field and a path is jointly measurable. -/
theorem measurable_tiltTest_path_mul {A : Type*} [MeasurableSpace A] {v : ℝ} (hv : 0 < v)
    {O : A → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hO : Measurable fun p : A × EuclideanSpace ℝ (Fin d) => O p.1 p.2) (j : ℕ) :
    Measurable fun p : A × EuclideanSpace ℝ (Fin d) × (ℕ → Matrix (Fin d) (Fin d) ℝ) =>
      tiltTest hd hv θ hθ j (p.2.2 j * O p.1 p.2.1) := by
  refine (measurable_tiltTest hv _).comp
    (Measurable.of_eval fun i => Measurable.of_eval fun k => ?_)
  simp only [Matrix.mul_apply]
  refine Finset.measurable_fun_sum _ fun l _ => Measurable.mul ?_ ?_
  · exact (measurable_pi_apply l).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
  · exact (measurable_pi_apply k).comp ((measurable_pi_apply l).comp
      (hO.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))

/-- Cocycle rule for the tilt over the bands after the time `n`. -/
theorem tiltWeight_restart (hE' : IsSmoothContVersion hX β E') (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (n j : ℕ) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) :
    let w := fun (t : ℝ≥0) => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω
      (Real.exp (-(n : ℝ)) • y) (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω _)
    tiltTest hd hv0 θ hθ j (bandField hE' n ω y j * restartFrame hE' hΞ n ω y) =
      w (n + j : ℕ) / w n := by
  intro w
  let x := Real.exp (-(n : ℝ)) • y
  have htw (t : ℝ≥0) : tiltTest hd hv0 θ hθ t (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x) = w t :=
    dite_eq_left (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
  have h := tiltTest_mul (hd := hd) (hθ := hθ) hv0 n j (bandField hE' n ω y j)
    (detOneFlow σS2 σΩ2 β E' n ω x * Ξ x) (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x)
  have hB : bandField hE' n ω y j * (detOneFlow σS2 σΩ2 β E' n ω x * Ξ x) =
      detOneFlow σS2 σΩ2 β E' (n + j) ω x * Ξ x := by
    change detOneFlow σS2 σΩ2 β E' (n + j) ω x * (detOneFlow σS2 σΩ2 β E' n ω x)⁻¹ *
      (detOneFlow σS2 σΩ2 β E' n ω x * Ξ x) = _
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _
      (detOneFlow_det_ne_zero hE' n ω x).isUnit]
  rw [hB, htw, htw] at h
  have hw : 0 < w n := Real.exp_pos _
  rw [Nat.cast_add, eq_div_iff hw.ne', mul_comm]
  exact h.symm

end MatrixChaos.Spectra
