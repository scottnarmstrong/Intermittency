module
public import QuenchedIntermittencyChallenges.QI.Vocabulary
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Gaussian shell laws in the compact vocabulary -/
public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
namespace QI
open Bridge (measurable_shell_val measurable_shell_eval)
variable {d : ℕ} {P : Measure (Env d)} {γ cstar : ℝ}

abbrev zeroShellEntry (t : Vec d × Fin d × Fin d) (ω : Env d) : ℝ := (ω 0).1 t.1 t.2.1 t.2.2

theorem measurable_shellEntry (k : ℤ) (x : Vec d) (i j : Fin d) : Measurable fun ω : Env d ↦ (ω k).1 x i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    ((measurable_shell_eval x).comp (measurable_pi_apply k)))

/-- If the zero shell is centred Gaussian, so is the whole sequence. -/
private theorem centredGaussian_shellSequence (hP : IsShellModel P γ cstar)
    (h0 : IsCentredGaussian (zeroShellEntry (d := d)) P) :
    IsCentredGaussian (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : Env d) ↦
      ω t.1 t.2.1 t.2.2.1 t.2.2.2) P := by
  have := hP.isProbabilityMeasure
  -- the process of shell `k`, and its rescaled copy
  let X (k : ℤ) (t : Vec d × Fin d × Fin d) (ω : Env d) : ℝ := (ω k).1 t.1 t.2.1 t.2.2
  let Y (k : ℤ) (t : Vec d × Fin d × Fin d) (ω : Env d) : ℝ :=
    ((3 : ℝ) ^ (γ * k) • ω 0 ((3 : ℝ) ^ (-k) • t.1)) t.2.1 t.2.2
  have hY (k : ℤ) : IsGaussianProcess (Y k) P := by
    have h := (h0.1.comp_right (fun t : Vec d × Fin d × Fin d ↦
      ((3 : ℝ) ^ (-k) • t.1, t.2.1, t.2.2))).smul (fun _ ↦ (3 : ℝ) ^ (γ * k))
    exact h
  -- law transfer along the scaling identity
  have hlaw (k : ℤ) {A : Type} [MeasurableSpace A] (ev : (Vec d → Mat d) → A) (hev : Measurable ev) :
      P.map (fun ω ↦ ev (ω k).1) =
        P.map (fun ω ↦ ev (fun x ↦ (3 : ℝ) ^ (γ * k) • ω 0 ((3 : ℝ) ^ (-k) • x))) := by
    have hm1 : Measurable fun ω : Env d ↦ (ω k).1 :=
      measurable_shell_val.comp (measurable_pi_apply k)
    have hm2 : Measurable fun (ω : Env d) (x : Vec d) ↦
        (3 : ℝ) ^ (γ * k) • ω 0 ((3 : ℝ) ^ (-k) • x) := by
      apply Measurable.of_eval; intro x
      apply Measurable.of_eval; intro i
      apply Measurable.of_eval; intro j
      exact (measurable_shellEntry 0 _ i j).const_mul _
    have h := congrArg (Measure.map ev) (hP.scaling k)
    rw [Measure.map_map hev hm1, Measure.map_map hev hm2] at h
    exact h
  have hX (k : ℤ) : IsGaussianProcess (X k) P := by
    refine ⟨fun I ↦ ⟨?_, ?_⟩⟩
    · exact (Measurable.of_eval fun t ↦ measurable_shellEntry k _ _ _).aemeasurable
    · let ev : (Vec d → Mat d) → I → ℝ := fun f t ↦ f t.1.1 t.1.2.1 t.1.2.2
      have hev : Measurable ev := Measurable.of_eval fun t ↦
        (measurable_pi_apply t.1.2.2).comp ((measurable_pi_apply t.1.2.1).comp
          (measurable_pi_apply t.1.1))
      have h := ((hY k).hasGaussianLaw I).isGaussian_map
      have e := hlaw k ev hev
      change IsGaussian (P.map fun ω ↦ ev (ω k).1)
      rw [e]
      exact h
  refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_⟩
  · classical
    let K : Finset ℤ := I.image Prod.fst
    let V : K → Env d → (I → ℝ) := fun k ω t ↦ X k.1 t.1.2 ω
    have hV1 (k : K) : HasGaussianLaw (V k) P :=
      ((hX k.1).comp_right (Prod.snd : ℤ × Vec d × Fin d × Fin d → _)).hasGaussianLaw I
    have hV2 : iIndepFun V P := by
      have h := hP.indep.precomp (g := ((↑) : K → ℤ)) Subtype.val_injective
      refine h.comp (fun _ (j : Shell d) (t : I) ↦ j.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2) fun _ ↦ ?_
      exact Measurable.of_eval fun t ↦ (measurable_pi_apply t.1.2.2.2).comp
        ((measurable_pi_apply t.1.2.2.1).comp (measurable_shell_eval t.1.2.1))
    have hV := iIndepFun.hasGaussianLaw hV1 hV2
    let L : (K → I → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun t ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) t).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ I → ℝ)
          ⟨t.1.1, Finset.mem_image_of_mem _ t.2⟩)
    exact hV.map L
  · obtain ⟨k, x, i, j⟩ := t
    let ev : (Vec d → Mat d) → ℝ := fun f ↦ f x i j
    have hev : Measurable ev := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_pi_apply x))
    have e := congrArg (fun μ : Measure ℝ ↦ ∫ y, y ∂μ) (hlaw k ev hev)
    change (∫ y, y ∂(P.map fun ω : Env d ↦ (ω k).1 x i j)) =
      ∫ y, y ∂(P.map fun ω : Env d ↦ (3 : ℝ) ^ (γ * k) * (ω 0).1 ((3 : ℝ) ^ (-k) • x) i j) at e
    rw [integral_map (measurable_shellEntry k x i j).aemeasurable (by fun_prop),
      integral_map ((measurable_shellEntry 0 _ i j).const_mul _).aemeasurable (by fun_prop)] at e
    refine e.trans ?_
    change ∫ ω : Env d, (3 : ℝ) ^ (γ * k) * ω 0 ((3 : ℝ) ^ (-k) • x) i j ∂P = 0
    rw [integral_const_mul]
    have := h0.2 ((3 : ℝ) ^ (-k) • x, i, j)
    simp only [zeroShellEntry] at this
    rw [this, mul_zero]

/-- Theorem 4.10, last sentence: a law with Gaussian shells has a Gaussian component of strength
`c*`. -/
theorem gaussianComponent_of_gaussian_shells (hP : IsShellModel P γ cstar) (hR : IsRotationInvariant P)
    (h0 : IsCentredGaussian (zeroShellEntry (d := d)) P) : HasGaussianComponent P γ cstar := by
  have := hP.isProbabilityMeasure
  let z : Env d := fun _ ↦ ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ by simp⟩
  refine ⟨P, Measure.dirac z, hP, hR, inferInstance, centredGaussian_shellSequence hP h0, ?_⟩
  have hm : Measurable fun q : Env d × Env d ↦ fun (k : ℤ) (x : Vec d) ↦ q.1 k x + q.2 k x := by
    apply Measurable.of_eval; intro k
    apply Measurable.of_eval; intro x
    apply Measurable.of_eval; intro i
    apply Measurable.of_eval; intro j
    exact ((measurable_shellEntry k x i j).comp measurable_fst).add ((measurable_shellEntry k x i j).comp measurable_snd)
  rw [Measure.prod_dirac, Measure.map_map hm (by fun_prop)]
  congr 1
  funext ω k x
  change (ω k).1 x = (ω k).1 x + 0
  rw [add_zero]

end QI
end
end IntermittencyChallenge
