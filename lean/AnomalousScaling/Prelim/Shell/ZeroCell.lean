module

public import AnomalousScaling.Prelim.Shell.CellSolution
public import AnomalousScaling.Prelim.Shell.PointValue
public import AnomalousScaling.Prelim.Shell.Forcing
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The localized zero-shell solution

The pointwise gradient of a localized datum can be observed through the
restriction to its enlarged cell. Its sign changes with the sign of the
shell and its pointwise size is bounded by the local Gaussian gauge.
-/

public section

open Homogenization Book.Ch02 MeasureTheory ProbabilityTheory DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal ContDiff

namespace AnomalousScaling.Prelim.Shell

open AnomalousScaling.SubGaussian

private theorem measurable_zeroCell_forcing {d : ℕ} (z ξ : Vec d)
    (φ : Vec d → ℝ) (hc : Continuous φ) (hs : tsupport φ ⊆ cube z 1) :
    let m := MeasurableSpace.comap (fun (sample : ℤ → ShellField d) (x : cube z 1) ↦ sample 0 x) inferInstance
    Measurable[m.prod inferInstance] fun p : (ℤ → ShellField d) × Vec d ↦
      HilbertVec.ofVec (φ p.2 • matVecMul (p.1 0 p.2) ξ) := by
  intro m
  let R (sample : ℤ → ShellField d) (y : cube z 1) := sample 0 y
  have hR : Measurable[m] R := Measurable.of_comap_le (show _ ≤ _ from le_rfl)
  have hm (x : cube z 1) : Measurable[m] (fun sample : ℤ → ShellField d ↦ sample 0 x) :=
    (measurable_pi_apply x).comp hR
  have hξ : Continuous (fun A : Mat d ↦ matVecMul A ξ) := by
    refine continuous_pi fun i ↦ ?_
    unfold matVecMul
    fun_prop
  have hX (sample : ℤ → ShellField d) :
      Continuous fun x ↦ HilbertVec.ofVec (φ x • matVecMul (sample 0 x) ξ) :=
    (HilbertVec.ofVecL d).continuous.comp
      (hc.smul (hξ.comp (sample 0).1.1.continuous))
  have hY (x : Vec d) :
      Measurable[m] fun sample : ℤ → ShellField d ↦ HilbertVec.ofVec (φ x • matVecMul (sample 0 x) ξ) := by
    by_cases hx : x ∈ cube z 1
    · exact (HilbertVec.ofVecL d).continuous.measurable.comp
        (hξ.measurable.comp (hm ⟨x, hx⟩) |>.const_smul (φ x))
    · have hφx := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))
      simp only [hφx, zero_smul]
      exact measurable_const
  exact (measurable_uncurry_of_continuous_of_measurable hX hY).comp measurable_swap

/-- The zero-shell response to a smooth cutoff is continuous in the interior,
local as a random observable, centred, and dominated by the deterministic
decay weight times the Gaussian gauge of the cell. -/
theorem exists_shellZero_cellGradient (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (b z ξ : Vec d) (S : ℝ), 0 < S →
      vecNorm ξ = 1 →
      let U := axisCube b S
      ∀ (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (aId : IsUniformlyElliptic U (fun _ ↦ 1))
        (φ : Vec d → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ cube z 1 → (∀ x, ‖φ x‖ + ‖fderiv ℝ φ x‖ ≤ A) →
      ∀ f : (ℤ → ShellField d) → HilbertVectorL2 U,
      (∀ sample, f sample =ᵐ[volume.restrict U]
        fun x ↦ HilbertVec.ofVec (φ x • matVecMul (sample 0 x) ξ)) →
      ∃ (G : (ℤ → ShellField d) → Vec d → Vec d) (χ : (ℤ → ShellField d) → ℝ),
        Measurable χ ∧ (∀ sample, 0 ≤ χ sample) ∧ psi2Norm χ M.P.toMeasure ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ d) ∧
        (∀ sample, ContinuousOn (G sample) U ∧ G sample =ᵐ[volume.restrict U]
          solutionGrad U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 (f sample))) ∧
        (∀ x ∈ U, Measurable[MeasurableSpace.comap
          (fun (sample : ℤ → ShellField d) (y : cube z 1) ↦ sample 0 y) inferInstance] (fun sample ↦ G sample x) ∧
          ∫ sample, HilbertVec.ofVec (G sample x) ∂M.P.toMeasure = 0) ∧
        ∀ sample x, x ∈ U →
            ‖HilbertVec.ofVec (G sample x)‖ ≤ C * A * χ sample * (1 + euclideanDist x z) ^ (-(d : ℝ)) ∧
            ∀ y ∈ U, let r := euclideanDist x y
              0 < r → r ≤ 1 → ‖HilbertVec.ofVec (G sample x - G sample y)‖ ≤
                C * A * χ sample * (1 + euclideanDist x z) ^ (-(1 + (d : ℝ))) * r * (1 + Real.log r⁻¹) := by
  classical
  obtain ⟨B, hB, hForce⟩ := exists_shellCell_forcing d
  obtain ⟨D, hD, hDecay⟩ := exists_solutionGrad_id_cellDecay d
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  intro M b z ξ S hS hξ U hU aId φ A hA hφ hcomp hs hb f hf
  obtain ⟨χ, hχm, hχn, hχp, hχb⟩ := exists_shellZero_cellGauge M z
  have hRep (sample : ℤ → ShellField d) :
      ∃ V : Vec d → Vec d, ContinuousOn V U ∧
        V =ᵐ[volume.restrict U]
          solutionGrad U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 (f sample)) ∧
        ∀ x ∈ U, ‖HilbertVec.ofVec (V x)‖ ≤ D * (B * A * χ sample) *
            (1 + euclideanDist x z) ^ (-(d : ℝ)) ∧
          ∀ y ∈ U, let r := euclideanDist x y
            0 < r → r ≤ 1 → ‖HilbertVec.ofVec (V x - V y)‖ ≤
              D * (B * A * χ sample) * (1 + euclideanDist x z) ^ (-(1 + (d : ℝ))) *
                r * (1 + Real.log r⁻¹) := by
    obtain ⟨G, hG, hGb⟩ := hForce hU.1 (sample 0) ξ z hξ φ hφ hcomp hs A (χ sample)
      hA (hχn sample) hb (hχb sample)
    have hFg (x : Vec d) : (fun i ↦ (G i).toFun x) = φ x • matVecMul (sample 0 x) ξ :=
      funext (hG x)
    exact hDecay b z S hS hU aId (f sample) G (B * A * χ sample) (mul_nonneg (mul_nonneg hB.le hA) (hχn sample))
      ((hf sample).mono fun x hx ↦ hx.trans (congrArg HilbertVec.ofVec (hFg x).symm))
      (.of_forall fun x hx ↦ by
        simp only [hFg, image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h)), zero_smul])
      (.of_forall hGb)
  choose G hGc hGe hGb using hRep
  refine ⟨G, χ, hχm, hχn, hχp, fun sample ↦ ⟨hGc sample, hGe sample⟩, ?_, ?_⟩
  · intro x hx
    let m := MeasurableSpace.comap (fun (sample : ℤ → ShellField d) (y : cube z 1) ↦ sample 0 y) inferInstance
    have hJ := measurable_zeroCell_forcing z ξ φ hφ.continuous hs
    have hm : Measurable[m] fun sample ↦ G sample x :=
      @measurable_solutionGrad_id_continuous_eval d _ _ m U hU aId
        (fun sample x ↦ HilbertVec.ofVec (φ x • matVecMul (sample 0 x) ξ))
        hJ f hf G hGc hGe x hx
    refine ⟨hm, ?_⟩
    let _ : MeasurableSpace (ℤ → ShellField d) := MeasurableSpace.pi
    let Y (sample : ℤ → ShellField d) := HilbertVec.ofVec (G sample x)
    have hYm : Measurable Y := (HilbertVec.ofVecL d).continuous.measurable.comp
      (hm.mono (Measurable.comap_le (Measurable.of_eval fun y ↦
        (ShellField.continuous_eval y.val).measurable.comp ShellField.measurable_zeroShellMap)) le_rfl)
    let N := ShellField.negateSequence (d := d)
    have hN : MeasurePreserving N M.P.toMeasure M.P.toMeasure :=
      ⟨ShellField.measurable_negateSequence, congrArg ProbabilityMeasure.toMeasure M.J3.negation⟩
    obtain ⟨T, _, hT⟩ := exists_solutionZeroTrace_id_gradientCLM hU aId
    have hfNeg (sample : ℤ → ShellField d) : f (N sample) = -(f sample) := by
      apply Lp.ext
      filter_upwards [hf (N sample), hf sample, Lp.coeFn_neg (f sample)] with y hN hy hneg
      change (-(f sample)) y = -((f sample) y) at hneg
      rw [hN, hneg, hy]
      simp only [N, ShellField.negateSequence_apply, ShellField.negate_apply,
        neg_matVecMul, smul_neg]
      rfl
    have hGnegAE (sample : ℤ → ShellField d) :
        G (N sample) =ᵐ[volume.restrict U] fun y ↦ -G sample y := by
      have hh : T (f (N sample)) = -(T (f sample)) := by rw [hfNeg, map_neg]
      filter_upwards [hGe (N sample), hGe sample, Lp.coeFn_neg (hilbertVectorL2ToVectorL2 (T (f sample)))]
        with y hN hy hneg
      simp only [solutionGrad, zero_add] at hN hy
      rw [← hT (f (N sample))] at hN
      rw [← hT (f sample)] at hy
      rw [hN, hy, hh, map_neg]
      exact hneg
    have hGneg (sample : ℤ → ShellField d) : Y (N sample) = -Y sample := by
      have h := Measure.eqOn_open_of_ae_eq (hGnegAE sample) hU.1 (hGc (N sample)) ((hGc sample).neg) hx
      change HilbertVec.ofVec (G (N sample) x) = -HilbertVec.ofVec (G sample x)
      rw [h]
      rfl
    have h : ∫ sample, (Y ∘ N) sample ∂M.P.toMeasure = ∫ sample, Y sample ∂M.P.toMeasure := by
      have hmap := integral_map hN.measurable.aemeasurable
        (show AEStronglyMeasurable Y (Measure.map N M.P.toMeasure) from
          hN.map_eq.symm ▸ hYm.aestronglyMeasurable)
      rw [hN.map_eq] at hmap
      exact hmap.symm
    have he : Y ∘ N = fun sample ↦ -Y sample := funext hGneg
    rw [he, integral_neg] at h
    apply PiLp.ext
    intro i
    have hi := congrArg (fun v : HilbertVec d ↦ v i) h
    change -(∫ sample, Y sample ∂M.P.toMeasure) i = (∫ sample, Y sample ∂M.P.toMeasure) i at hi
    change (∫ sample, Y sample ∂M.P.toMeasure) i = 0
    linarith only [hi]
  · intro sample x hx
    obtain ⟨hp, hi⟩ := hGb sample x hx
    refine ⟨?_, ?_⟩
    · simpa only [mul_assoc] using hp
    · intro y hy r hr hr'
      simpa only [mul_assoc] using hi y hy hr hr'

end AnomalousScaling.Prelim.Shell
