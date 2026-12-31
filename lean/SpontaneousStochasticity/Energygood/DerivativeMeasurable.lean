module

public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.Shell.Restrictions
import SpontaneousStochasticity.Blocks.MomentTools
import SpontaneousStochasticity.Gridholder.ABK
import Algsuperdiff.Section3.Provider.BadEvents.SupMeasurability
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! # Local observation of the upper block and its derivatives -/

public section

namespace SpontaneousStochasticity.Energygood

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open Filter Homogenization MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

private theorem measurable_local_shell_eval {d : ℕ} {n b : ℤ} {U : Set (Vec d)}
    {x : Vec d} (hn : n ≤ b) (hx : x ∈ U) :
    @Measurable _ _ (Shell.lowerSigma b U) _
      (fun ω : ShellSequence d => ω n x) := by
  let p : Set.Iic b × U := (⟨n, hn⟩, ⟨x, hx⟩)
  let eval : ShellSequence d → (Set.Iic b × U → Mat d) := fun j q => j q.1 q.2
  exact (measurable_pi_apply (X := fun _ => Mat d) p).comp (comap_measurable eval)

/-- The normalized upper increment is measurable at each observed point
using only the shell evaluations through its top level. -/
theorem measurable_normalizedUpperBlock_apply {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) {U : Set (Vec d)} {x : Vec d} (hx : x ∈ U) :
    @Measurable _ _ (Shell.lowerSigma (m + h) U) _
      (fun ω => Blocks.normalizedUpperBlock P hP ν m h h0 ω x) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma (m + h) U
  let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  let c : ℝ := (effectiveDiffusivity P hP m ν : ℝ)⁻¹
  change Measurable (fun ω : ShellSequence d =>
    c • finiteShellIncrement ω (m + h0) (m + h) x)
  simp only [finiteShellIncrement_apply]
  exact (continuous_const_smul c).measurable.comp
    (Finset.measurable_sum _ fun n hn => measurable_local_shell_eval (Finset.mem_Ioc.1 hn).2 hx)

private theorem measurable_derivative_of_local_evals {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {d : ℕ}
    [MeasurableSpace (Vec d →L[ℝ] E)] [BorelSpace (Vec d →L[ℝ] E)]
    {U : Set (Vec d)} (hU : IsOpen U) {f : Ω → Vec d → E}
    {D : Ω → Vec d → Vec d →L[ℝ] E}
    (hd : ∀ ω x, HasFDerivAt (f ω) (D ω x) x)
    (hm : ∀ x ∈ U, Measurable fun ω => f ω x) {x : Vec d} (hx : x ∈ U) :
    Measurable (fun ω => D ω x) := by
  let e := ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin d)
  have he : Measurable (fun ω => e (D ω x)) := by
    refine Measurable.of_eval fun i => ?_
    let v : Vec d := Pi.single i 1
    change Measurable (fun ω => D ω x v)
    let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hne (n : ℕ) : t n ≠ 0 := by dsimp [t]; positivity
    have hpath : Continuous (fun r : ℝ => x + r • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : ∀ᶠ n in atTop, x + t n • v ∈ U := by
      have hlim := (hpath.tendsto 0).comp ht
      simp only [zero_smul, add_zero] at hlim
      exact hlim.eventually (hU.mem_nhds hx)
    classical
    let g : ℕ → Ω → E := fun n ω =>
      if x + t n • v ∈ U then (t n)⁻¹ • (f ω (x + t n • v) - f ω x) else 0
    have hg (n : ℕ) : Measurable (g n) := by
      by_cases hn : x + t n • v ∈ U
      · rw [show g n = (fun ω => (t n)⁻¹ • (f ω (x + t n • v) - f ω x)) from
          funext fun _ => ite_eq_left hn]
        exact ((hm _ hn).sub (hm x hx)).const_smul (t n)⁻¹
      · simp only [g, ite_eq_right hn]
        exact measurable_const
    refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun ω => ?_)
    have hinner : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have houter : HasFDerivAt (f ω) (D ω x) ((fun r : ℝ => x + r • v) 0) := by
      simpa only [zero_smul, add_zero] using hd ω x
    have hline : HasDerivAt (fun r : ℝ => f ω (x + r • v)) (D ω x v) 0 :=
      houter.comp_hasDerivAt 0 hinner
    have hpunctured : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall hne⟩
    refine ((hasDerivAt_iff_tendsto_slope.1 hline).comp hpunctured).congr' ?_
    filter_upwards [hmem] with n hn
    simp [g, hn, slope]
  simpa only [Function.comp_def, e.symm_apply_apply] using e.symm.continuous.measurable.comp he

private theorem blockDerivativeSize_shellField_eq {d : ℕ} (ℓ : ℤ) (J : ShellField d) :
    Blocks.blockDerivativeSize ℓ 0 J =
      (3 : ℝ) ^ ℓ * (⨆ x : openCube (0 : Vec d) ((3 : ℝ) ^ ℓ),
        ShellField.matrixDerivativeNorm (J.deriv x.1)) +
      (3 : ℝ) ^ (2 * ℓ) * (⨆ x : openCube (0 : Vec d) ((3 : ℝ) ^ ℓ),
        ShellField.matrixSecondDerivativeNorm (J.secondDeriv x.1)) := by
  have hD : fderiv ℝ (J : Vec d → Mat d) = J.deriv :=
    funext fun x => (J.hasFDerivAt x).fderiv
  have hH : fderiv ℝ (↑J.deriv : Vec d → Vec d →L[ℝ] Mat d) = J.secondDeriv :=
    funext fun x => (J.deriv_hasFDerivAt x).fderiv
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ ℓ)
  let A (D : Vec d → Vec d →L[ℝ] Mat d) : ℝ :=
    (3 : ℝ) ^ ℓ * (⨆ x : Q, ShellField.matrixDerivativeNorm (D x.1))
  let B (H : Vec d → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) : ℝ :=
    (3 : ℝ) ^ (2 * ℓ) * (⨆ x : Q, ShellField.matrixSecondDerivativeNorm (H x.1))
  change A (fderiv ℝ (J : Vec d → Mat d)) + B (fderiv ℝ (fderiv ℝ (J : Vec d → Mat d))) =
    A J.deriv + B J.secondDeriv
  calc
    _ = A J.deriv + B (fderiv ℝ (↑J.deriv)) :=
      congrArg (fun D => A D + B (fderiv ℝ D)) hD
    _ = _ := congrArg (fun H => A J.deriv + B H) hH

private theorem measurable_blockDerivativeSize_of_shellField {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (ℓ : ℤ) (J : Ω → ShellField d)
    (hm : ∀ x ∈ openCube 0 ((3 : ℝ) ^ ℓ), Measurable fun ω => J ω x) :
    Measurable (fun ω => Blocks.blockDerivativeSize ℓ 0 (J ω)) := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ ℓ)
  let : Nonempty Q := ⟨⟨0, fun i _ => by
    change (0 : ℝ) - 3 ^ ℓ / 2 < 0 ∧ 0 < (0 : ℝ) + 3 ^ ℓ / 2
    exact ⟨sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩⟩⟩
  have hQ : IsOpen Q := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hmD (x : Vec d) (hx : x ∈ Q) : Measurable (fun ω => (J ω).deriv x) :=
    measurable_derivative_of_local_evals hQ (fun ω y => (J ω).hasFDerivAt y) hm hx
  have hmH (x : Vec d) (hx : x ∈ Q) : Measurable (fun ω => (J ω).secondDeriv x) :=
    measurable_derivative_of_local_evals hQ (fun ω y => (J ω).deriv_hasFDerivAt y) hmD hx
  have hbD (ω : Ω) : BddAbove
      (Set.range fun x : Q => ShellField.matrixDerivativeNorm ((J ω).deriv x.1)) := by
    refine ⟨localCubeDerivNorm ℓ (ShellField.translate 0 (J ω)), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at 0 ℓ (J ω)
      ((Gridholder.gridholder_cubeSetAt_eq_openCube 0 ℓ).symm ▸ x.2)
  have hbH (ω : Ω) : BddAbove
      (Set.range fun x : Q => ShellField.matrixSecondDerivativeNorm ((J ω).secondDeriv x.1)) := by
    refine ⟨localCubeSecondDerivNorm ℓ (ShellField.translate 0 (J ω)), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm_at 0 ℓ (J ω)
      ((Gridholder.gridholder_cubeSetAt_eq_openCube 0 ℓ).symm ▸ x.2)
  have hsupD := Blocks.measurable_ciSup_of_continuous
    (fun ω => ShellField.matrixDerivativeNorm_continuous.comp
      ((J ω).deriv.continuous.comp (continuous_subtype_val : Continuous ((↑) : Q → Vec d))))
    hbD (fun x => ShellField.matrixDerivativeNorm_continuous.measurable.comp (hmD x.1 x.2))
  have hsupH := Blocks.measurable_ciSup_of_continuous
    (fun ω => ShellField.matrixSecondDerivativeNorm_continuous.comp
      ((J ω).secondDeriv.continuous.comp (continuous_subtype_val : Continuous ((↑) : Q → Vec d))))
    hbH (fun x => ShellField.matrixSecondDerivativeNorm_continuous.measurable.comp (hmH x.1 x.2))
  have he : (fun ω => Blocks.blockDerivativeSize ℓ 0 (J ω)) =
      (fun ω => (3 : ℝ) ^ ℓ * (⨆ x : Q, ShellField.matrixDerivativeNorm ((J ω).deriv x.1)) +
        (3 : ℝ) ^ (2 * ℓ) *
          (⨆ x : Q, ShellField.matrixSecondDerivativeNorm ((J ω).secondDeriv x.1))) :=
    funext fun ω => blockDerivativeSize_shellField_eq ℓ (J ω)
  rw [he]
  exact (hsupD.const_mul ((3 : ℝ) ^ ℓ)).add (hsupH.const_mul ((3 : ℝ) ^ (2 * ℓ)))

/-- The derivative test in sections/06-rate.tex:111–113 is a local
observable. Pointwise difference quotients and a countable dense subset
suffice for the two suprema. -/
theorem upperBlockDerivativeSize_measurable_local {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) :
    @Measurable _ _ (Shell.lowerSigma (m + h) (openCube 0 ((3 : ℝ) ^ (m + 3)))) _
      (Blocks.upperBlockDerivativeSize P hP ν m h h0) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma (m + h) (openCube 0 (3 ^ (m + 3)))
  let c : ℝ := (effectiveDiffusivity P hP m ν : ℝ)⁻¹
  let J (ω : ShellSequence d) := ShellField.scale c (shellIncrement ω (m + h0) (m + h))
  have hJ (ω : ShellSequence d) (x : Vec d) :
      J ω x = Blocks.normalizedUpperBlock P hP ν m h h0 ω x := by
    rw [show J ω x = ShellField.scale c (shellIncrement ω (m + h0) (m + h)) x from rfl,
      ShellField.scale_apply, shellIncrement_apply]
    rfl
  change Measurable (fun ω => Blocks.blockDerivativeSize (m + 3) 0
    (Blocks.normalizedUpperBlock P hP ν m h h0 ω))
  have he (ω : ShellSequence d) : (J ω : Vec d → Mat d) =
      Blocks.normalizedUpperBlock P hP ν m h h0 ω := funext (hJ ω)
  simp_rw [← he]
  exact measurable_blockDerivativeSize_of_shellField (m + 3) J (fun x hx => by
    simp_rw [hJ]
    exact measurable_normalizedUpperBlock_apply P hP ν m h h0 hx)

end SpontaneousStochasticity.Energygood
