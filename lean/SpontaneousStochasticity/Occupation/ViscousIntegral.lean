module

public import SpontaneousStochasticity.Viscous.Exist.Representative
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartResolventAlgebra
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartGreenLimit
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The mass and pointwise bounds on the viscous killed resolvent -/

public section

namespace SpontaneousStochasticity.Occupation

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set Viscous
open MarkovProcess.Semigroup

private theorem occupation_viscous_bounds {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (nu : {r : ℝ // 0 < r})
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    (F : Vec d → ℝ) (hF : Measurable F) (hF₀ : ∀ x, 0 ≤ F x) (hF₁ : ∀ x, |F x| ≤ 1) :
    let w := viscousCubeRep hg j nu hd z hr 1 zero_le_one F hF hF₁
    ∀ x, 0 ≤ w x ∧ w x ≤ 1 := by
  intro w x
  let lam : PositiveShift := ⟨1, zero_lt_one⟩
  let A := viscousAnalyticData hg j nu hd
  let hQ := viscousCube_domain z r
  have hw : w x = A.partC0Resolvent hQ lam F hF hF₁ x := by
    exact congrFun (viscousCubeRep_eq_partC0Resolvent hg j nu hd z hr lam F hF hF₁) x
  rw [hw]
  refine ⟨A.partC0Resolvent_nonneg hQ lam F hF hF₀ hF₁ x, ?_⟩
  have hb := A.abs_partC0Resolvent_le hQ lam hF zero_le_one hF₁ x
  exact (le_abs_self _).trans (by simpa only [lam, div_one] using hb)

private theorem occupation_viscous_adjoint_one {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (nu : {r : ℝ // 0 < r})
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    (F : Vec d → ℝ) (hF : Measurable F) (hF₁ : ∀ x, |F x| ≤ 1) :
    let w := viscousCubeRep hg j nu hd z hr 1 zero_le_one F hF hF₁
    let j' := killedNegateSample j
    let f₁ : Vec d → ℝ := fun _ => 1
    let h₁ : ∀ x, |f₁ x| ≤ 1 := fun _ => abs_one.le
    let w' := viscousCubeRep hg j' nu hd z hr 1 zero_le_one f₁ measurable_const h₁
    (∫ x in openCube z r, w x) = ∫ x in openCube z r, F x * w' x := by
  intro w j' f₁ h₁ w'
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let f₂ := partDatumL2 hQ hF hF₁
  let g₂ := partDatumL2 hQ measurable_const h₁
  obtain ⟨_, u, hu, hwu⟩ := viscousCubeRep_spec hg j nu hd z hr 1 zero_le_one F hF hF₁
  obtain ⟨_, v, hv, hwv⟩ := viscousCubeRep_spec hg j' nu hd z hr 1 zero_le_one f₁ measurable_const h₁
  have hf₂ : (f₂ : Vec d → ℝ) =ᵐ[volume.restrict Q] F := partDatumL2_ae hQ hF hF₁
  have hg₂ : (g₂ : Vec d → ℝ) =ᵐ[volume.restrict Q] f₁ := partDatumL2_ae hQ measurable_const h₁
  have hforward : IsScalarForcedWeakSolution
      (fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x) Q
      (fun x => f₂ x - 1 * u.toH1Function.toFun x) u.toH1Function :=
    hwu.congr_datum (hf₂.mono fun x hx => congrArg (fun b => b - 1 * u.toH1Function.toFun x) hx)
  have hrev : IsScalarForcedWeakSolution
      (fun x => nu.1 • (1 : Mat d) - anchoredStream hg j x) Q
      (fun x => g₂ x - 1 * v.toH1Function.toFun x) v.toH1Function := by
    have hc : (viscousAnalyticData hg j' nu hd).a =
        fun x => nu.1 • (1 : Mat d) - anchoredStream hg j x := by
      funext x
      rw [viscousAnalyticData_a, killed_anchoredStream_negate, sub_eq_add_neg]
    rw [← hc]
    exact hwv.congr_datum (hg₂.mono fun x hx => congrArg (fun b => b - 1 * v.toH1Function.toFun x) hx)
  have hp := killedWeak_adjoint_pairing (k := anchoredStream hg j)
    (ae_of_all _ (killed_anchoredStream_skew hg j)) f₂ g₂ u v hforward hrev
  calc
    (∫ x in Q, w x) = inner ℝ g₂ u.toH1Function.toScalarL2 := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg₂, hu, u.toH1Function.coeFn_toScalarL2] with x hx hux hL2
      have hux' : u.toH1Function.toFun x = w x := hux
      rw [Real.inner_apply, hx, hL2, hux']
      simp only [f₁, one_mul]
    _ = inner ℝ f₂ v.toH1Function.toScalarL2 := hp.symm
    _ = ∫ x in Q, F x * w' x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf₂, hv, v.toH1Function.coeFn_toScalarL2] with x hx hvx hL2
      have hvx' : v.toH1Function.toFun x = w' x := hvx
      rw [Real.inner_apply, hx, hL2, hvx', mul_comm]

/-- At unit discount, a test between zero and one supported in an open subset gives
a nonnegative Dirichlet representative of mass at most the volume of that subset. -/
theorem occupation_viscous_integral_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (nu : {r : ℝ // 0 < r})
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    (U : Set (Vec d)) (hU : IsOpen U) (hUQ : U ⊆ openCube z r)
    (f : C(Vec d, ℝ)) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, |f x| ≤ 1)
    (hfU : ∀ x ∉ U, f x = 0) :
    let Q := openCube z r
    let w := viscousCubeRep hg j nu hd z hr 1 zero_le_one f f.continuous.measurable hf₁
    (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ x ∉ Q, w x = 0) ∧
      IntegrableOn w Q ∧ (∫ x in Q, w x) ≤ (volume U).toReal := by
  intro Q w
  let hQ := viscousCube_domain z r
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hw := occupation_viscous_bounds hd hg j nu z hr f f.continuous.measurable hf₀ hf₁
  refine ⟨hw, (viscousCubeRep_spec hg j nu hd z hr 1 zero_le_one f f.continuous.measurable hf₁).1,
    (integrable_const (1 : ℝ)).mono' w.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw x).1]
        exact (hw x).2), ?_⟩
  let f₁ : Vec d → ℝ := fun _ => 1
  let h₁ : ∀ x, |f₁ x| ≤ 1 := fun _ => abs_one.le
  let w' := viscousCubeRep hg (killedNegateSample j) nu hd z hr 1 zero_le_one f₁ measurable_const h₁
  have hw' := occupation_viscous_bounds hd hg (killedNegateSample j) nu z hr f₁
    measurable_const (fun _ => zero_le_one) h₁
  have hI : IntegrableOn (fun x => f x * w' x) Q := by
    refine (integrable_const (1 : ℝ)).mono' (f.continuous.mul w'.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw' x).1]
    exact (mul_le_mul_of_nonneg_right (hf₁ x) (hw' x).1).trans
      (by rw [one_mul]; exact (hw' x).2)
  calc
    (∫ x in Q, w x) = ∫ x in Q, f x * w' x :=
      occupation_viscous_adjoint_one hd hg j nu z hr f f.continuous.measurable hf₁
    _ ≤ ∫ x in Q, U.indicator (fun _ : Vec d => (1 : ℝ)) x := by
      exact integral_mono hI ((integrable_const _).indicator hU.measurableSet) (fun x => by
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx]
          exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hf₁ x)) (hw' x).1).trans
            (by rw [one_mul]; exact (hw' x).2)
        · rw [indicator_of_notMem hx, hfU x hx, zero_mul])
    _ = (volume U).toReal := by
      rw [integral_indicator hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
        inter_eq_left.mpr hUQ, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

end SpontaneousStochasticity.Occupation
