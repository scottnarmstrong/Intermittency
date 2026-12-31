module

public import SpontaneousStochasticity.Contain.Oscillation
public import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Contain.Equation
import SpontaneousStochasticity.Contain.HalfCube
import SpontaneousStochasticity.Contain.DecayArithmetic
import SpontaneousStochasticity.Contain.MoserLocal
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Viscous.Data.Series
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction

/-! # Discounted exits from a cube -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open DivergenceFormProcess.Form
open scoped ENNReal

variable {d : ℕ}

private theorem containment_ball_inside_half_cube (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z (r / 3)) :
    euclideanBall x (2 * (r / 24)) ⊆ openCube z (r / 2) := by
  intro y hy
  rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z (by positivity)] at hx ⊢
  have hx' := Metric.mem_ball.mp hx
  have hy' := Metric.mem_ball.mp (euclideanBall_subset_metricBall (by positivity) hy)
  exact Metric.mem_ball.mpr (by linarith only [hx', hy', dist_triangle y x z])

private theorem containment_half_cube_subset (z : Vec d) {r : ℝ} (hr : 0 < r) :
    openCube z (r / 2) ⊆ openCube z r := by
  rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z (half_pos hr),
    SpontaneousStochasticity.Classical.openCube_eq_supBall z hr]
  exact Metric.ball_subset_ball (by linarith)

private theorem containment_ball_mass_normalized (z x : Vec d) {r : ℝ}
    (hr : 0 < r) (hx : x ∈ openCube z (r / 3)) (u : H1Function (openCube z r))
    (N : ℕ)
    (hE : (∫ y in openCube z (r / 2), u.toFun y ^ 2) ≤ (5 : ℝ)⁻¹ ^ N * r ^ d) :
    Real.sqrt (((r / 24) ^ d)⁻¹ * ∫ y in euclideanBall x (2 * (r / 24)), u.toFun y ^ 2) ≤
      Real.sqrt ((24 : ℝ) ^ d) * Real.sqrt ((5 : ℝ)⁻¹ ^ N) := by
  let V := euclideanBall x (2 * (r / 24))
  have hsub := containment_ball_inside_half_cube z hr hx
  have hi : (∫ y in V, u.toFun y ^ 2) ≤ ∫ y in openCube z (r / 2), u.toFun y ^ 2 :=
    setIntegral_mono_set
      (u.memL2.integrable_sq.mono_measure
        (Measure.restrict_mono (containment_half_cube_subset z hr) le_rfl))
      (Filter.Eventually.of_forall fun y => sq_nonneg (u.toFun y))
      (Filter.Eventually.of_forall hsub)
  have hscale : (((r / 24) ^ d)⁻¹ * r ^ d) = (24 : ℝ) ^ d := by
    rw [div_pow, inv_div, div_mul_cancel₀ _ (pow_pos hr _).ne']
  calc
    _ ≤ Real.sqrt ((((r / 24) ^ d)⁻¹) * ((5 : ℝ)⁻¹ ^ N * r ^ d)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hi.trans hE) (by positivity))
    _ = _ := by
      rw [show (((r / 24) ^ d)⁻¹) * ((5 : ℝ)⁻¹ ^ N * r ^ d) =
          ((((r / 24) ^ d)⁻¹) * r ^ d) * (5 : ℝ)⁻¹ ^ N by ring, hscale, Real.sqrt_mul (by positivity)]

/-- The paper's containment bound on the continuous representative of the
unit-load killed resolvent, for both signs of the anchored stream. -/
theorem containment_discounted_exit_of_rep (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
        {nu lam r : ℝ}, 0 < nu → 0 < lam → 0 < r → ∀ (z : Vec d) (negative : Bool),
      let Q := openCube z r
      let k := if negative then -anchoredStream hgamma j else anchoredStream hgamma j
      let A := nu + (streamOscillation Q (anchoredStream hgamma j)).toReal
      ∀ {u : H10Function Q},
      IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q
        (fun x => 1 - lam * u.toH1Function.toFun x) u.toH1Function →
      ∀ v : C(closure Q, ℝ),
      (∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q, u.toH1Function.toFun x = v ⟨x, hx⟩) →
      ∀ (x : Vec d) (hx : x ∈ openCube z (r / 3)),
        1 - lam * v ⟨x, subset_closure (by
          change x ∈ openCube z r
          rw [openCube, Set.mem_pi] at hx ⊢
          intro i hi
          obtain ⟨hl, hh⟩ := hx i hi
          exact ⟨by linarith, by linarith⟩)⟩ ≤
        C * (A / nu) ^ C * Real.exp (-(r * Real.sqrt (nu * lam) / (C * A))) := by
  obtain ⟨B, S, hB, _, hMax⟩ := containment_exists_local_maximum d hd
  let K := Real.sqrt ((24 : ℝ) ^ d)
  have hK0 : 0 < K := Real.sqrt_pos.2 (pow_pos (by norm_num) _)
  obtain ⟨C, hC, hExp⟩ := containment_exists_exp_bound (B * K) S (mul_pos hB hK0)
  refine ⟨C, hC, ?_⟩
  intro gamma hgamma j nu lam r hnu hlam hr z negative Q k A u hu v hv x hx
  let a := fun y => nu • (1 : Mat d) + (k y - k z)
  have hAc : nu ≤ A := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hA := hnu.trans_le hAc
  have hkc : Continuous k := by
    cases negative
    · exact Viscous.anchoredStream_continuous hgamma j
    · exact (Viscous.anchoredStream_continuous hgamma j).neg
  have hac : Continuous a := continuous_const.add (hkc.sub continuous_const)
  obtain ⟨w, hw, _, hw01, hweak, hbound, hquad⟩ :=
    containment_discounted_equation hgamma j hnu hlam hr z negative u hu
  let N := ⌊r * Real.sqrt (nu * lam) / (8 * A)⌋₊
  let ρ := r / 24
  let V := euclideanBall x (2 * ρ)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hV : V ⊆ Q := (containment_ball_inside_half_cube z hr hx).trans
    (containment_half_cube_subset z hr)
  classical
  let W (y : Vec d) := if hy : y ∈ closure Q then 1 - lam * v ⟨y, hy⟩ else 0
  have hWapp (y : Vec d) (hy : y ∈ closure Q) : W y = 1 - lam * v ⟨y, hy⟩ :=
    dite_eq_left hy
  have hW : ContinuousOn W V := by
    rw [continuousOn_iff_continuous_domRestrict]
    let inc : V → closure Q := fun y => ⟨y.1, subset_closure (hV y.2)⟩
    have hi : Continuous inc := continuous_subtype_val.subtype_mk _
    have hcont : Continuous (fun y : V => 1 - lam * v (inc y)) :=
      continuous_const.sub (continuous_const.mul (v.continuous.comp hi))
    apply hcont.congr
    intro y
    change 1 - lam * v (inc y) = W y.1
    exact (hWapp y.1 (subset_closure (hV y.2))).symm
  have hwW : w.toFun =ᵐ[volume.restrict V] W := by
    have he := (ae_mono (Measure.restrict_mono hV le_rfl)) hv
    filter_upwards [he, ae_restrict_mem (isOpen_euclideanBall x (2 * ρ)).measurableSet] with y hy hyV
    have hyQ := subset_closure (hV hyV)
    rw [hw y, hy hyQ, hWapp y hyQ]
  let wV := w.restrict (isOpen_euclideanBall x (2 * ρ)) hV
  have hwV : IsScalarForcedWeakSolution a V (fun y => -(lam * wV.toFun y)) wV :=
    hweak.restrictSubset (isOpen_euclideanBall x (2 * ρ)) hV
  have hwNon : ∀ᵐ y ∂volume.restrict V, 0 ≤ wV.toFun y ∧ wV.toFun y ≤ 1 :=
    (ae_mono (Measure.restrict_mono hV le_rfl)) hw01
  have hwSub := containment_subsolution_of_discounted_eq hlam.le hwV
    (hwNon.mono fun _ hy => hy.1)
  have hp := hMax x hρ hnu hAc hac.measurable
    (fun y hy => hbound y (hV hy)) (fun y hy p => hquad y p) (u := wV) hwSub
    zero_le_one hwNon hW hwW x
    (by change euclideanSqDist x x < ρ ^ 2; rw [euclideanSqDist_self]; positivity)
  have hE := containment_half_cube_mass z hr hnu hlam hA hweak hw01 hbound
    (fun y _ => hquad y)
  have hm := containment_ball_mass_normalized z x hr hx w N hE
  have hT : 0 ≤ r * Real.sqrt (nu * lam) / A := by positivity
  have hN : ⌊(r * Real.sqrt (nu * lam) / A) / 8⌋₊ = N := by
    dsimp only [N]
    rw [div_div, mul_comm A]
  have hprice := hExp (K := A / nu) (T := r * Real.sqrt (nu * lam) / A)
    ((le_div_iff₀ hnu).2 (by simpa only [one_mul] using hAc)) hT
  rw [hN] at hprice
  have hxV : x ∈ V := by
    change euclideanSqDist x x < (2 * ρ) ^ 2
    rw [euclideanSqDist_self]
    positivity
  have hxQ := subset_closure (hV hxV)
  change 1 - lam * v ⟨x, hxQ⟩ ≤ _
  calc
    _ = W x := (hWapp x hxQ).symm
    _ ≤ |W x| := le_abs_self _
    _ ≤ _ := hp.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_)
  rw [show B * (A / nu) ^ S * (K * Real.sqrt ((5 : ℝ)⁻¹ ^ N)) =
    B * K * (A / nu) ^ S * Real.sqrt ((5 : ℝ)⁻¹ ^ N) by ring]
  exact hprice.trans_eq (by rw [neg_div, div_div, mul_comm A])

end SpontaneousStochasticity.Contain
