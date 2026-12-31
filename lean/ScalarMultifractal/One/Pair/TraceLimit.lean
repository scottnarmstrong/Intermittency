module

public import IntermittentField.Inviscid.Measure.Interior.Quad
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Levels.Parent.Viscous
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Frozen.vecDot_energyTensor
import IntermittentField.Inviscid.Measure.Assembly.Polar
import Mathlib.MeasureTheory.Measure.Portmanteau
import ScalarMultifractal.Dimension.Local.Setting.Objects
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
import ScalarMultifractal.One.Pair.Common

/-! # The energies of the cells at zero viscosity (Section 14.1, Step 2e)

Source: `sections/14b-one.tex:101`, "hence also the restrictions to closed cells converge". If the
viscous energy measures of one realization converge weakly along a sequence, then so do the energies
of the cubes with a null boundary. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace ScalarMultifractal.One.Pair

open Levels.Parent Dimension.Local

/-- Weak convergence of finite measures gives the convergence of the masses of the sets with a null
boundary. -/
theorem tendsto_measureReal_of_null_frontier {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {m : ℕ → Measure X} {m₀ : Measure X} [∀ n, IsFiniteMeasure (m n)]
    [IsFiniteMeasure m₀]
    (h : ∀ f : X →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, f x ∂m n) atTop (𝓝 (∫ x, f x ∂m₀))) {E : Set X}
    (hE : MeasurableSet E) (hE0 : m₀ (frontier E) = 0) :
    Tendsto (fun n ↦ (m n).real E) atTop (𝓝 (m₀.real E)) := by
  let ms (n : ℕ) : FiniteMeasure X := ⟨m n, inferInstance⟩
  let μ₀ : FiniteMeasure X := ⟨m₀, inferInstance⟩
  have hlim : Tendsto ms atTop (𝓝 μ₀) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 h
  have hcl {F : Set X} (hF : IsClosed F) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, (m n).real F < m₀.real F + ε := by
    have h1 : limsup (fun n ↦ m n F) atTop ≤ m₀ F :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hlim hF
    have h2 : m₀ F < ENNReal.ofReal (m₀.real F + ε) := by
      rw [← ofReal_measureReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    filter_upwards [eventually_lt_of_limsup_lt (h1.trans_lt h2)] with n hn
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn
  have huniv : Tendsto (fun n ↦ (m n).real univ) atTop (𝓝 (m₀.real univ)) := by
    simpa using h (BoundedContinuousFunction.const X 1)
  have hE1 : m₀.real (closure E) = m₀.real E := by
    refine congrArg ENNReal.toReal (le_antisymm ?_ (measure_mono subset_closure))
    rw [closure_eq_self_union_frontier]
    exact (measure_union_le _ _).trans_eq (by rw [hE0, add_zero])
  have hE2 : m₀.real (closure Eᶜ) = m₀.real Eᶜ := by
    refine congrArg ENNReal.toReal (le_antisymm ?_ (measure_mono subset_closure))
    rw [closure_eq_self_union_frontier, frontier_compl]
    exact (measure_union_le _ _).trans_eq (by rw [hE0, add_zero])
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hcl isClosed_closure hε, hcl (F := closure Eᶜ) isClosed_closure (half_pos hε),
    Metric.tendsto_nhds.1 huniv (ε / 2) (half_pos hε)] with n h1 h2 h3
  have h4 := measureReal_add_measureReal_compl (μ := m n) hE
  have h5 := measureReal_add_measureReal_compl (μ := m₀) hE
  have h6 : (m n).real E ≤ (m n).real (closure E) := measureReal_mono subset_closure
  have h7 : (m n).real Eᶜ ≤ (m n).real (closure Eᶜ) := measureReal_mono subset_closure
  rw [Real.dist_eq, abs_lt] at *
  constructor <;> linarith [h3.1]

variable {d : ℕ} [NeZero d]

/-- The entries on the diagonal of the viscous integrals. -/
theorem integral_mul_energyDensity (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (G : Vec d → ℝ) (a : Fin d) :
    ∫ y in cube 0 0, G y * energyDensity { M with nu := ν.1, nu_pos := ν.2 } ω (Pi.single a 1) y =
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivmeasC_A M ν ω G a a := by
  have hσ : 0 < sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := (Annealed.sigmaBar _ 0).2
  rw [ivmeasC_A_apply, ← mul_assoc, mul_div_cancel₀ _ hσ.ne', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have : ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a a =
      vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
        (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0 y) := rfl
  change G y * (ν.1 * _) = ν.1 * (G y * _)
  rw [this, mul_left_comm]

private theorem integral_slopeViscousMeasure (M : ABKModel d) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) (G : Vec d → ℝ) (a : Fin d) :
    ∫ y, G y ∂slopeViscousMeasure { M with nu := ν.1, nu_pos := ν.2 } ω (Pi.single a 1) =
      ivmeasC_A M ν ω G a a := by
  set M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hM'
  have hσ : 0 < sigmaBar M' 0 := (Annealed.sigmaBar _ 0).2
  have hi : AEMeasurable (fun x ↦ ENNReal.ofReal ((sigmaBar M' 0)⁻¹ * energyDensity M' ω (Pi.single a 1) x))
      (volume.restrict (cube 0 0)) :=
    ((integrableOn_energyDensity M' ω (Pi.single a 1)).const_mul _).aemeasurable.ennreal_ofReal
  have h := integral_mul_energyDensity M ν ω G a
  rw [← hM'] at h
  rw [slopeViscousMeasure, integral_withDensity_eq_integral_toReal_smul₀ hi
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← inv_mul_cancel_left₀ hσ.ne' (ivmeasC_A M ν ω G a a), ← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hσ.le) (energyDensity_nonneg M' ω _ y))]
  ring

omit [NeZero d] in
/-- The integrals against `τ = tr A`. -/
theorem integral_traceMeasure {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hs : ∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0))) {g : Vec d → ℝ}
    (hg : Continuous g) :
    ∫ x, g x ∂traceMeasure A hA = ∑ a, (∫ᵛ x, g x ∂•A : Mat d) a a := by
  have he (B : Mat d) (a : Fin d) : vecDot (Pi.single a 1) (matVecMul B (Pi.single a 1)) = B a a := by
    simp [vecDot, matVecMul, Pi.single_apply]
  rw [Dimension.Measures.traceMeasure_eq_sum_slopeEnergyMeasure hA (EuclideanSpace.basisFun (Fin d) ℝ),
    Measure.sum_fintype, integral_finsetSum_measure fun a _ ↦ integrable_slopeEnergyMeasure hA hs _ hg]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
  exact (integral_slopeEnergyMeasure hA hs _ hg).trans (he _ a)

/-- The trace of a set in `D` as a real integral. -/
theorem viscousMeasure_none_apply (M : ABKModel d) (ω : ℤ → ShellField d) {E : Set (Vec d)}
    (hE : MeasurableSet E) (hED : E ⊆ cube 0 0) :
    viscousMeasure M ω none E = ENNReal.ofReal (sigmaBar M 0)⁻¹ *
      ∑ a : Fin d, ENNReal.ofReal (∫ x in E, energyDensity M ω (Pi.single a 1) x) := by
  rw [viscousMeasure, Measure.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [slopeViscousMeasure_apply M ω _ hE hED, ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_energyDensity M ω _).mono_set hED)
    (.of_forall fun x ↦ energyDensity_nonneg M ω _ x)]

/-- The trace of a set in `D` by its energy tensor. -/
theorem viscousMeasure_none_eq_trace (M : ABKModel d) (ω : ℤ → ShellField d) {E : Set (Vec d)}
    (hE : MeasurableSet E) (hED : E ⊆ cube 0 0) :
    viscousMeasure M ω none E = volume E * ENNReal.ofReal (Matrix.trace (energyTensor M 0 E ω)) := by
  have hσ : 0 ≤ (sigmaBar M 0)⁻¹ := inv_nonneg.2 (Annealed.sigmaBar M 0).2.le
  have hfin : volume E ≠ ∞ := ((measure_mono hED).trans_lt (cube_isDomain 0 0).2.1.measure_lt_top).ne
  have h0 (a : Fin d) : 0 ≤ volumeAverage E (energyDensity M ω (Pi.single a 1)) :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun x ↦ energyDensity_nonneg M ω _ x)
  rw [viscousMeasure_none_apply M ω hE hED, ← windowEnergyTensor_zero, trace_windowEnergyTensor,
    ENNReal.ofReal_mul hσ, mul_left_comm]
  refine congrArg _ ?_
  refine Eq.trans ?_ (congrArg (volume E * ·)
    (ENNReal.ofReal_sum_of_nonneg fun a _ ↦ h0 a)).symm
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_ne (volume E) 0 with h | h
  · rw [h, zero_mul, setIntegral_measure_zero _ h, ENNReal.ofReal_zero]
  · nth_rw 1 [← ENNReal.ofReal_toReal hfin]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, volumeAverage,
      mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.2 ⟨h, hfin⟩)]

/-- The energy of a cube in terms of the energy tensor. -/
theorem viscousMeasure_none_cube (M : ABKModel d) (ω : ℤ → ShellField d) {q : Vec d} {k : ℤ}
    (hQ : cube q k ⊆ cube 0 0) : (viscousMeasure M ω none).real (cube q k) =
      (volume (cube q k)).toReal * Matrix.trace (energyTensor M 0 (cube q k) ω) := by
  rw [measureReal_def, viscousMeasure_none_eq_trace M ω (measurableSet_cube q k) hQ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ Matrix.trace (energyTensor M 0 _ ω) from trace_windowEnergyTensor_nonneg M 0 0 _ ω)]

/-- **Convergence of the energies of the cubes** with a null boundary. -/
theorem tendsto_viscousMeasure_cube (M : ABKModel d) {ν : ℕ → {v : ℝ // 0 < v}} {ω : ℤ → ShellField d}
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hs : ∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0)))
    (hconv : ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ x, χ x ∂•A)))
    {E : Set (Vec d)} (hE : MeasurableSet E) (hE0 : traceMeasure A hA (frontier E) = 0) :
    Tendsto (fun n ↦ (viscousMeasure { M with nu := (ν n).1, nu_pos := (ν n).2 } ω none).real E) atTop
      (𝓝 ((traceMeasure A hA).real E)) := by
  refine tendsto_measureReal_of_null_frontier (fun f ↦ ?_) hE hE0
  have h (n : ℕ) : ∫ x, f x ∂viscousMeasure { M with nu := (ν n).1, nu_pos := (ν n).2 } ω none =
      ∑ a, ivmeasC_A M (ν n) ω f a a := by
    change ∫ x, f x ∂∑ a, slopeViscousMeasure { M with nu := (ν n).1, nu_pos := (ν n).2 } ω
      (Pi.single a 1) = _
    rw [integral_finsetSum_measure fun a _ ↦ f.integrable _]
    exact Finset.sum_congr rfl fun a _ ↦ integral_slopeViscousMeasure M (ν n) ω f a
  simp only [h]
  rw [integral_traceMeasure hA hs f.continuous]
  exact tendsto_finsetSum _ fun a _ ↦
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hconv f f.continuous) a) a

end ScalarMultifractal.One.Pair
