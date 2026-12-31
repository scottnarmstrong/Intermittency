module

public import IntermittentField.Inviscid.Measure.Interior.Quad
public import IntermittentField.Inviscid.Scaling.Viscosity
public import ScalarMultifractal.ExceptionalLeaves.Transfer
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Levels.Parent.Viscous
public import ScalarMultifractal.One.Blocks.FreshEnv
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Inviscid.MeasureProps.Props.Approx
import LagrangianIntermittency.Brownian.Gauss.Project
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
import QuenchedIntermittency.Zero.Limits.Matrix
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.One.Pair.Common
import ScalarMultifractal.One.Pair.TraceLimit

/-! # A doubling cell at zero viscosity (Section 14.1, Steps 6d and 6e)

Source: `sections/14b-one.tex:185-209`. If the upper bound of (e.one3.star) holds in a cell `I` for
infinitely many viscosities of the sequence, then the energy measure `τ` of `ω` satisfies
`τ(E ∩ I) ≤ τ(I) (K τ'(Ψ⁻¹ E) + δ)` for all Borel sets `E`, where `τ'` is the energy measure of the
environment of the window of the copy and `Ψ` the similarity of the window. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Doubling

open Blocks Levels.Parent ExceptionalLeaves

variable {d : ℕ}

/-- The similarity `Ψ(z) = x + 3^m z` from the unit cube to the window `x + □_m`. -/
@[expose] noncomputable def zoom (x : Vec d) (m : ℤ) (z : Vec d) : Vec d := x + (3 : ℝ) ^ m • z

theorem continuous_zoom (x : Vec d) (m : ℤ) : Continuous (zoom x m) := by
  unfold zoom
  fun_prop

private theorem zoom_sub (x : Vec d) (m : ℤ) (y : Vec d) : zoom x m ((3 : ℝ) ^ (-m) • (y - x)) = y := by
  rw [zoom, smul_smul, ← zpow_add₀ three_ne_zero, add_neg_cancel, zpow_zero, one_smul, add_sub_cancel]

variable [NeZero d]

omit [NeZero d] in
/-- The trace of the matrix `ivmeasC_A` bounds the weighted energies of the affine solutions. -/
private theorem quad_le_trace {A : Mat d} (hA : A.PosSemidef) (ζ : Vec d) :
    vecDot ζ (matVecMul A ζ) ≤ vecNorm ζ ^ 2 * Matrix.trace A := by
  by_cases h0 : ζ = 0
  · subst h0
    have : vecNorm (0 : Vec d) ^ 2 = 0 := by rw [vecNorm_sq_eq_vecNormSq, vecNormSq_eq_zero_iff]
    rw [this, zero_mul]
    simp [vecDot]
  · have h1 := (Zero.qizero_quad_bounds hA (LagrangianIntermittency.Brownian.llgauss_vecNorm_inv_smul h0)).2
    have hn : 0 < vecNorm ζ := lt_of_le_of_ne (vecNorm_nonneg _)
      (LagrangianIntermittency.Brownian.llgauss_vecNorm_ne_zero h0).symm
    have h2 : vecDot ((vecNorm ζ)⁻¹ • ζ) (matVecMul A ((vecNorm ζ)⁻¹ • ζ)) =
        (vecNorm ζ ^ 2)⁻¹ * vecDot ζ (matVecMul A ζ) := by
      simp only [vecDot, matVecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [← inv_pow]; ring
    rwa [h2, inv_mul_le_iff₀ (by positivity)] at h1

/-- **The upper bound of (e.one3.star) at zero viscosity.** The hypothesis `hle` is the bound of Step 6d
for infinitely many viscosities; `hunits` are the units of the window of the copy `η`. -/
theorem measureReal_doubling_le (M : ABKModel d) {ν : ℕ → {v : ℝ // 0 < v}} {ω η : ℤ → ShellField d}
    {A A' : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hA' : ∀ E, MeasurableSet E → (A' E).PosSemidef)
    (hs : ∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0)))
    (hs' : ∀ E, MeasurableSet E → A' E = A' (E ∩ closure (cube (0 : Vec d) 0)))
    {x : Vec d} {l : ℤ} (hI : cube x l ⊆ cube 0 0)
    (hconv : ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ y, χ y ∂•A)))
    (hconv' : ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ivscale_viscosity M.gamma (l + 2) (ν n))
        (freshEnv M.gamma x (l + 2) η) χ) atTop (𝓝 (∫ᵛ y, χ y ∂•A')))
    (hunits : ∀ (v : {v : ℝ // 0 < v}) (χ : Vec d → ℝ), Continuous χ → ∀ ζ : Vec d,
      v.1 * ∫ y in cube x (l + 2), χ ((3 : ℝ) ^ (-(l + 2)) • (y - x)) * vecNormSq
          (solutionGrad (cube x (l + 2)) (cube_isDomain x (l + 2)) (coeffField v.1 (l + 2) η)
            (coeffField_isUniformlyElliptic v.2 (l + 2) η (cube_isDomain x (l + 2)).2.1) ζ 0 y) =
        sigmaBar { M with nu := v.1, nu_pos := v.2 } (l + 2) * (volume (cube x (l + 2))).toReal *
          vecDot ζ (matVecMul (ivmeasC_A M (ivscale_viscosity M.gamma (l + 2) v)
            (freshEnv M.gamma x (l + 2) η) χ) ζ))
    (hface : traceMeasure A hA (frontier (cube x l)) = 0) {K δ : ℝ} (hK : 0 ≤ K)
    (hle : ∃ᶠ n in atTop, ∀ χ : Vec d → ℝ, Continuous χ → (∀ y, χ y ∈ Icc 0 1) → ∀ T : ℝ, 0 ≤ T →
      (∀ ζ : Vec d, ∫ y in cube x (l + 2), χ y *
          affineEnergy { M with nu := (ν n).1, nu_pos := (ν n).2 } x (l + 2) ζ η y ≤
        sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } (l + 2) *
          (volume (cube x (l + 2))).toReal * (vecNorm ζ ^ 2 * T)) →
      ∑ a, ∫ y in cube x l, χ y *
          energyDensity { M with nu := (ν n).1, nu_pos := (ν n).2 } ω (Pi.single a 1) y ≤
        sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } 0 * ((volume (cube x l)).toReal *
          Matrix.trace (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0 (cube x l) ω)) *
          (K * T + δ))
    {E : Set (Vec d)} (hE : MeasurableSet E) :
    (traceMeasure A hA).real (E ∩ cube x l) ≤ (traceMeasure A hA).real (cube x l) *
      (K * (traceMeasure A' hA').real (zoom x (l + 2) ⁻¹' E) + δ) := by
  have hz := (continuous_zoom x (l + 2)).measurable
  set t := (traceMeasure A hA).real (cube x l)
  suffices htest : ∀ χ : Vec d → ℝ, Continuous χ → (∀ y, χ y ∈ Icc 0 1) → (∀ y ∉ cube x l, χ y = 0) →
      ∫ y, χ y ∂traceMeasure A hA ≤
        t * K * ∫ y, χ y ∂(traceMeasure A' hA').map (zoom x (l + 2)) + t * δ by
    have h := Pair.measureReal_inter_le (cube_isDomain x l).1 (mul_nonneg measureReal_nonneg hK) htest hE
    rw [map_measureReal_apply hz hE] at h
    exact h.trans_eq (by ring)
  intro χ hχ hχ01 hχ0
  have hχz : Continuous fun z ↦ χ (zoom x (l + 2) z) := hχ.comp (continuous_zoom x (l + 2))
  rw [integral_map hz.aemeasurable hχ.aestronglyMeasurable, Pair.integral_traceMeasure hA hs hχ,
    Pair.integral_traceMeasure hA' hs' hχz]
  have hdiag {B : ℕ → Mat d} {B₀ : Mat d} (h : Tendsto B atTop (𝓝 B₀)) :
      Tendsto (fun n ↦ ∑ a, B n a a) atTop (𝓝 (∑ a, B₀ a a)) :=
    tendsto_finsetSum _ fun a _ ↦ tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h a) a
  have l1 := hdiag (hconv χ hχ)
  have l2 := hdiag (hconv' _ hχz)
  have l3 := Pair.tendsto_viscousMeasure_cube M hA hs hconv (measurableSet_cube x l) hface
  have l4 := l3.mul ((l2.const_mul K).add_const δ)
  have hlim := le_of_tendsto_of_frequently (b := 0) (l1.sub l4) (hle.mono fun n hn ↦ ?_)
  · linarith
  have hσ (m : ℤ) : 0 < sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } m :=
    (Annealed.sigmaBar _ m).2
  have hpsd := ivprop_A_posSemidef M (ivscale_viscosity M.gamma (l + 2) (ν n))
    (freshEnv M.gamma x (l + 2) η) hχz fun z ↦ (hχ01 _).1
  have h1 := hn χ hχ hχ01 _ hpsd.trace_nonneg fun ζ ↦ ?_
  · have h2 : ∑ a, ∫ y in cube x l, χ y *
        energyDensity { M with nu := (ν n).1, nu_pos := (ν n).2 } ω (Pi.single a 1) y =
        sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } 0 * ∑ a, ivmeasC_A M (ν n) ω χ a a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Pair.integral_mul_energyDensity]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_cube 0 0) hI ?_).symm
      exact fun y hy ↦ by rw [hχ0 y hy.2, zero_mul]
    rw [h2, mul_assoc] at h1
    have h3 := le_of_mul_le_mul_left h1 (hσ 0)
    rw [← Pair.viscousMeasure_none_cube _ ω hI] at h3
    exact sub_nonpos.2 h3
  · have h2 := hunits (ν n) _ hχz ζ
    simp only [zoom_sub] at h2
    have h3 : ∫ y in cube x (l + 2), χ y *
        affineEnergy { M with nu := (ν n).1, nu_pos := (ν n).2 } x (l + 2) ζ η y = _ :=
      Eq.trans (by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun y ↦ by simp only [affineEnergy]; ring)) h2
    rw [h3]
    exact mul_le_mul_of_nonneg_left (quad_le_trace hpsd ζ)
      (mul_nonneg (hσ _).le ENNReal.toReal_nonneg)

end ScalarMultifractal.One.Doubling
