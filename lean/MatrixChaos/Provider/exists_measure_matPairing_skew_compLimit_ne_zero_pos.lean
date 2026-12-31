module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.matPairing
import MatrixChaos.Comparisons.CompSkew.Ae
import MatrixChaos.Comparisons.CompSkew.Deconv
import MatrixChaos.Comparisons.CompSkew.Moments
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.Signed.Cond.Measurable
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_apply_zero
import MatrixChaos.Frozen.condExp_matPairing_compLimit

/-! Proof of `MatrixChaos.exists_measure_matPairing_skew_compLimit_ne_zero_pos`: Theorem 5.4(ii)
(`sections/11-pf-comparisons.tex:46`), the mgf route. If all the skew pairings vanish almost surely,
the (e.comp.cond) at `s = 1` gives `∫ (𝖯_τ ζ) f = 0` almost surely, for `f = J : E_1` and every
mollifier `ζ` centred at a point of a countable dense set. Then `𝖯_τ f = 0` (continuity), the
Laplace transform of `e^{-|y|²/(2τ)} f` vanishes, and `f = 0`; but `J : E_1(0)` has the law of
`J : 𝐅_γ`, whose second moment is positive. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem exists_measure_matPairing_skew_compLimit_ne_zero_pos (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (hJ0 : J ≠ 0) :
    ∃ ζ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      0 < P {ω | matPairing (fun i j => J i j • ζ) (M ω) ≠ 0} := by
  by_contra hcon
  have hz : ∀ ζ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      P {ω | matPairing (fun i j => J i j • ζ) (M ω) ≠ 0} = 0 := fun ζ =>
    nonpos_iff_eq_zero.1 (not_lt.1 fun h => hcon ⟨ζ, h⟩)
  have hσ := (IsIsotropicDivFreeCov.apply_zero hd hQ).2
  set c : ℝ := Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * ((1 : ℝ≥0) : ℝ))) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  set f : Ω → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ω y => ∑ i, ∑ j, J i j * compE φ 0 1 ω y i j with hf
  -- Step A: the conditional expectation
  have hA : ∀ ζ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ∀ᵐ ω ∂P, ∫ y, gaussSmooth ζ c y * f ω y = 0 := by
    intro ζ
    have h0 : (fun ω => matPairing (fun i j => J i j • ζ) (M ω)) =ᵐ[P] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hz ζ)] with ω hω
      simpa using hω
    have h1 := condExp_matPairing_compLimit hd hQ hW hγ hφ hM (s := 1) one_pos
      (fun i j => J i j • ζ)
    filter_upwards [h1, condExp_congr_ae (m := compSigma P W 0 1) h0] with ω hω1 hω2
    rw [hω2, condExp_zero, Pi.zero_apply] at hω1
    refine Eq.trans ?_ hω1.symm
    unfold funPairing
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [frob_eq_sum_entries, Matrix.of_apply, hf, gaussSmooth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs : ∀ w, (J i j • ζ) w = J i j * ζ w := fun w => by simp
    simp only [hs, integral_const_mul, ← hc]
    ring
  obtain ⟨⟨C, hC⟩, hpos⟩ := exists_integral_abs_compE_skew_le hd hQ hW hγ hφ hJ hJ0
  have hfm : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => f p.1 p.2) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (measurable_prod_compE hd hQ hW hφ continuous_const 1 i j).const_mul _
  have hB := ae_integrable_gaussWeight_mul (P := P) (f := f) hc0 hfm (fun y => (hC y).1)
    fun y => (hC y).2
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  have hCa : ∀ᵐ ω ∂P, ∀ c' ∈ D, ∀ n : ℕ, ∫ y, gaussSmooth (mollifier n c') c y * f ω y = 0 := by
    rw [ae_ball_iff hDc]
    intro c' _
    rw [ae_all_iff]
    exact fun n => hA (mollifier n c')
  have hf0 : ∀ᵐ ω ∂P, f ω 0 = 0 := by
    filter_upwards [hB, hCa] with ω hB' hC'
    have hfc : Continuous (f ω) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_compE_apply hφ ω i j).const_mul _
    exact congrFun (eq_zero_of_integral_gaussSmooth_mollifier hc0 hfc hB' hDd hC') 0
  refine hpos.ne' ?_
  have h2 : ∀ᵐ ω ∂P, (∑ i, ∑ j, J i j * compE φ 0 1 ω 0 i j) ^ 2 = 0 :=
    hf0.mono fun ω h => by rw [show (∑ i, ∑ j, J i j * compE φ 0 1 ω 0 i j) = f ω 0 from rfl, h]; simp
  rw [integral_congr_ae h2, integral_zero]

end MatrixChaos.Provider
