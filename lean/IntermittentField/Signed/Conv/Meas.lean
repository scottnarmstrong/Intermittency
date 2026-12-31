module

public import IntermittentField.Signed.Conv.Cont
import IntermittentField.Inviscid.Bridge.Measurability
import IntermittentField.Inviscid.Uniqueness.Pairing
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# Measurability of `ω ↦ ⟨Φ, 𝟙_D J^ν_0⟩`

`sections/07-inviscid.tex:170-172`. For `ν > 0` and a continuous weight `f`, `ω ↦ ∫_D f (J^ν_0)_{ik}` is measurable:
the gradient entry is a continuous image of the zero-trace correction, which is jointly strongly measurable
(`ivbridge_measurable_solution`), and the integral against the bounded weight is a continuous linear functional of the
`L²` class.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `ω ↦ ∫_D f (J^ν_0)_{ik}` is measurable for `f ∈ L^∞(D)`. -/
theorem sgconv_measurable_integral [NeZero d] {ν : ℝ} (hν : 0 < ν) {f : Vec d → ℝ}
    (hfm : MemLp f ∞ (volume.restrict (cube (0 : Vec d) 0))) (i k : Fin d) :
    Measurable fun ω : ℤ → ShellField d ↦ ∫ x in cube (0 : Vec d) 0, f x * gradMatrix hν 0 ω x i k := by
  let U := cube (0 : Vec d) 0
  have hU := cube_isDomain (0 : Vec d) 0
  let μ : Measure (Vec d) := volumeMeasureOn U
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have ha (ω : ℤ → ShellField d) := coeffField_isUniformlyElliptic hν 0 ω hU.2.1
  let w (k : Fin d) (ω : ℤ → ShellField d) := solutionZeroTrace U hU (coeffField ν 0 ω) (ha ω)
    (Pi.single k 1) 0
  have hw0 (k : Fin d) : StronglyMeasurable ((fun p : {v : ℝ // 0 < v} × (ℤ → ShellField d) ↦
      solutionZeroTrace U hU (coeffField p.1.1 0 p.2)
        (coeffField_isUniformlyElliptic p.1.2 0 p.2 hU.2.1) (Pi.single k 1) 0) ∘
      fun ω : ℤ → ShellField d ↦ ((⟨ν, hν⟩ : {v : ℝ // 0 < v}), ω)) :=
    (ivbridge_measurable_solution (d := d) 0 (Pi.single k 1)).comp_measurable
      (measurable_const.prodMk measurable_id)
  have hw (k : Fin d) : StronglyMeasurable (w k) := hw0 k
  let T (i : Fin d) : ZeroTraceSobolev U →L[ℝ] Lp ℝ 2 μ :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).compLpL 2 μ).comp
      (hilbertVectorL2ToVectorL2 (U := U))).comp ZeroTraceSobolev.gradient
  let ℓ (k i : Fin d) (ω : ℤ → ShellField d) : Lp ℝ 2 μ :=
    (memLp_const ((Pi.single k 1 : Vec d) i)).toLp _ + T i (w k ω)
  have hℓ : StronglyMeasurable (ℓ k i) :=
    stronglyMeasurable_const.add ((T i).continuous.comp_stronglyMeasurable (hw k))
  have hae (ω) : ℓ k i ω =ᵐ[μ] fun x ↦ gradMatrix hν 0 ω x i k := by
    filter_upwards [Lp.coeFn_add ((memLp_const ((Pi.single k 1 : Vec d) i)).toLp _) (T i (w k ω)),
      MemLp.coeFn_toLp (memLp_const ((Pi.single k 1 : Vec d) i)),
      ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d ↦ ℝ) i) (hilbertVectorL2ToVectorL2 (U := U)
          (ZeroTraceSobolev.gradient (w k ω)))] with x h1 h2 h3
    have h3' : (T i (w k ω) : Vec d → ℝ) x = _ := h3
    refine h1.trans ?_
    rw [Pi.add_apply, h2, h3']
    rfl
  let one : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp _
  have h1 : ∀ᵐ x ∂μ, one x = 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have key : (fun ω : ℤ → ShellField d ↦ ∫ x in cube (0 : Vec d) 0, f x * gradMatrix hν 0 ω x i k) =
      fun ω ↦ ∫ x, f x * (ℓ k i ω x * one x) ∂μ := by
    funext ω
    refine integral_congr_ae ?_
    filter_upwards [hae ω, h1] with x hx h1x
    rw [h1x, ← hx, mul_one]
  rw [key]
  exact ivuniq_measurable_pairing hfm hℓ (stronglyMeasurable_const (b := one))

/-- `ω ↦ ⟨Φ, 𝟙_D J^ν_0⟩` is measurable for every matrix test function `Φ` and `ν > 0`. -/
theorem sgconv_measurable_visc [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Measurable fun ω : ℤ → ShellField d ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) := by
  have hterm (ω : ℤ → ShellField d) (i k : Fin d) :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ i k x *
        ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), Φ i k x *
        ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k =
        ∫ y in cube (0 : Vec d) 0, Φ i k (WithLp.toLp 2 y) * gradMatrix hν 0 ω y i k := by
    obtain ⟨u, w, hw⟩ := (fun k : Fin d ↦ ivneg_affine_solution (d := d) ⟨ν, hν⟩ ω (Pi.single k 1)) k
    refine ⟨?_, ?_⟩
    · simpa [mul_comm] using sgrep_integrable_gradMatrix hν ω k i hw.2.2.1 hw.2.2.2.2 (Φ i k).continuous
    · have e : ∀ x : EuclideanSpace ℝ (Fin d), Φ i k x *
          ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k =
          (cube (0 : Vec d) 0).indicator (fun y ↦ gradMatrix hν 0 ω y i k) (WithLp.ofLp x) * Φ i k x :=
        fun x ↦ by
          by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [Set.indicator, hx, mul_comm]
      simp only [e]
      rw [sgrep_integral_indicator_mul (fun y ↦ gradMatrix hν 0 ω y i k) (Φ i k)]
      exact setIntegral_congr_fun (cube_isDomain (d := d) 0 0).1.measurableSet fun y _ ↦ mul_comm _ _
  have e : ∀ ω : ℤ → ShellField d, MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) =
      ∑ i, ∑ k, ∫ y in cube (0 : Vec d) 0, Φ i k (WithLp.toLp 2 y) * gradMatrix hν 0 ω y i k := fun ω ↦ by
    unfold MatrixChaos.funPairing
    simp only [MatrixChaos.frob_eq_sum_entries, MatrixChaos.testMatrix, Matrix.of_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ (hterm ω i k).1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hterm ω i k).1]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm ω i k).2
  simp only [e]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
  obtain ⟨B, hB⟩ := (Φ i k).hasCompactSupport.exists_bound_of_continuous (Φ i k).continuous
  exact sgconv_measurable_integral hν (memLp_top_of_bound ((Φ i k).continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun y ↦ hB _)) i k

end IntermittentField
