module

public import AZCondensed.Frozen.Defs.freshPairMatrix
public import Algsuperdiff.Section4.Support.NormalizedL2
public import AZCondensed.Local.Response.TensorAt
import AZCondensed.Local.Response.SpatialMoment
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The fresh gradient on a cube compared with its average on a subcube. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem normalizedVolume_probability {U : Set (Vec d)}
    (h₀ : volume U ≠ 0) (htop : volume U ≠ ⊤) :
    IsProbabilityMeasure (normalizedVolumeMeasureOn U) := by
  constructor
  rw [normalizedVolumeMeasureOn, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h₀ htop

private theorem average_matVecMul {U : Set (Vec d)} {A : Vec d → Mat d} {e : Vec d}
    (hA : ∀ i j, IntegrableOn (fun x ↦ A x i j) U) :
    volumeAverageVec U (fun x ↦ matVecMul (A x) e) = matVecMul (volumeAverageMat U A) e := by
  ext i
  change volumeAverage U (fun x ↦ ∑ j, A x i j * e j) = ∑ j, volumeAverage U (fun x ↦ A x i j) * e j
  rw [volumeAverage_sum _ _ (fun j _ ↦ (hA i j).mul_const _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold volumeAverage
  rw [integral_mul_const]
  ring

/-- A fresh tensor increment bound on a pair of nested interior cubes controls
the average spatial fluctuation of the loaded gradient. -/
theorem fresh_loaded_gradient_fluctuation_le (M : ABKModel d) (m L : ℤ)
    (g : ℕ) (z : Vec d) (e : Vec d) (he : vecNorm e = 1)
    (hVQ : cube z L ⊆ cube (0 : Vec d) m) (hWV : cube z (L - 2) ⊆ cube z L)
    (hgap : (m - L).toNat = g) {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r) (hr : 2 ≤ r)
    {B : ℝ≥0∞}
    (hB : ∀ x y : cube (0 : Vec d) m, x.1 ∈ cube z L → y.1 ∈ cube z (L - 2) →
      eLpNorm (fun ω ↦ matrixOperatorNorm (freshTensorAt M 0 m g ω x - freshTensorAt M 0 m g ω y))
        (ENNReal.ofReal r) M.P.toMeasure ≤ B) :
    eLpNorm (fun ω ↦ normalizedL2On (cube z L) (fun x ↦ vecNorm
      (e - matVecMul (freshPairMatrix M 0 z m L ω) e + matVecMul (freshTensor M 0 m g ω x) e)))
      (ENNReal.ofReal q) M.P.toMeasure ≤ B := by
  classical
  let Ω := ℤ → ShellField d
  let Q := cube (0 : Vec d) m
  let V := cube z L
  let W := cube z (L - 2)
  let ν := normalizedVolumeMeasureOn V
  let ρ := normalizedVolumeMeasureOn W
  have hQ := Model.cube_isDomain (0 : Vec d) m
  have hV := Model.cube_isDomain z L
  have hW := Model.cube_isDomain z (L - 2)
  have hV₀ : volume V ≠ 0 := (hV.1.measure_pos volume hV.2.2).ne'
  have hW₀ : volume W ≠ 0 := (hW.1.measure_pos volume hW.2.2).ne'
  have hVtop : volume V ≠ ⊤ := hV.2.1.measure_lt_top.ne
  have hWtop : volume W ≠ ⊤ := hW.2.1.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hWtop
  have : IsProbabilityMeasure ν := normalizedVolume_probability hV₀ hVtop
  have : IsProbabilityMeasure ρ := normalizedVolume_probability hW₀ hWtop
  have hν : ν ≪ volume.restrict V := Measure.smul_absolutelyContinuous
  have hρ : ρ ≪ volume.restrict W := Measure.smul_absolutelyContinuous
  let F (p : Ω × Vec d) : HilbertVec d :=
    if hp : p.2 ∈ Q then HilbertVec.ofVec (matVecMul (freshTensorAt M 0 m g p.1 ⟨p.2, hp⟩) e) else 0
  let T (ω : Ω) (x : Vec d) : HilbertVec d := HilbertVec.ofVec (matVecMul (freshTensor M 0 m g ω x) e)
  have hFm : StronglyMeasurable F := by
    have hmat : Continuous (fun A : Mat d ↦ matVecMul A e) := by
      refine continuous_pi fun i ↦ ?_
      change Continuous (fun A : Mat d ↦ ∑ j, A i j * e j)
      apply continuous_finsetSum
      intro j _
      have h : Continuous (fun A : Mat d ↦ A i j) := by
        change Continuous (fun A : Fin d → Fin d → ℝ ↦ A i j)
        exact (continuous_apply j).comp (continuous_apply i)
      exact h.mul continuous_const
    have hc : Continuous (fun A : Mat d ↦ HilbertVec.ofVec (matVecMul A e)) :=
      (HilbertVec.ofVecL d).continuous.comp hmat
    refine (measurable_of_restrict_of_restrict_compl (hQ.1.measurableSet.preimage measurable_snd)
      ?_ ?_).stronglyMeasurable
    · convert (hc.measurable.comp ((measurable_freshTensorAt_centered M m g).comp
        ((measurable_fst.comp measurable_subtype_coe).prodMk
          ((measurable_snd.comp measurable_subtype_coe).subtype_mk)))) using 1
      funext p
      change F p.1 = HilbertVec.ofVec (matVecMul (freshTensorAt M 0 m g p.1.1 ⟨p.1.2, p.2⟩) e)
      exact dite_eq_left p.2
    · convert (measurable_const (a := (0 : HilbertVec d))) using 1
      funext p
      change F p.1 = 0
      exact dite_eq_right p.2
  have hFT (ω : Ω) : (fun x ↦ F (ω, x)) =ᵐ[volume.restrict Q] T ω := by
    filter_upwards [freshTensorAt_ae_eq M 0 m g ω, ae_restrict_mem hQ.1.measurableSet] with x hx hxQ
    simp only [F, dite_eq_left hxQ, T, hx hxQ]
  have hT (ω : Ω) : MemLp (T ω) 2 (volume.restrict Q) := by
    apply (HilbertVec.ofVecL d).comp_memLp'
    apply memLp_pi_iff.2
    intro i
    change MemLp (fun x ↦ ∑ j, freshTensor M 0 m g ω x i j * e j) 2 (volume.restrict Q)
    exact memLp_finsetSum _ fun j _ ↦ (freshTensor_entry_memLp M 0 m g ω i j).mul_const (e j)
  have hWF (ω : Ω) : Integrable (fun y ↦ F (ω, y)) ρ := by
    have hp := ((hT ω).mono_measure (Measure.restrict_mono (hWV.trans hVQ) le_rfl)).smul_measure
      (ENNReal.inv_ne_top.mpr hW₀)
    change MemLp (T ω) 2 ρ at hp
    exact (hp.integrable one_le_two).congr (hρ.ae_le (ae_mono (Measure.restrict_mono
      (hWV.trans hVQ) le_rfl) (hFT ω).symm))
  have hinc : ∀ᵐ x ∂ν, ∀ᵐ y ∂ρ,
      eLpNorm' (fun ω ↦ F (ω, x) - F (ω, y)) r M.P.toMeasure ≤ B := by
    filter_upwards [hν.ae_le (ae_restrict_mem hV.1.measurableSet)] with x hx
    filter_upwards [hρ.ae_le (ae_restrict_mem hW.1.measurableSet)] with y hy
    let xQ : Q := ⟨x, hVQ hx⟩
    let yQ : Q := ⟨y, hVQ (hWV hy)⟩
    have hr0 : 0 < r := by linarith
    have hm : AEStronglyMeasurable (fun ω ↦ F (ω, x) - F (ω, y)) M.P.toMeasure :=
      ((hFm.comp_measurable measurable_prodMk_right).sub
        (hFm.comp_measurable measurable_prodMk_right)).aestronglyMeasurable
    rw [← ENNReal.toReal_ofReal hr0.le, ← eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hm]
    refine (eLpNorm_mono_real hm fun ω ↦ ?_).trans (hB xQ yQ hx hy)
    dsimp only [F]
    rw [dite_eq_left (hVQ hx), dite_eq_left (hVQ (hWV hy))]
    have heq : HilbertVec.ofVec (matVecMul (freshTensorAt M 0 m g ω xQ) e) -
        HilbertVec.ofVec (matVecMul (freshTensorAt M 0 m g ω yQ) e) =
        HilbertVec.ofVec (matVecMul (freshTensorAt M 0 m g ω xQ - freshTensorAt M 0 m g ω yQ) e) := by
      have h : matVecMul (freshTensorAt M 0 m g ω xQ - freshTensorAt M 0 m g ω yQ) e =
          matVecMul (freshTensorAt M 0 m g ω xQ) e - matVecMul (freshTensorAt M 0 m g ω yQ) e :=
        Matrix.sub_mulVec _ _ _
      rw [h]
      rfl
    rw [heq]
    change vecNorm (matVecMul _ e) ≤ _
    simpa only [he, mul_one] using vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm
      (freshTensorAt M 0 m g ω xQ - freshTensorAt M 0 m g ω yQ) e
  have H := eLpNorm_spatial_fluctuation_le (μ := M.P.toMeasure) hFm hWF hq hqr hr hinc
  have hmean (ω : Ω) : (∫ y, F (ω, y) ∂ρ) =
      HilbertVec.ofVec (matVecMul (freshPairMatrix M 0 z m L ω) e - e) := by
    rw [integral_congr_ae (hρ.ae_le (ae_mono (Measure.restrict_mono (hWV.trans hVQ) le_rfl) (hFT ω)))]
    have hi (i j : Fin d) : IntegrableOn (fun x ↦ freshTensor M 0 m g ω x i j) W volume :=
      ((freshTensor_entry_memLp M 0 m g ω i j).mono_measure
        (Measure.restrict_mono (hWV.trans hVQ) le_rfl)).integrable one_le_two
    apply (HilbertVec.continuousLinearEquivVec d).injective
    simp only [HilbertVec.continuousLinearEquivVec_apply, HilbertVec.toVec_ofVec]
    have htI : Integrable (T ω) ρ := (hWF ω).congr
      (hρ.ae_le (ae_mono (Measure.restrict_mono (hWV.trans hVQ) le_rfl) (hFT ω)))
    let E := HilbertVec.continuousLinearEquivVec d
    change E.toContinuousLinearMap (∫ y, T ω y ∂ρ) = _
    rw [← E.toContinuousLinearMap.integral_comp_comm htI]
    have hvec : (∫ y, E.toContinuousLinearMap (T ω y) ∂ρ) =
        volumeAverageVec W (fun y ↦ matVecMul (freshTensor M 0 m g ω y) e) := by
      ext i
      let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
      change P (∫ y, E.toContinuousLinearMap (T ω y) ∂ρ) = _
      rw [← P.integral_comp_comm (E.toContinuousLinearMap.integrable_comp htI)]
      dsimp only [ρ, normalizedVolumeMeasureOn]
      rw [integral_smul_measure, ENNReal.toReal_inv, volumeAverageVec, volumeAverage]
      rfl
    rw [hvec, average_matVecMul hi, freshPairMatrix, hgap]
    change (volumeAverageMat W (freshTensor M 0 m g ω)).mulVec e =
      (1 + volumeAverageMat W (freshTensor M 0 m g ω)).mulVec e - e
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    abel
  convert H using 2
  funext ω
  rw [hmean ω]
  let a := matVecMul (freshPairMatrix M 0 z m L ω) e
  let J := fun x ↦ vecNorm (e - a + matVecMul (freshTensor M 0 m g ω x) e)
  have hj : MemLp J 2 (volume.restrict V) := by
    have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVtop
    have htV := (hT ω).mono_measure (Measure.restrict_mono hVQ le_rfl)
    exact ((memLp_const (HilbertVec.ofVec (e - a))).add htV).norm
  change normalizedL2On V J = _
  rw [normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn
    (pos_iff_ne_zero.mpr hV₀) hVtop hj]
  have hjν : MemLp J 2 (normalizedVolumeMeasureOn V) := hj.smul_measure (ENNReal.inv_ne_top.mpr hV₀)
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hjν.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  rw [eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hν.ae_le (ae_mono (Measure.restrict_mono hVQ le_rfl) (hFT ω))] with x hx
  rw [hx]
  congr 1
  change ‖J x‖ₑ = ‖T ω x - HilbertVec.ofVec (a - e)‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (vecNorm_nonneg _)]
  congr 1
  change ‖HilbertVec.ofVec (e - a + matVecMul (freshTensor M 0 m g ω x) e)‖ = _
  congr 1
  change HilbertVec.ofVecL d (e - a + matVecMul (freshTensor M 0 m g ω x) e) =
    HilbertVec.ofVecL d (matVecMul (freshTensor M 0 m g ω x) e) - HilbertVec.ofVecL d (a - e)
  rw [← map_sub]
  congr 1
  abel

end AZCondensed.Local.Response
