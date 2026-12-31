module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Separable.Restart.Noise
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Common.Law.NullSets
import Mathlib.Topology.Instances.Matrix

/-! # The normalized pointwise bands and the augmented past -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The normalized band is almost surely the normalized chaos of the restarted noise at each time. -/
theorem bandFlow_ae_eq_restart (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (s t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    (fun ω => bandFlow σS2 σΩ2 β E' s (s + t) ω x le_self_add
      (detOneFlow_det_ne_zero hE' s ω x)) =ᵐ[P]
    fun ω => Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) •
      sepChaos (Separable.isSepNoise_restart hX s hk₀.1) β t (Real.exp (s : ℝ) • x) ω := by
  have he := Separable.sepChaos_band_eq_mul_inv_ae hd hX hk₀ hk₀1 β hE'.1.2.2
    (show s ≤ s + t from le_self_add) x
  rw [add_tsub_cancel_left] at he
  filter_upwards [he] with ω hω
  let c := β ^ 2 * tensorH σS2 σΩ2 / 2
  let A := E' s ω x
  let D := E' (s + t) ω x
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (hE'.2.2 s ω x)
  have hc : IsUnit ((Real.exp (c * s) • A).det) := by
    rw [det_smul]
    exact (Real.exp_ne_zero _ |>.isUnit.pow _).mul hA
  have hi : (Real.exp (c * s) • A)⁻¹ = Real.exp (-(c * s)) • A⁻¹ := by
    calc
      _ = (Real.exp (c * s) • A)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (Real.exp (c * s) • A)⁻¹ *
          ((Real.exp (c * s) • A) * (Real.exp (-(c * s)) • A⁻¹)) := by
        congr 1
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_smul, Matrix.mul_nonsing_inv _ hA]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hc, Matrix.one_mul]
  change detOneFlow σS2 σΩ2 β E' (s + t) ω x *
      (detOneFlow σS2 σΩ2 β E' s ω x)⁻¹ = _
  rw [← hω]
  unfold detOneFlow
  change Real.exp (β ^ 2 * tensorH σS2 σΩ2 * ((s : ℝ) + t) / 2) • D *
    (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * s / 2) • A)⁻¹ = _
  have hc' (u : ℝ) : β ^ 2 * tensorH σS2 σΩ2 * u / 2 = c * u := by dsimp [c]; ring
  simp only [hc', hi, smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add]
  rw [show -(c * s) + c * ((s : ℝ) + t) = c * t by ring]

/-- Each time evaluation of the normalized band is measurable. -/
theorem measurable_bandFlow (hE' : IsSmoothContVersion hX β E') (s t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ω => bandFlow σS2 σΩ2 β E' s (s + t) ω x le_self_add
      (detOneFlow_det_ne_zero hE' s ω x)) := by
  classical
  have hm (r : ℝ≥0) : Measurable (fun ω => detOneFlow σS2 σΩ2 β E' r ω x) := by
    have hr : Measurable (fun ω => E' r ω x) :=
      (hE'.1.2.2.1 r).comp (measurable_id.prodMk measurable_const)
    exact hr.const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * r / 2))
  have hinv (ω : Ω) : (detOneFlow σS2 σΩ2 β E' s ω x)⁻¹ =
      ((detOneFlow σS2 σΩ2 β E' s ω x).det)⁻¹ • (detOneFlow σS2 σΩ2 β E' s ω x).adjugate := by
    let A := detOneFlow σS2 σΩ2 β E' s ω x
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (detOneFlow_det_ne_zero hE' s ω x)
    rw [← Ring.inverse_eq_inv, Ring.inverse, dite_eq_left hu, Matrix.nonsing_inv_apply A hu]
  change Measurable (fun ω => detOneFlow σS2 σΩ2 β E' (s + t) ω x *
    (detOneFlow σS2 σΩ2 β E' s ω x)⁻¹)
  simp_rw [hinv]
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hmul : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      p.1 * p.2) := continuous_fst.matrix_mul continuous_snd
  exact hmul.measurable.comp ((hm _).prodMk
    (((continuous_id.matrix_det.measurable.comp (hm s)).inv).smul
      (continuous_id.matrix_adjugate.measurable.comp (hm s))))

/-- The entire normalized matrix band at a point is independent of the augmented past. -/
theorem indep_bandFlow_past (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Indep (MeasurableSpace.comap (fun ω t => bandFlow σS2 σΩ2 β E' s (s + t) ω x le_self_add
      (detOneFlow_det_ne_zero hE' s ω x)) inferInstance)
      (augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) s) P := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let F (ω : Ω) (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
    sepChaos (Separable.isSepNoise_restart hX s hk₀.1) β p.1 (Real.exp (s : ℝ) • p.2) ω
  have hFm : Measurable F := Measurable.of_eval fun p =>
    (sepChaos (Separable.isSepNoise_restart hX s hk₀.1) β p.1
      (Real.exp (s : ℝ) • p.2)).measurable
  let m := MeasurableSpace.comap F inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := hFm.comap_le
  have hind := Separable.indep_sepChaos_restart_past hX hk₀ hk₀1 β s
  refine indep_of_indep_of_le_left (Indep.sup_nullSets hind.symm).symm ?_
  let m' := m ⊔ MeasurableSpace.generateFrom {a | @MeasurableSet Ω mΩ a ∧ P a = 0}
  let _ : MeasurableSpace Ω := mΩ
  change _ ≤ m'
  have hb (t : ℝ≥0) : Measurable[m'] (fun ω => bandFlow σS2 σΩ2 β E' s (s + t) ω x le_self_add
      (detOneFlow_det_ne_zero hE' s ω x)) := by
    have hF : Measurable[m] F := Measurable.of_comap_le le_rfl
    have hFt : Measurable[m] (fun ω => F ω (t, x)) := (measurable_pi_apply (t, x)).comp hF
    exact measurable_sup_nullSets_of_ae_eq hm (measurable_bandFlow hE' s t x)
      (hFt.const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2)))
      (bandFlow_ae_eq_restart hd hk₀ hk₀1 hE' s t x)
  rw [MeasurableSpace.comap_process_pi]
  exact iSup_le fun t => (hb t).comap_le

end MatrixChaos
