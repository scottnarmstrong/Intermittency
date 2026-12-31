module

public import SpontaneousStochasticity.Ergodic.RealDilates
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SpontaneousStochasticity.Ergodic.MaximalApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The common upper-tail estimate on boundary cells -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter Homogenization MeasureTheory Set
open scoped ENNReal Pointwise Topology

variable {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {τ : (Fin d → ℤ) → Ω → Ω}

private noncomputable def normTail (n : ℕ) (u : E) : ℝ≥0∞ :=
  if (n : ℝ) < ‖u‖ then ‖u‖ₑ else 0

private noncomputable def cellTail (f : Ω → Vec d → E) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in openCube (0 : Vec d) 1, normTail n (f ω x)

omit [NormedSpace ℝ E] in
private theorem measurable_normTail {Y : Type*} [MeasurableSpace Y]
    {f : Y → E} (hf : StronglyMeasurable f) (n : ℕ) :
    Measurable (fun x => normTail n (f x)) :=
  hf.enorm.ite (measurableSet_lt measurable_const hf.norm.measurable) measurable_const

omit [NormedSpace ℝ E] in
private theorem cellTail_translate {f : Ω → Vec d → E}
    (hf : StronglyMeasurable (Function.uncurry f)) (hstat : IsLatticeStationary τ f)
    (n : ℕ) (ω : Ω) (z : Fin d → ℤ) :
    (∫⁻ x in latticeCell z, normTail n (f ω x)) = cellTail f n (τ z ω) := by
  have hz : translateSet (latticeCast z) (latticeCell 0) = latticeCell z := by
    simpa only [zero_add] using latticeCell_translate 0 z
  have hm := measurePreserving_addRight_restrict_translateSet (latticeCast z) (latticeCell 0)
  have hf' : StronglyMeasurable (f ω) := hf.comp_measurable (measurable_prodMk_left (x := ω))
  rw [← hz, ← hm.map_eq, lintegral_map (measurable_normTail hf' n) hm.measurable]
  simp_rw [hstat ω _ z]
  simp only [cellTail, latticeCell_zero_restrict]

/-- The portion of the dilate outside the selected interior cells. -/
@[expose] noncomputable def dilateBoundarySet (U : Set (Vec d)) (A R : ℝ) : Set (Vec d) :=
  (R • U) \ ⋃ z ∈ dilateInteriorCells U A R, latticeCell z

theorem volumeReal_dilateBoundarySet {U : Set (Vec d)} (A : ℝ) {R : ℝ} (hR : 0 < R) :
    (R ^ d)⁻¹ * volume.real (dilateBoundarySet U A R) =
      volume.real (U \ rescaledLatticeUnion (dilateInteriorCells U A R) R) := by
  rw [← volumeReal_dilate_preimage _ hR]
  congr 1
  rw [dilateBoundarySet, Set.preimage_sdiff, rescaledLatticeUnion]
  congr 1
  ext x
  exact smul_mem_smul_set_iff₀ hR.ne' U x

/-- Boundary integrals normalized by (R^d) vanish on a common event for the
truncation levels. The bounded part is controlled by the boundary volume and
the upper tail by the lattice maximal inequality on an enclosing cube. -/
theorem ae_tendsto_dilateBoundaryIntegral [IsProbabilityMeasure μ]
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    {f : Ω → Vec d → E} (hf : StronglyMeasurable (Function.uncurry f))
    (hstat : IsLatticeStationary τ f)
    (hfi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (openCube (0 : Vec d) 1))))
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ x ∈ U, ‖x‖ ≤ A) :
    ∀ᵐ ω ∂μ, Tendsto (fun R : ℝ => (R ^ d)⁻¹ • ∫ x in dilateBoundarySet U A R, f ω x)
      atTop (𝓝 0) := by
  have hTailM (n : ℕ) : Measurable (cellTail f n) :=
    (measurable_normTail hf n).lintegral_prod_right'
  have hTail0 : Tendsto (fun n => ∫⁻ ω, cellTail f n ω ∂μ) atTop (𝓝 0) := by
    have hTon (n : ℕ) : (∫⁻ ω, cellTail f n ω ∂μ) =
        ∫⁻ p, normTail n (f p.1 p.2) ∂(μ.prod (volume.restrict (openCube (0 : Vec d) 1))) :=
      (lintegral_prod (fun p => normTail n (f p.1 p.2)) (measurable_normTail hf n).aemeasurable).symm
    simp_rw [hTon]
    rw [← lintegral_zero (μ := μ.prod (volume.restrict (openCube (0 : Vec d) 1)))]
    apply tendsto_lintegral_of_dominated_convergence (fun p => ‖f p.1 p.2‖ₑ)
    · exact measurable_normTail hf
    · exact fun n => ae_of_all _ fun p => by
        change normTail n (f p.1 p.2) ≤ ‖f p.1 p.2‖ₑ
        unfold normTail
        split
        · exact le_rfl
        · exact bot_le
    · exact hfi.hasFiniteIntegral.ne
    · refine ae_of_all _ fun p => Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖f p.1 p.2‖]
        with n hn
      simp only [normTail, ite_eq_right (not_lt.mpr hn)]
  let c (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hc (k : ℕ) : 0 < c k := inv_pos.2 (by positivity)
  have hc₀ : Tendsto c atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hmax := ae_latticeCube_approximation_error hτ hadd hTailM hTail0
    (a := fun k => ENNReal.ofReal (c k)) (fun k => ne_of_gt (ENNReal.ofReal_pos.mpr (hc k)))
  have hmissing : Tendsto (fun R : ℝ => volume.real (U \
      rescaledLatticeUnion (dilateInteriorCells U A R) R)) atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_volume_missing_interior hU hUb hA 0)
    have hmap (s : Finset (Fin d → ℤ)) :
        s.map (Equiv.addRight (0 : Fin d → ℤ)).toEmbedding = s := by
      have he : (Equiv.addRight (0 : Fin d → ℤ)).toEmbedding = Function.Embedding.refl _ :=
        Function.Embedding.ext fun z => add_zero z
      rw [he, Finset.map_refl]
    change Tendsto (fun R : ℝ => (volume (U \ rescaledLatticeUnion
      ((dilateInteriorCells U A R).map (Equiv.addRight (0 : Fin d → ℤ)).toEmbedding) R)).toReal)
      atTop (𝓝 ((0 : ℝ≥0∞).toReal)) at hh
    simpa only [ENNReal.toReal_zero, Measure.real, hmap] using hh
  filter_upwards [hmax] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := (2 * A + 5) ^ d
  obtain ⟨k, hk⟩ := ((hc₀.const_mul C).eventually
    (gt_mem_nhds (show C * 0 < ε / 2 by rw [mul_zero]; linarith))).exists
  obtain ⟨n, _, hn⟩ := hω k 0
  have hvanish := (hmissing.const_mul (n : ℝ)).eventually
    (gt_mem_nhds (show (n : ℝ) * 0 < ε / 2 by rw [mul_zero]; linarith))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hvanish] with R hR hsmall
  let B := dilateBoundarySet U A R
  let Q := latticeCube (0 : Fin d → ℤ) (dilateLatticeRadius A R)
  have hB : B ⊆ ⋃ z ∈ Q, latticeCell z := Set.sdiff_subset.trans (dilateLattice_cover (by linarith) hA)
  have hBfinite : volume B ≠ ∞ :=
    ((hUb.smul₀ R).subset Set.sdiff_subset).measure_lt_top.ne
  have hmass :
      ‖∫ x in B, f ω x‖ₑ ≤ ENNReal.ofReal ((n : ℝ) * volume.real B + c k * Q.card) := by
    have hle (x : Vec d) : ‖f ω x‖ₑ ≤ (n : ℝ≥0∞) + normTail n (f ω x) := by
      by_cases h : (n : ℝ) < ‖f ω x‖
      · simp only [normTail, ite_eq_left h]
        exact le_add_left le_rfl
      · simp only [normTail, ite_eq_right h, add_zero]
        rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (le_of_not_gt h)
    calc
      _ ≤ ∫⁻ x in B, ‖f ω x‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x in B, (n : ℝ≥0∞) + normTail n (f ω x) := lintegral_mono hle
      _ = (n : ℝ≥0∞) * volume B + ∫⁻ x in B, normTail n (f ω x) := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ (n : ℝ≥0∞) * volume B + ∑ z ∈ Q, cellTail f n (τ z ω) := by
        apply add_le_add_right
        refine (lintegral_mono_set hB).trans_eq ?_
        rw [lintegral_biUnion_finset (fun _ _ _ _ h => latticeCell_pairwiseDisjoint h)
          (fun z _ => latticeCell_measurable z)]
        simp only [cellTail_translate hf hstat]
      _ ≤ (n : ℝ≥0∞) * volume B + ENNReal.ofReal (c k) * (Q.card : ℝ≥0∞) :=
        add_le_add_right (hn _) _
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, Measure.real, ENNReal.ofReal_toReal hBfinite,
          ENNReal.ofReal_mul (hc k).le, ENNReal.ofReal_natCast]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hmass' : ‖∫ x in B, f ω x‖ ≤ (n : ℝ) * volume.real B + c k * Q.card := by
    rw [← ofReal_norm] at hmass
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmass
  calc
    _ ≤ (R ^ d)⁻¹ * ((n : ℝ) * volume.real B + c k * Q.card) :=
      mul_le_mul_of_nonneg_left hmass' (by positivity)
    _ = (n : ℝ) * ((R ^ d)⁻¹ * volume.real B) + ((R ^ d)⁻¹ * Q.card) * c k := by ring
    _ < ε := by
      have hR₀ : 0 < R := zero_lt_one.trans_le hR
      rw [show B = dilateBoundarySet U A R from rfl, volumeReal_dilateBoundarySet A hR₀]
      have hcard := mul_le_mul_of_nonneg_right (dilateLattice_normalized_card hA₀ hR (d := d)) (hc k).le
      linarith only [hcard, hsmall, hk]

end SpontaneousStochasticity.Ergodic
