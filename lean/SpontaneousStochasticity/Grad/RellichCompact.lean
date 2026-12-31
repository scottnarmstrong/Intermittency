module

public import SpontaneousStochasticity.Grad.UnitCubeSobolev
public import SpontaneousStochasticity.Flux.StationaryTest
import SpontaneousStochasticity.Grad.CubeRellichTwo
import SpontaneousStochasticity.Grad.RellichInterpolation
import SpontaneousStochasticity.Ergodic.Triadic
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The compact embedding for the stationary flux test

The (L^2) image of the Sobolev unit ball is totally bounded. A uniform
higher Sobolev bound improves any finite (L^2) discretization to an
intermediate Lebesgue exponent.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

local notation "Q₀" => openCube (0 : Vec d) 1

local instance : IsFiniteMeasure (volumeMeasureOn (Q₀ : Set (Vec d))) := Flux.flux_finite_unitCube

private theorem rellich_unit_probability : IsProbabilityMeasure (volumeMeasureOn (Q₀ : Set (Vec d))) := by
  constructor
  rw [volumeMeasureOn, Measure.restrict_apply_univ, Classical.volume_openCube_side _ zero_lt_one]
  simp

private theorem isCompactOperator_unitCube_valueL2 :
    IsCompactOperator (H1CoerciveHilbert.valueCLM (U := (Q₀ : Set (Vec d)))) := by
  suffices h : ∀ hμ : IsFiniteMeasure (volumeMeasureOn (Q₀ : Set (Vec d))),
      letI := hμ
      IsCompactOperator (H1CoerciveHilbert.valueCLM (U := (Q₀ : Set (Vec d)))) from h inferInstance
  rw [← Ergodic.triadic_openUnitCube_eq d]
  intro hμ
  exact isCompactOperator_cube_valueL2 (originCube d 0)

private theorem norm_interpolation_bound {s : ℝ} (hs : 2 < s) {B : ℝ≥0}
    (hB : ∀ z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d))),
      eLpNorm (H1CoerciveHilbert.value z) (ENNReal.ofReal s) (volumeMeasureOn Q₀) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal ‖z‖)
    [Fact (1 ≤ ENNReal.ofReal (1 + s / 2))]
    (T : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d))) →L[ℝ]
      Lp ℝ (ENNReal.ofReal (1 + s / 2)) (volumeMeasureOn Q₀))
    (hrep : ∀ z, (T z : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] H1CoerciveHilbert.value z)
    (z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d)))) :
    ‖T z‖ ^ (1 + s / 2) ≤ ‖H1CoerciveHilbert.value z‖ * ((B : ℝ) * ‖z‖) ^ (s / 2) := by
  have h := rellich_midpoint_interpolation (Lp.aestronglyMeasurable (H1CoerciveHilbert.value z)) hs
  rw [← eLpNorm_congr_ae (p := ENNReal.ofReal (1 + s / 2)) (hrep z), ← Lp.enorm_def,
    ← Lp.enorm_def] at h
  have h' := h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (hB z)
    (show 0 ≤ s / 2 by linarith)) _)
  have h'' := ENNReal.toReal_mono (by finiteness) h'
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg z)] using h''

private theorem totallyBounded_image_of_control
    {E V₀ W : Type*} [PseudoMetricSpace V₀] [PseudoMetricSpace W]
    {S : Set E} {V : E → V₀} {T : E → W} (hV : TotallyBounded (V '' S))
    (hcontrol : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ a ∈ S, ∀ b ∈ S,
      dist (V a) (V b) < δ → dist (T a) (T b) < ε) : TotallyBounded (T '' S) := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  obtain ⟨δ, hδ, hδcontrol⟩ := hcontrol ε hε
  obtain ⟨t, htfin, htcover⟩ := Metric.totallyBounded_iff.1 hV (δ / 2) (half_pos hδ)
  let preimage (x : T '' S) : E := Classical.choose x.2
  have hpre (x : T '' S) : preimage x ∈ S ∧ T (preimage x) = x.1 := Classical.choose_spec x.2
  have hcover (x : T '' S) : ∃ v : t, dist (V (preimage x)) v.1 < δ / 2 := by
    have hz : V (preimage x) ∈ V '' S := mem_image_of_mem V (hpre x).1
    obtain ⟨v, hv, hdist⟩ := mem_iUnion₂.1 (htcover hz)
    exact ⟨⟨v, hv⟩, hdist⟩
  let : Fintype t := htfin.fintype
  let label (x : T '' S) : t := Classical.choose (hcover x)
  let eqv := Fintype.equivFin t
  refine ⟨ULift (Fin (Fintype.card t)), inferInstance, fun x => ⟨eqv (label x)⟩, fun x y he => ?_⟩
  have hxy : label x = label y := eqv.injective (congrArg ULift.down he)
  have hx : dist (V (preimage x)) (label x).1 < δ / 2 := Classical.choose_spec (hcover x)
  have hy : dist (V (preimage y)) (label x).1 < δ / 2 := by
    calc
      _ = dist (V (preimage y)) (label y).1 :=
        congrArg (fun c : t => dist (V (preimage y)) c.1) hxy
      _ < _ := Classical.choose_spec (hcover y)
  have hd := dist_triangle_right (V (preimage x)) (V (preimage y)) (label x).1
  have hsmall : dist (V (preimage x)) (V (preimage y)) < δ := by linarith only [hx, hy, hd]
  calc
    _ = dist (T (preimage x)) (T (preimage y)) := congrArg₂ dist (hpre x).2.symm (hpre y).2.symm
    _ < ε := hδcontrol _ (hpre x).1 _ (hpre y).1 hsmall

private theorem isCompactOperator_of_unitBall_control
    {E V₀ W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {V : E →L[ℝ] V₀} (hV : IsCompactOperator V) (T : E →L[ℝ] W)
    (hcontrol : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      dist (V a) (V b) < δ → dist (T a) (T b) < ε) : IsCompactOperator T := by
  let S : Set E := Metric.closedBall 0 1
  have hv : IsCompact (closure ((V : E → V₀) '' S)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall (V : E →ₗ[ℝ] V₀) zero_lt_one).1 hV
  have ht : TotallyBounded ((V : E → V₀) '' S) := hv.totallyBounded.subset subset_closure
  have hT : TotallyBounded ((T : E → W) '' S) := by
    refine totallyBounded_image_of_control (S := S) (V := (V : E → V₀)) (T := (T : E → W)) ht ?_
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hcontrol ε hε
    exact ⟨δ, hδ, fun a ha b hb => h a b
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using ha)
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hb)⟩
  have hc : IsCompact (closure ((T : E → W) '' S)) :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨hT.closure, isClosed_closure.isComplete⟩
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall (T : E →ₗ[ℝ] W) zero_lt_one).2 hc

private theorem isCompactOperator_of_interpolated_bound
    {E V₀ W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {V : E →L[ℝ] V₀} (hV : IsCompactOperator V) (T : E →L[ℝ] W)
    {s : ℝ} (hs : 2 < s) {B : ℝ≥0}
    (hbound : ∀ z, ‖T z‖ ^ (1 + s / 2) ≤ ‖V z‖ * ((B : ℝ) * ‖z‖) ^ (s / 2)) :
    IsCompactOperator T := by
  apply isCompactOperator_of_unitBall_control hV
  intro ε hε
  let r := 1 + s / 2
  let C := ((B : ℝ) * 2) ^ (s / 2)
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  let δ := ε ^ r / (C + 1)
  have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε _
  have hδ : 0 < δ := div_pos hεr (by linarith only [hC])
  refine ⟨δ, hδ, fun a b ha hb huv => ?_⟩
  have hab : ‖a - b‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [ha, hb])
  have huv' : ‖V (a - b)‖ < δ := by rw [map_sub, ← dist_eq_norm]; exact huv
  rw [dist_eq_norm, ← map_sub]
  apply (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le (show 0 < r by dsimp [r]; linarith)).mp
  refine (hbound (a - b)).trans_lt ?_
  have hbound' : (((B : ℝ) * ‖a - b‖) ^ (s / 2)) ≤ C :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hab B.coe_nonneg) (by linarith)
  refine (mul_le_mul huv'.le hbound' (by positivity) hδ.le).trans_lt ?_
  rw [show δ * C = ε ^ r * (C / (C + 1)) by dsimp [δ]; ring]
  exact mul_lt_of_lt_one_right hεr ((div_lt_iff₀ (by linarith only [hC])).2 (by simpa only [one_mul] using lt_add_one C))

private theorem exists_unitCube_midpoint_operator {s : ℝ} (hs : 2 < s) {B : ℝ≥0}
    (hB : ∀ z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d))),
      eLpNorm (H1CoerciveHilbert.value z) (ENNReal.ofReal s) (volumeMeasureOn Q₀) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal ‖z‖)
    [Fact (1 ≤ ENNReal.ofReal (1 + s / 2))] :
    ∃ T : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d))) →L[ℝ]
      Lp ℝ (ENNReal.ofReal (1 + s / 2)) (volumeMeasureOn Q₀),
      IsCompactOperator T ∧
        ∀ z, (T z : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] H1CoerciveHilbert.value z := by
  let : IsProbabilityMeasure (volumeMeasureOn (Q₀ : Set (Vec d))) := rellich_unit_probability
  let r := ENNReal.ofReal (1 + s / 2)
  have hrs : r ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal (by linarith)
  have hbound (z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d)))) :
      eLpNorm (H1CoerciveHilbert.value z) r (volumeMeasureOn Q₀) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal ‖z‖ := (eLpNorm_le_eLpNorm_of_exponent_le hrs).trans (hB z)
  have hm (z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d)))) :
      MemLp (H1CoerciveHilbert.value z) r (volumeMeasureOn Q₀) :=
    memLp_iff.2 ((hbound z).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))
  let L : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d))) →ₗ[ℝ] Lp ℝ r (volumeMeasureOn Q₀) :=
    { toFun := fun z => (hm z).toLp _
      map_add' := by
        intro x y
        apply Lp.ext
        change ((hm (x + y)).toLp _ : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀]
          ⇑((hm x).toLp _ + (hm y).toLp _)
        exact ((hm (x + y)).coeFn_toLp.trans (Lp.coeFn_add _ _)).trans
          ((Lp.coeFn_add _ _).trans ((hm x).coeFn_toLp.add (hm y).coeFn_toLp)).symm
      map_smul' := by
        intro c x
        apply Lp.ext
        change ((hm (c • x)).toLp _ : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀]
          ⇑(c • (hm x).toLp _)
        exact ((hm (c • x)).coeFn_toLp.trans (Lp.coeFn_smul _ _)).trans
          ((Lp.coeFn_smul _ _).trans ((hm x).coeFn_toLp.const_smul c)).symm }
  have hL (z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d)))) : ‖L z‖ ≤ (B : ℝ) * ‖z‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (show (L z : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] _ from
      (hm z).coeFn_toLp)]
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg z)]
      using ENNReal.toReal_mono (by finiteness) (hbound z)
  let T := L.mkContinuous (B : ℝ) hL
  have hrep (z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d)))) :
      (T z : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] H1CoerciveHilbert.value z := (hm z).coeFn_toLp
  exact ⟨T, isCompactOperator_of_interpolated_bound isCompactOperator_unitCube_valueL2 T hs
    (norm_interpolation_bound hs hB T hrep), hrep⟩

/-- An exponent admissible for the stationary flux test and its compact
embedding on the closed mean-zero Sobolev graph. -/
theorem exists_stationaryFlux_compact_embedding (hd : 2 ≤ d) :
    ∃ q : ℝ, ∃ hq₁ : 1 < q, ∃ hq₂ : q < 2,
      2 * (d : ℝ) / ((d : ℝ) + 2) < q ∧
      let _ : Fact (1 ≤ ENNReal.ofReal (q / (q - 1))) := Flux.flux_conjugate_fact hq₁ hq₂
      ∃ T : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d))) →L[ℝ]
        Lp ℝ (ENNReal.ofReal (q / (q - 1))) (volumeMeasureOn Q₀),
        IsCompactOperator T ∧
        ∀ z, (T z : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] H1CoerciveHilbert.value z := by
  obtain ⟨s₀, hs₀, B, hB₀⟩ := exists_unitCube_sobolev_above_two hd
  let : IsProbabilityMeasure (volumeMeasureOn (Q₀ : Set (Vec d))) := rellich_unit_probability
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let s := min s₀ (2 + 1 / (d : ℝ))
  have hs : 2 < s := lt_min hs₀ (lt_add_of_pos_right _ (one_div_pos.mpr hdR))
  have hB (z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d)))) :
      eLpNorm (H1CoerciveHilbert.value z) (ENNReal.ofReal s) (volumeMeasureOn Q₀) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal ‖z‖ :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))).trans (hB₀ z)
  let r := 1 + s / 2
  have hr : 2 < r := by dsimp [r]; linarith
  let q := r / (r - 1)
  have hq₁ : 1 < q := (lt_div_iff₀ (by linarith)).2 (by linarith)
  have hq₂ : q < 2 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  have hsmall : (d : ℝ) * (r - 2) ≤ 1 / 2 := by
    have hcap : s - 2 ≤ 1 / (d : ℝ) := by
      have hh := min_le_right s₀ (2 + 1 / (d : ℝ))
      change s ≤ _ at hh
      linarith only [hh]
    have hm := (le_div_iff₀ hdR).1 hcap
    dsimp [r]
    nlinarith only [hm]
  have hq₀ : 2 * (d : ℝ) / ((d : ℝ) + 2) < q := by
    dsimp [q]
    apply (div_lt_div_iff₀ (by linarith only [hdR]) (by linarith only [hr])).2
    nlinarith only [hsmall, hr]
  refine ⟨q, hq₁, hq₂, hq₀, ?_⟩
  have hr₁ : r - 1 ≠ 0 := by linarith
  have he : q - 1 = (r - 1)⁻¹ := by
    dsimp [q]
    field_simp
    ring
  have hqr : q / (q - 1) = r := by
    rw [he, div_inv_eq_mul]
    exact div_mul_cancel₀ _ hr₁
  have hcompact (p : ℝ) (h : p = r) :
      ∀ hp : Fact (1 ≤ ENNReal.ofReal p), letI := hp
      ∃ T : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d))) →L[ℝ]
        Lp ℝ (ENNReal.ofReal p) (volumeMeasureOn Q₀),
        IsCompactOperator T ∧
        ∀ z, (T z : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] H1CoerciveHilbert.value z := by
    subst p
    intro hp
    exact exists_unitCube_midpoint_operator hs hB
  exact hcompact _ hqr (Flux.flux_conjugate_fact hq₁ hq₂)

end SpontaneousStochasticity.Grad
