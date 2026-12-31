module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ScalarMultifractal.One.Pair.Coding
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.One.Blocks.DimMeasurable
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Pair.Balls
import ScalarMultifractal.One.Pair.Entropy
import ScalarMultifractal.One.Pair.Partition

/-! # The normalized measures of the cells (Section 14.1, Steps 2-4)

Source: `sections/14b-one.tex:21` (`p_Q`) and `:150-157`. For a cell `Q` the normalized law of `Q`
under `τ`, moved to the unit cube, is `p_Q`. The law `P` of the triadic address of a point with the law
`τ|_{A_*} / τ(A_*)` gives the cylinder of a word the normalized mass of its cell, and the law of the point of the
remaining address after `n` digits is `p_Q` of the visited cell. If for `τ`-almost every point of `A_*` at least half of
the cells of the scales `-2 - jH - B` have `p_Q` in a closed set `F`, then `F` contains a law for
which the lower and the upper local dimension agree almost everywhere. -/

public section

open MeasureTheory Filter Topology Set PiNat
open Homogenization AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

variable {d : ℕ}

/-- `Φ_Q`, the affine map of the cell of scale `m` and index `z` onto the unit cube. -/
@[expose] noncomputable def cellMap (m : ℤ) (z : Fin d → ℤ) (x : Vec d) : Vec d :=
  fun i ↦ x i / (3 : ℝ) ^ m - z i

/-- `p_Q = (Φ_Q)_*(τ|_Q) / τ(Q)`, `Q` the cell of scale `m` and index `z`. -/
@[expose] noncomputable def cellLaw (τ : Measure (Vec d)) (m : ℤ) (z : Fin d → ℤ) : Measure (Vec d) :=
  (τ (cube (latticePt m z) m))⁻¹ • (τ.restrict (cube (latticePt m z) m)).map (cellMap m z)

theorem measurable_cellMap (m : ℤ) (z : Fin d → ℤ) : Measurable (cellMap m z) :=
  Measurable.of_eval fun i ↦ ((measurable_pi_apply i).div_const _).sub_const _

theorem cellLaw_apply (τ : Measure (Vec d)) (m : ℤ) (z : Fin d → ℤ) {E : Set (Vec d)}
    (hE : MeasurableSet E) : cellLaw τ m z E = (τ (cube (latticePt m z) m))⁻¹ *
      τ (cube (latticePt m z) m ∩ cellMap m z ⁻¹' E) := by
  rw [cellLaw, Measure.smul_apply, Measure.map_apply (measurable_cellMap m z) hE,
    Measure.restrict_apply (measurable_cellMap m z hE), inter_comm, smul_eq_mul]

theorem isProbabilityMeasure_cellLaw {τ : Measure (Vec d)} [IsFiniteMeasure τ] {m : ℤ}
    {z : Fin d → ℤ} (h : τ (cube (latticePt m z) m) ≠ 0) : IsProbabilityMeasure (cellLaw τ m z) :=
  ⟨by rw [cellLaw_apply _ _ _ .univ, preimage_univ, inter_univ,
    ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩

private theorem two_mul_abs_centre_lt (α : ℕ → Digit d) (n : ℕ) (i : Fin d) : 2 * |centre α n i| + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp [centre]
  | succ n ih =>
    have h1 : |digitVal (α n i)| ≤ 1 := by
      rw [abs_le, digitVal]
      lia
    have h2 := abs_add_le (3 * centre α n i) (digitVal (α n i))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)] at h2
    change 2 * |3 * centre α n i + digitVal (α n i)| + 1 ≤ _
    rw [pow_succ]
    lia

/-- The cell of a word lies in `A_*`. -/
theorem cube_centre_subset (α : ℕ → Digit d) (n : ℕ) :
    cube (latticePt (-2 - (n : ℤ)) (centre α n)) (-2 - (n : ℤ)) ⊆ cube 0 (-2) := by
  intro x hx
  set s : ℝ := (3 : ℝ) ^ (-2 - (n : ℤ)) with hs
  have hs0 : 0 < s := by positivity
  have hsn : s * 3 ^ n = (3 : ℝ) ^ (-2 : ℤ) := by
    rw [hs, ← zpow_natCast, ← zpow_add₀ three_ne_zero, sub_add_cancel]
  rw [mem_cube_iff_norm_sub_lt] at hx ⊢
  rw [pi_norm_lt_iff (by positivity)] at hx ⊢
  intro i
  have h1 : |x i - s * centre α n i| < s / 2 := hx i
  have h2 : (2 : ℝ) * |(centre α n i : ℝ)| + 1 ≤ 3 ^ n := by exact_mod_cast two_mul_abs_centre_lt α n i
  have h3 := mul_le_mul_of_nonneg_left h2 hs0.le
  have h4 : |x i| ≤ |x i - s * centre α n i| + s * |(centre α n i : ℝ)| := by
    have := abs_add_le (x i - s * centre α n i) (s * centre α n i)
    rwa [sub_add_cancel, abs_mul, abs_of_pos hs0] at this
  rw [Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs, ← hsn]
  linarith

theorem cellOf_eq_zero {x : Vec d} (hx : x ∈ cube 0 (-2)) : cellOf (-2) x = 0 :=
  cellOf_eq_of_mem (by rwa [TwoLevel.latticePt_zero])

variable {τ : Measure (Vec d)}

/-- Up to the faces, the points of `A_*` with an address in a cylinder form a cell. -/
private theorem ae_mem_cylinder_iff (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) :
    ∀ᵐ x ∂τ, ∀ (α : ℕ → Digit d) (n : ℕ), (x ∈ cube 0 (-2) ∧ address x ∈ cylinder α n) ↔
      x ∈ cube (latticePt (-2 - (n : ℤ)) (centre α n)) (-2 - (n : ℤ)) := by
  filter_upwards [ae_cellOf_eq_iff hτ] with x hx α n
  constructor
  · rintro ⟨h0, h1⟩
    rw [← centre_eq_iff, centre_address (cellOf_eq_zero h0)] at h1
    exact (hx _ _).1 h1
  · intro h
    have h0 := cube_centre_subset α n h
    exact ⟨h0, by rw [← centre_eq_iff, centre_address (cellOf_eq_zero h0), cellOf_eq_of_mem h]⟩

variable [IsFiniteMeasure τ]

/-- `P`, the law of the triadic address of a point with the law `τ|_{A_*} / τ(A_*)`. -/
@[expose] noncomputable def triadicLaw (τ : Measure (Vec d)) [IsFiniteMeasure τ] (h0 : τ (cube 0 (-2)) ≠ 0) :
    ProbabilityMeasure (ℕ → Digit d) :=
  ⟨(τ (cube 0 (-2)))⁻¹ • (τ.restrict (cube 0 (-2))).map address, ⟨by
    rw [Measure.smul_apply, Measure.map_apply measurable_address .univ, preimage_univ, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩⟩

theorem triadicLaw_apply (h0 : τ (cube 0 (-2)) ≠ 0) {E : Set (ℕ → Digit d)} (hE : MeasurableSet E) :
    (triadicLaw τ h0 : Measure (ℕ → Digit d)) E = (τ (cube 0 (-2)))⁻¹ * τ (cube 0 (-2) ∩ address ⁻¹' E) := by
  change ((τ (cube 0 (-2)))⁻¹ • (τ.restrict (cube 0 (-2))).map address) E = _
  rw [Measure.smul_apply, Measure.map_apply measurable_address hE,
    Measure.restrict_apply (measurable_address hE), inter_comm, smul_eq_mul]

/-- `P` has the null sets of the image of `τ|_{A_*}`. -/
private theorem ae_triadicLaw (h0 : τ (cube 0 (-2)) ≠ 0) : ae (triadicLaw τ h0 : Measure (ℕ → Digit d)) =
    ae ((τ.restrict (cube 0 (-2))).map address) :=
  Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) _

/-- For almost every address of `P`, a property holds iff it holds at the address of almost every point. -/
theorem ae_triadicLaw_iff (h0 : τ (cube 0 (-2)) ≠ 0) {s : (ℕ → Digit d) → Prop} (hs : MeasurableSet {α | s α}) :
    (∀ᵐ α ∂(triadicLaw τ h0 : Measure (ℕ → Digit d)), s α) ↔ ∀ᵐ x ∂τ.restrict (cube 0 (-2)), s (address x) := by
  rw [ae_triadicLaw, ae_map_iff measurable_address.aemeasurable hs]

variable (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0)

include hτ in
/-- **The mass of a word** is the normalized mass of its cell. -/
theorem triadicLaw_cylinder (h0 : τ (cube 0 (-2)) ≠ 0) (α : ℕ → Digit d) (n : ℕ) :
    (triadicLaw τ h0 : Measure (ℕ → Digit d)) (cylinder α n) =
      (τ (cube 0 (-2)))⁻¹ * τ (cube (latticePt (-2 - (n : ℤ)) (centre α n)) (-2 - (n : ℤ))) := by
  rw [triadicLaw_apply h0 (measurableSet_cylinder _ _)]
  congr 1
  exact measure_congr (eventuallyEqSet_iff.2 ((ae_mem_cylinder_iff hτ).mono fun x hx ↦ hx α n))

include hτ in
/-- **The normalized measure of a state** is the normalized measure of the visited cell. -/
theorem map_point_tail_triadicLaw (h0 : τ (cube 0 (-2)) ≠ 0) {α : ℕ → Digit d} {n : ℕ}
    (hα : (triadicLaw τ h0 : Measure (ℕ → Digit d)) (cylinder α n) ≠ 0) :
    (tail (triadicLaw τ h0) n α : Measure (ℕ → Digit d)).map point =
      cellLaw τ (-2 - (n : ℤ)) (centre α n) := by
  have ha := measure_ne_top τ (cube 0 (-2))
  set t := τ (cube (latticePt (-2 - (n : ℤ)) (centre α n)) (-2 - (n : ℤ))) with ht
  have hi0 := ENNReal.inv_ne_zero.2 ha
  have hit := ENNReal.inv_ne_top.2 h0
  refine Measure.ext fun E hE ↦ ?_
  have hE' := continuous_point.measurable hE
  have h3 : τ (cube 0 (-2) ∩ address ⁻¹' (cylinder α n ∩ shift n ⁻¹' (point ⁻¹' E))) =
      τ (cube (latticePt (-2 - (n : ℤ)) (centre α n)) (-2 - (n : ℤ)) ∩ cellMap (-2 - (n : ℤ)) (centre α n) ⁻¹' E) := by
    refine measure_congr (eventuallyEqSet_iff.2 ((ae_mem_cylinder_iff hτ).mono fun x hx ↦ ?_))
    have h4 (h : x ∈ cube (latticePt (-2 - (n : ℤ)) (centre α n)) (-2 - (n : ℤ))) :
        point (shift n (address x)) = cellMap (-2 - (n : ℤ)) (centre α n) x := by
      funext i
      rw [point_shift_address (cellOf_eq_zero (cube_centre_subset α n h)), cellOf_eq_of_mem h, cellMap,
        zpow_sub₀ three_ne_zero, zpow_natCast, zpow_neg]
      field_simp
      ring
    constructor
    · rintro ⟨h5, h6, h7⟩
      have h8 := (hx α n).1 ⟨h5, h6⟩
      exact ⟨h8, show cellMap _ _ x ∈ E from h4 h8 ▸ h7⟩
    · rintro ⟨h5, h6⟩
      obtain ⟨h7, h8⟩ := (hx α n).2 h5
      exact ⟨h7, h8, show point (shift n (address x)) ∈ E from (h4 h5).symm ▸ h6⟩
  rw [Measure.map_apply continuous_point.measurable hE, tail_apply hα hE', cellLaw_apply _ _ _ hE, ← ht, ← h3,
    triadicLaw_cylinder hτ h0, ← ht, triadicLaw_apply h0 ((measurableSet_cylinder _ _).inter (measurable_shift n hE')),
    ENNReal.mul_inv (.inl hi0) (.inl hit), inv_inv, mul_mul_mul_comm, ENNReal.mul_inv_cancel h0 ha, one_mul]

include hτ in
open Classical in
/-- **A recurrent cell law with equal local dimensions.** Let the faces of all cells be `τ`-null and
`τ(A_*) > 0`. If for `τ`-almost every `x ∈ A_*` at least half of the laws `p_Q`, `Q` the cells of `x`
of the scales `-2 - (jH + B)`, `j < k`, lie in the closed set `F` for all large `k`, then `F` contains
a probability measure whose lower and upper local dimensions agree almost everywhere. -/
theorem exists_exact_of_recurrent
    (h0 : τ (cube 0 (-2)) ≠ 0) {F : Set (Measure (Vec d))}
    (hF : IsClosed {p : ProbabilityMeasure (Vec d) | (p : Measure (Vec d)) ∈ F})
    {H B : ℕ} (hB : B < H)
    (h : ∀ᵐ x ∂τ.restrict (cube 0 (-2)), ∀ᶠ k : ℕ in atTop, k ≤ 2 * {j ∈ Finset.range k |
      cellLaw τ (-2 - ((j * H + B : ℕ) : ℤ)) (cellOf (-2 - ((j * H + B : ℕ) : ℤ)) x) ∈ F}.card) :
    ∃ p ∈ F, IsProbabilityMeasure p ∧ ∀ᵐ y ∂p, lowerLocalDim p y = upperLocalDim p y := by
  let P := triadicLaw τ h0
  -- the law of the point of the state is the law of the cell
  have hlaw : ∀ᵐ x ∂τ.restrict (cube 0 (-2)), ∀ n : ℕ,
      (tail P n (address x) : Measure (ℕ → Digit d)).map point =
        cellLaw τ (-2 - (n : ℤ)) (cellOf (-2 - (n : ℤ)) x) := by
    have hpos := ae_cylinder_ne_zero P
    rw [ae_triadicLaw] at hpos
    filter_upwards [ae_of_ae_map measurable_address.aemeasurable hpos, ae_restrict_mem (measurableSet_cube 0 (-2))]
      with x hx hxA n
    rw [map_point_tail_triadicLaw hτ h0 (hx n), centre_address (cellOf_eq_zero hxA)]
  -- the closed set of laws of addresses
  let G : Set (ProbabilityMeasure (ℕ → Digit d)) :=
    {q | (q : Measure (ℕ → Digit d)).map point ∈ F}
  have hG : IsClosed G := hF.preimage (ProbabilityMeasure.continuous_map continuous_point)
  have hrec : ∀ᵐ α ∂(P : Measure (ℕ → Digit d)), ∀ᶠ k : ℕ in atTop,
      k ≤ 2 * {j ∈ Finset.range k | tail P (j * H + B) α ∈ G}.card := by
    refine (ae_triadicLaw_iff h0 ?_).2 ?_
    · simp only [eventually_atTop, ofPred_exists, ofPred_forall]
      refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
      refine measurableSet_le measurable_const ((measurable_card_filter _
        (E := fun j ↦ {α | tail P (j * H + B) α ∈ G}) fun j _ ↦ ?_).const_mul 2)
      exact (continuous_tail P _).measurable hG.measurableSet
    · filter_upwards [h, hlaw] with x hx hl
      refine hx.mono fun k hk ↦ hk.trans_eq ?_
      congr 2
      refine Finset.filter_congr fun j _ ↦ ?_
      rw [← hl]
      rfl
  obtain ⟨q, hq, hqt⟩ := exists_state_tendsto P hG hB hrec
  refine ⟨(q : Measure (ℕ → Digit d)).map point, hq,
    ⟨by rw [Measure.map_apply continuous_point.measurable .univ, preimage_univ, measure_univ]⟩, ?_⟩
  have hfin : IsFiniteMeasure ((q : Measure (ℕ → Digit d)).map point) := inferInstance
  have hm := (Blocks.measurable_localDim (κ := fun _ : Unit ↦ (q : Measure (ℕ → Digit d)).map point)
    (fun _ ↦ hfin) measurable_const).comp (measurable_prodMk_left (x := ()))
  exact (ae_map_iff continuous_point.measurable.aemeasurable
    (measurableSet_eq_fun hm.fst hm.snd)).2
    (ae_localDim_eq_of_cylinder (q : Measure (ℕ → Digit d)) hqt (ae_cylinder_ne_zero q))

end ScalarMultifractal.One.Pair
