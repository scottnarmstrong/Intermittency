module

public import IntermittentField.Signed.Ninth.Negative
public import IntermittentField.Inviscid.Cells.Diff
public import IntermittentField.Signed.Dual.Fourier
import IntermittentField.Genealogy.Descent.Point

/-!
# `(e.inv.faces)` on the cells of `A_*`, and bounded fields in `H^{-s}`

`sections/07-inviscid.tex:292-293`. On the regularity event the cell averages of the columns of `J^ν_0` and
`J^μ_0` differ, on a cell `Q ⊆ D` of scale `n`, by at most `2·3^{-n}` times the sum of the `L^∞(D)` distances
of `u^ν_0[e_k]`, `u^μ_0[e_k]` to the inviscid solution (`ivcells_entry_le`, from the face formula
`ivcells_face`). A bounded field supported in `D` has `H^{-s}` norm (`s ≥ 0`) at most its bound (Plancherel).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity FourierTransform
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- A measurable field bounded by `B` and supported in `D` lies in `H^{-s}` with norm at most `B` (`s ≥ 0`). -/
theorem cnlim_hasSobolevNormLE_bdd {s : ℝ} (hs : 0 ≤ s) {f : Vec d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : Measurable f) (hb : ∀ x, |f x| ≤ B) (hsupp : ∀ x ∉ D, f x = 0) :
    HasSobolevNormLE (-s) f B := by
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f (WithLp.ofLp x) with hF
  have hFm : Measurable F := hm.comp (PiLp.continuous_ofLp 2 _).measurable
  have hvol : volume (WithLp.ofLp ⁻¹' D : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage (ivneg_measurableSet_cube).nullMeasurableSet,
      ivneg_cube_volume]
    simp
  set S : Set (EuclideanSpace ℝ (Fin d)) := WithLp.ofLp ⁻¹' D with hS
  have hSm : MeasurableSet S := ivneg_measurableSet_cube.preimage (PiLp.continuous_ofLp 2 _).measurable
  have hF0 : ∀ x, x ∉ S → F x = 0 := fun x hx ↦ hsupp _ hx
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ, hvol]; simp⟩
  have hmemp : ∀ p : ℝ≥0∞, MemLp F p := fun p ↦ by
    have h1 : MemLp F p (volume.restrict S) :=
      MemLp.of_bound hFm.aestronglyMeasurable B (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hb _)
    have h2 : S.indicator F = F := by
      funext x; by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, hF0 x hx]
    rw [← h2]
    exact (memLp_indicator_iff_restrict hSm).2 h1
  have hint : Integrable F := memLp_one_iff_integrable.1 (hmemp 1)
  have hl2 : ∫⁻ x, ‖F x‖ₑ ^ 2 ≤ ENNReal.ofReal B ^ 2 := by
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 = ∫⁻ x in S, ‖F x‖ₑ ^ 2 := by
          refine (setLIntegral_eq_of_support_subset ?_).symm
          intro x hx
          by_contra hxS
          exact hx (by simp [hF0 x hxS])
      _ ≤ ∫⁻ x in S, ENNReal.ofReal B ^ 2 := by
          refine setLIntegral_mono' hSm fun x _ ↦ ?_
          gcongr
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hb _)
      _ = ENNReal.ofReal B ^ 2 := by rw [setLIntegral_const, hvol, mul_one]
  have hfun : (fun y : Vec d ↦ F (WithLp.toLp 2 y)) = f := by funext y; simp [hF]
  rw [← hfun]
  refine (sgdual_hasSobolevNormLE_iff (-s) hint (hmemp 2) B).2 ⟨hB, ?_⟩
  calc ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-s)) * ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
        ((F x : ℝ) : ℂ)) ξ‖ₑ ^ 2 ≤ ∫⁻ ξ, ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((F x : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
        refine lintegral_mono fun ξ ↦ ?_
        refine mul_le_of_le_one_left zero_le ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
          (le_add_of_nonneg_right (by positivity)) (by linarith))
    _ = ∫⁻ x, ‖F x‖ₑ ^ 2 := by
        refine (sgdual_lintegral_fourier_sq hint.ofReal (hmemp 2).ofReal).trans ?_
        exact lintegral_congr fun x ↦ by simp only [← ofReal_norm, RCLike.norm_ofReal, Real.norm_eq_abs]
    _ ≤ _ := hl2

/-- **`(e.inv.faces)` for cell averages** (07:292-293): on the regularity event, for `x ∈ D` and `n ≤ 0`,
`|P_n ∂_i u^ν_k (x) - P_n ∂_i u^μ_k (x)| ≤ 2·3^{-n}(‖u^ν - u⁰‖_∞ + ‖u^μ - u⁰‖_∞)`. -/
theorem cnlim_face [NeZero d] (hd : 2 ≤ d) (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M)
    (hT : ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M)
    (hinv : ∀ (m : ℤ) (ξ : Vec d), IsInviscidLimit m ξ ω (inviscidSolution m ξ ω))
    (ν μ : {v : ℝ // 0 < v}) (k i : Fin d) {n : ℤ} (hn : n ≤ 0) {x : Vec d} (hx : x ∈ D) :
    ENNReal.ofReal |ivcoarse_projection n (cnlim_col ν ω k) x i - ivcoarse_projection n (cnlim_col μ ω k) x i| ≤
      ENNReal.ofReal (2 * ((3 : ℝ) ^ n)⁻¹) *
        (ivcells_dist 0 (Pi.single k 1) ω ν + ivcells_dist 0 (Pi.single k 1) ω μ) := by
  have hQ := ivcoarse_cube_subset hn (gndesc_cellOf_mem hn hx)
  have h1 := ivcells_entry_le hd M hγ hω hT hinv hQ ν i k
  have h2 := ivcells_entry_le hd M hγ hω hT hinv hQ μ i k
  have e1 : ivcoarse_projection n (cnlim_col ν ω k) x i =
      cubeMatrix ν.2 0 0 (cube (ivcoarse_centre n (cellOf n x)) n) ω i k := rfl
  have e2 : ivcoarse_projection n (cnlim_col μ ω k) x i =
      cubeMatrix μ.2 0 0 (cube (ivcoarse_centre n (cellOf n x)) n) ω i k := rfl
  rw [e1, e2, mul_add]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := abs_sub_le (cubeMatrix ν.2 0 0 (cube (ivcoarse_centre n (cellOf n x)) n) ω i k)
    (inviscidCellMatrix 0 (ivcoarse_centre n (cellOf n x)) n ω i k)
    (cubeMatrix μ.2 0 0 (cube (ivcoarse_centre n (cellOf n x)) n) ω i k)
  linarith [abs_sub_comm (inviscidCellMatrix 0 (ivcoarse_centre n (cellOf n x)) n ω i k)
    (cubeMatrix μ.2 0 0 (cube (ivcoarse_centre n (cellOf n x)) n) ω i k)]

end IntermittentField
