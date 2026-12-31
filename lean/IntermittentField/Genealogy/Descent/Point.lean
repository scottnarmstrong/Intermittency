module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Genealogy.Descent.Strip
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Genealogy.Descent.Range
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration

/-! # The remark at `06:34`, point form

If `x` is a random point of `□_k` with law at most `K / |□_k|` times Lebesgue measure on `□_k`, independent of the
shells `Y`, then the cell `cellOf n x` has law at most `K` times uniform on the cells of scale `n` in `□_k`, and
expected values of nonnegative functions of (cell, shells) are at most `K` times the expected cell averages.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem gndesc_measurable_cellOf (n : ℤ) : Measurable (cellOf (d := d) n) :=
  Measurable.of_eval fun i ↦ by
    show Measurable fun a : Vec d ↦ round (a i / (3 : ℝ) ^ n)
    rw [show (fun a : Vec d ↦ round (a i / (3 : ℝ) ^ n)) = fun a ↦ ⌊a i / (3 : ℝ) ^ n + 1 / 2⌋ from
      funext fun a ↦ round_eq _]
    exact Measurable.floor (((measurable_pi_apply i).div_const _).add_const _)

/-- The cell of a point of `□_k` has index in `cellIndex d n k`. -/
theorem gndesc_cellOf_mem {n k : ℤ} (hnk : n ≤ k) {x : Vec d} (hx : x ∈ cube (0 : Vec d) k) :
    cellOf n x ∈ cellIndex d n k := by
  rw [gndesc_strip_cube, Set.mem_univ_pi] at hx
  simp only [cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff, Pi.smul_apply, smul_eq_mul]
  intro i
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  set m := (k - n).toNat with hm
  have hk : (3 : ℝ) ^ k = 3 ^ n * (((3 ^ m : ℕ) : ℤ) : ℝ) := by
    rw [hm]; push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hu : |x i / 3 ^ n| < (((3 ^ m : ℕ) : ℤ) : ℝ) / 2 := by
    rw [abs_div, abs_of_pos h3, div_lt_iff₀ h3, abs_lt]
    obtain ⟨h1, h2⟩ := hx i
    constructor <;> nlinarith
  have hr := abs_sub_round (x i / 3 ^ n)
  set z := round (x i / 3 ^ n) with hz
  have hodd : Odd (((3 ^ m : ℕ) : ℤ)) := by simpa using Odd.pow (by decide : Odd (3 : ℤ)) (n := m)
  obtain ⟨t, ht⟩ := hodd
  have e1 : (2 * z : ℝ) < ((3 ^ m : ℕ) : ℤ) + 1 := by
    have := abs_lt.1 hu; have := abs_le.1 hr; linarith [this]
  have e2 : -(((3 ^ m : ℕ) : ℤ) : ℝ) - 1 < 2 * z := by
    have := abs_lt.1 hu; have := abs_le.1 hr; linarith [this]
  have e1' : 2 * z < ((3 ^ m : ℕ) : ℤ) + 1 := by exact_mod_cast e1
  have e2' : -((3 ^ m : ℕ) : ℤ) - 1 < 2 * z := by exact_mod_cast e2
  have f1 : (2 * z : ℝ) < ((3 ^ m : ℕ) : ℤ) := by
    have : 2 * z < ((3 ^ m : ℕ) : ℤ) := by omega
    exact_mod_cast this
  have f2 : -(((3 ^ m : ℕ) : ℤ) : ℝ) < 2 * z := by
    have : -((3 ^ m : ℕ) : ℤ) < 2 * z := by omega
    exact_mod_cast this
  have hz' : cellOf n x i = z := rfl
  rw [hz', hk]
  constructor <;> nlinarith

/-- The law of the cell of a random point with density at most `K |□_k|⁻¹` is at most `K` times the uniform law
on `cellIndex d n k`. -/
theorem gndesc_cellOf_law_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → Vec d}
    (hx : AEMeasurable x P) {K : ℝ} (hK : 0 ≤ K) {n k : ℤ} (hnk : n ≤ k)
    (hdens : P.map x ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) k)) •
      volume.restrict (cube (0 : Vec d) k)) (y : Fin d → ℤ) :
    P {ω | cellOf n (x ω) = y} ≤ ENNReal.ofReal K * (Nat.card (cellIndex d n k) : ℝ≥0∞)⁻¹ := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have hmeascu : MeasurableSet (cube (0 : Vec d) k) := by
    rw [gndesc_strip_cube]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hsub : {z : Vec d | cellOf n z = y} ⊆ Set.univ.pi fun i ↦
      Set.Ico ((y i - 1 / 2) * (3 : ℝ) ^ n) ((y i + 1 / 2) * (3 : ℝ) ^ n) := by
    intro z hz
    rw [Set.mem_univ_pi]
    intro i
    have : ⌊z i / (3 : ℝ) ^ n + 1 / 2⌋ = y i := by
      rw [← round_eq]; exact congrFun hz i
    rw [Int.floor_eq_iff] at this
    obtain ⟨h1, h2⟩ := this
    exact ⟨(le_div_iff₀ h3).1 (by linarith), (div_lt_iff₀ h3).1 (by linarith)⟩
  have hvolB : volume {z : Vec d | cellOf n z = y} ≤ ENNReal.ofReal ((3 : ℝ) ^ n) ^ d := by
    refine (measure_mono hsub).trans ?_
    rw [volume_pi_pi]
    have : ∀ i : Fin d, ((y i : ℝ) + 1 / 2) * (3 : ℝ) ^ n - ((y i : ℝ) - 1 / 2) * (3 : ℝ) ^ n = (3 : ℝ) ^ n :=
      fun i ↦ by ring
    simp only [Real.volume_Ico, this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact le_rfl
  calc P {ω | cellOf n (x ω) = y} ≤ P.map x {z | cellOf n z = y} :=
        Measure.le_map_apply (s := {z | cellOf n z = y}) hx
    _ ≤ ((ENNReal.ofReal K / volume (cube (0 : Vec d) k)) • volume.restrict (cube (0 : Vec d) k))
          {z | cellOf n z = y} := hdens _
    _ ≤ ENNReal.ofReal K / volume (cube (0 : Vec d) k) * ENNReal.ofReal ((3 : ℝ) ^ n) ^ d := by
        simp only [Measure.smul_apply, smul_eq_mul]
        refine mul_le_mul' le_rfl ?_
        exact (Measure.restrict_apply_le _ _).trans hvolB
    _ = _ := by
        have h3k : (0 : ℝ) < 3 ^ k := zpow_pos (by norm_num) _
        have hk : (3 : ℝ) ^ k = 3 ^ n * 3 ^ (k - n).toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]; congr 1; ring
        rw [gndesc_strip_volume_cube, Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow hnk,
          ← ENNReal.ofReal_pow h3k.le, ← ENNReal.ofReal_pow h3.le,
          ← ENNReal.ofReal_div_of_pos (pow_pos h3k d), ← ENNReal.ofReal_mul (div_nonneg hK (pow_pos h3k d).le)]
        rw [show (((3 ^ (d * (k - n).toNat) : ℕ)) : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ) ^ (d * (k - n).toNat)) by
            rw [ENNReal.ofReal_pow (by norm_num)]; simp,
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul hK]
        congr 1
        rw [hk, mul_pow, pow_mul']
        field_simp

/-- The remark at `06:34`, point form: if `x` is a random point of `□_k` with law at most `K / |□_k|` times Lebesgue
measure, independent of the shells `Y`, then for `F ≥ 0`, `E[F(cell of x, Y)]` is at most `K` times the expected cell
average of `F(·, Y)` over the cells of scale `n` in `□_k`. -/
theorem gndesc_lintegral_point {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {x : Ω → Vec d} {Y : Ω → Ω'} (hx : Measurable x) (hY : Measurable Y) (hind : IndepFun x Y P)
    {K : ℝ} (hK : 0 ≤ K) {n k : ℤ} (hnk : n ≤ k)
    (hdens : P.map x ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) k)) •
      volume.restrict (cube (0 : Vec d) k))
    (F : (Fin d → ℤ) → Ω' → ℝ) (hF : ∀ y, AEMeasurable (F y) (P.map Y)) (hF0 : ∀ y w, 0 ≤ F y w) :
    ∫⁻ ω, ENNReal.ofReal (F (cellOf n (x ω)) (Y ω)) ∂P ≤
      ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ F y (Y ω)) ∂P := by
  have hS : (cellIndex d n k).Finite := finite_cellIndex d n k
  have := hS.to_subtype
  have := Fintype.ofFinite (cellIndex d n k)
  have hFY : ∀ y, AEMeasurable (fun ω ↦ F y (Y ω)) P := fun y ↦ (hF y).comp_aemeasurable hY.aemeasurable
  have hBm : ∀ y, MeasurableSet {z : Vec d | cellOf n z = y} := fun y ↦
    gndesc_measurable_cellOf n (measurableSet_singleton y)
  have hae := gndesc_ae_mem_cube hx.aemeasurable hdens
  have hdec : ∫⁻ ω, ENNReal.ofReal (F (cellOf n (x ω)) (Y ω)) ∂P =
      ∑ y : cellIndex d n k, P {ω | cellOf n (x ω) = y} * ∫⁻ ω, ENNReal.ofReal (F y (Y ω)) ∂P := by
    have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (F (cellOf n (x ω)) (Y ω)) =
        ∑ y : cellIndex d n k, (x ⁻¹' {z : Vec d | cellOf n z = y}).indicator
          (fun ω ↦ ENNReal.ofReal (F y (Y ω))) ω := by
      filter_upwards [hae] with ω hω
      have hc := gndesc_cellOf_mem hnk hω
      rw [Finset.sum_eq_single (⟨cellOf n (x ω), hc⟩ : cellIndex d n k)]
      · simp
      · intro y _ hy
        have : ω ∉ x ⁻¹' {z : Vec d | cellOf n z = y} := fun h ↦ hy (Subtype.ext h.symm)
        exact Set.indicator_of_notMem this _
      · simp
    rw [lintegral_congr_ae h1, lintegral_finsetSum' _ fun (y : cellIndex d n k) _ ↦
      (hFY y).ennreal_ofReal.indicator (hx (hBm y))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hfun : (x ⁻¹' {z : Vec d | cellOf n z = y}).indicator (fun ω ↦ ENNReal.ofReal (F y (Y ω))) =
        fun ω ↦ ({z : Vec d | cellOf n z = y}.indicator (1 : Vec d → ℝ≥0∞) ∘ x) ω *
          ((fun w ↦ ENNReal.ofReal (F y w)) ∘ Y) ω := by
      funext ω
      by_cases h : cellOf n (x ω) = y <;> simp [Set.indicator, h]
    have hi := hind.comp₀ hx.aemeasurable hY.aemeasurable
      (φ := {z : Vec d | cellOf n z = y}.indicator (1 : Vec d → ℝ≥0∞))
      (ψ := fun w ↦ ENNReal.ofReal (F y w))
      (measurable_one.indicator (hBm y)).aemeasurable (hF y).ennreal_ofReal
    rw [hfun]
    refine (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (((measurable_one.indicator (hBm y)).comp hx).aemeasurable) (hFY y).ennreal_ofReal hi).trans ?_
    congr 1
    rw [show ({z : Vec d | cellOf n z = y}.indicator (1 : Vec d → ℝ≥0∞) ∘ x) =
      (x ⁻¹' {z : Vec d | cellOf n z = y}).indicator 1 from by
        funext ω; simp [Set.indicator]]
    exact lintegral_indicator_one (hx (hBm y))
  rw [hdec]
  have := gndesc_lintegral_weighted hS (fun y : cellIndex d n k ↦ P {ω | cellOf n (x ω) = y})
    (K := ENNReal.ofReal K) (fun y ↦ gndesc_cellOf_law_le hx.aemeasurable hK hnk hdens y)
    (fun y ω ↦ F y (Y ω)) (fun y ↦ hFY y) (fun y ω ↦ hF0 _ _)
  simpa only [finsum_eq_sum_of_fintype] using this

end IntermittentField
