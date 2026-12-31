module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Dissipation.Moments.Osc.Ancestors
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Cubes.Oscillation.Product
import LagrangianIntermittency.Floor.Range.Cell
import LagrangianIntermittency.Similarity.Moments.Cell
import LagrangianIntermittency.Similarity.Moments.Err
import LagrangianIntermittency.Similarity.Moments.Lower
import LagrangianIntermittency.Similarity.Moments.Sigma
import LagrangianIntermittency.Similarity.Ratios.Measurable
import ScalarMultifractal.Typical.Height.Gradient
import ScalarMultifractal.Typical.Height.Oscillation

/-! # The energy of a cell below the first order (Proposition 10.8, Steps 3 and 4)

Source: `sections/10b-heights.tex:71-73`. For `3/4 ≤ q ≤ 1` the moment of order `q` of `D_Q/σ̄_n` is bounded from below by
that of the mean gradient of the cell, and from above by that of the oscillation on `y + □_{n+3}`, by Hölder's inequality with
the exponents `h` and `(1 - 1/h)⁻¹`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

variable {d : ℕ}

/-- Hölder's inequality for the average over finitely many cells and the shells. -/
private theorem lintegral_cellAvg_le_rpow_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {I : Set (Fin d → ℤ)} [Fintype I] {u f g : I → Ω → ℝ} (hf : ∀ y, Measurable (f y)) (hg : ∀ y, Measurable (g y))
    (hf0 : ∀ y ω, 0 ≤ f y ω) (hg0 : ∀ y ω, 0 ≤ g y ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : ∀ y ω, u y ω ≤ f y ω ^ a * g y ω ^ b) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ u y ω) ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂μ) ^ a *
        (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ g y ω) ∂μ) ^ b := by
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (gndesc_cellAvg_mono I.toFinite fun y ↦ hu y ω)).trans ?_
  have hz {f : I → Ω → ℝ} (hf : ∀ y, Measurable (f y)) : Measurable fun z : Ω × I ↦ ENNReal.ofReal (f z.2 z.1) :=
    (measurable_from_prod_countable_left (f := fun z : Ω × I ↦ f z.2 z.1) hf).ennreal_ofReal
  rw [liosc_lintegral_cellAvg_prod μ I (fun y ω ↦ f y ω ^ a * g y ω ^ b) (fun y ↦ ((hf y).pow_const a).mul ((hg y).pow_const b))
      fun y ω ↦ mul_nonneg (Real.rpow_nonneg (hf0 y ω) _) (Real.rpow_nonneg (hg0 y ω) _),
    liosc_lintegral_cellAvg_prod μ I f hf hf0, liosc_lintegral_cellAvg_prod μ I g hg hg0]
  refine le_trans (lintegral_mono fun z ↦ ?_)
    (ENNReal.lintegral_mul_norm_pow_le (hz hf).aemeasurable (hz hg).aemeasurable ha hb hab)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hf0 _ _) _), ENNReal.ofReal_rpow_of_nonneg (hf0 _ _) ha,
    ENNReal.ofReal_rpow_of_nonneg (hg0 _ _) hb]

/-- The error of the cells: `E[K^s (1 + ℰ)^s]` at orders `1 ≤ s ≤ 6 h`, for cubes centred at the cells. -/
private theorem exists_error_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → 16 ≤ (blockLength κ γ : ℝ) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n k m : ℤ, k ≤ m → ∀ s : ℝ, 1 ≤ s → s ≤ 6 * blockLength κ γ → ∀ K : ℝ, 0 ≤ K → ∀ e : ℝ,
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          K ^ e * (1 + cubeError M m (latticePt n y) k (1 / 8) ω) ^ s) ∂M.P.toMeasure ≤
        ENNReal.ofReal (K ^ e * 2 ^ s) := by
  obtain ⟨c₄, C₄, hc₄, hC₄, H⟩ := limomA_err d hd cstar hcstar
  obtain ⟨γ₀, hγ₀, -, hh⟩ := exists_threshold hκ.1 16 6 (c := min c₄ (C₄ ^ 2)⁻¹) (by positivity)
  refine ⟨γ₀, hγ₀, fun γ hγ hle ↦ ⟨(hh γ hγ hle).1, fun M hM hrot n k m hkm s hs hsh K hK e ↦ ?_⟩⟩
  have := neZero_of_model M
  have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
  have : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  have hE0 (z : Vec d) (ω : ℤ → ShellField d) : 0 ≤ 1 + cubeError M m z k (1 / 8) ω :=
    add_nonneg zero_le_one (homogErrorS_nonneg (by norm_num) ..)
  have hs1 : s * γ ≤ min c₄ (C₄ ^ 2)⁻¹ := (mul_le_mul_of_nonneg_right hsh hγ.le).trans (hh γ hγ hle).2.1
  have hs2 : C₄ ^ 2 * (s * γ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hs1.trans (min_le_right _ _)) (sq_nonneg C₄)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  refine limomA_lintegral_cellAvg_le M.P.toMeasure (cellIndex d n (m - 2))
    (fun y ω ↦ K ^ e * (1 + cubeError M m (latticePt n y) k (1 / 8) ω) ^ s) (fun y ↦ ?_) (fun y ω ↦ ?_) fun y ↦ ?_
  · exact ((measurable_const.add (limomA_measurable_cubeError M m _ k)).pow_const _).const_mul _
  · exact mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (hE0 _ _) _)
  · simp only [ENNReal.ofReal_mul (Real.rpow_nonneg hK e)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (H γ hγ M hM hrot m _ k hkm s hs (hs1.trans (min_le_left _ _)) hs2)

/-- The dissipation of a cell of `□_{m-2}` in units of `σ̄_n` is measurable and nonnegative. -/
private theorem measurable_nonneg_dissipation (M : ABKModel d) {n m : ℤ} (hnm : n + 2 ≤ m) (ξ : Vec d)
    (y : cellIndex d n (m - 2)) :
    (Measurable fun ω ↦ dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ∧
      ∀ ω, 0 ≤ dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n :=
  ⟨(liratio_measurable_dissipation M m n _ ξ (liosc_cube_subset (j := n) (by omega) y.2)).div_const _, fun _ ↦
    div_nonneg (compare_average_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
      (Annealed.sigmaBar M n).2.le⟩

/-- `1 - 1/h` for `h ≥ 16`. -/
private theorem theta_bounds {h : ℝ} (hh : 16 ≤ h) :
    15 / 16 ≤ 1 - 1 / h ∧ 1 - 1 / h ≤ 1 ∧ 1 - 1 / h + 1 / h = 1 ∧ (1 - 1 / h) * h = h - 1 := by
  have h1 : 1 / h ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hh
  have h2 : 0 ≤ 1 / h := by positivity
  refine ⟨by linarith, by linarith, by ring, ?_⟩
  have : h ≠ 0 := by linarith
  field_simp

/-- **Step 3.** The lower bound for the orders `3/4 ≤ q ≤ 1`. -/
theorem exists_lower_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ q : ℝ, 3 / 4 ≤ q → q ≤ 1 → ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n m : ℤ, n + 2 ≤ m →
      molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      let H := height M.nu γ cstar m n
      ENNReal.ofReal (Real.exp (growthExponent d (2 * q) * H - C * (1 + H / blockLength κ γ))) ≤
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, H1⟩ := exists_ancestor_moment d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, H2⟩ := exists_error_moment d hd cstar hcstar κ hκ
  refine ⟨2 * (C + Real.log 8) + 2, min γ₁ γ₂, by positivity, by positivity,
    fun γ hγ hle M hM hrot q hq hq1 ξ hξ n m hnm hρ ↦ ?_⟩
  obtain ⟨hh, H2⟩ := H2 γ hγ (hle.trans (min_le_right _ _))
  intro H
  set h : ℝ := (blockLength κ γ : ℝ)
  obtain ⟨ht1, ht2, ht3, ht4⟩ := theta_bounds hh
  set θ : ℝ := 1 - 1 / h with hθ
  have hh0 : 0 < h := by linarith
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
  have hqθ : 1 ≤ 2 * (q * θ) := by nlinarith
  have hσ : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have h1 := (H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot (2 * (q * θ)) hqθ (by nlinarith) ξ hξ n n m le_rfl hnm hρ).1
  have h2 := lintegral_cellAvg_le_rpow_mul M.P.toMeasure (I := cellIndex d n (m - 2))
    (u := fun y ω ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0
      (cube (latticePt n (SecondOrder.soCentre n (n + 2) y)) n) ω) ξ) ^ (2 * (q * θ)))
    (f := fun y ω ↦ (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q)
    (g := fun y ω ↦ (2 : ℝ) ^ (q * (h - 1)) * (1 + cubeError M m (latticePt n y) n (1 / 8) ω) ^ (2 * (q * (h - 1))))
    (fun y ↦ (measurable_nonneg_dissipation M hnm ξ y).1.pow_const q)
    (fun y ↦ ((measurable_const.add (limomA_measurable_cubeError M m _ n)).pow_const _).const_mul _)
    (fun y ω ↦ Real.rpow_nonneg ((measurable_nonneg_dissipation M hnm ξ y).2 ω) _)
    (fun y ω ↦ mul_nonneg (by positivity)
      (Real.rpow_nonneg (add_nonneg zero_le_one (homogErrorS_nonneg (by norm_num) ..)) _))
    (a := θ) (b := 1 / h) (by linarith) (by positivity) ht3 fun y ω ↦ ?_
  · have h3 := h1.trans (h2.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (H2 M hM hrot n n m (by omega) (2 * (q * (h - 1))) (by nlinarith) (by nlinarith) 2 zero_le_two _) (by positivity))))
    have e8 : ((2 : ℝ) ^ (q * (h - 1)) * 2 ^ (2 * (q * (h - 1)))) ^ (1 / h) ≤ 8 := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [mul_one_div, div_le_iff₀ hh0]
      nlinarith
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h3
    set X := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure
    have h4 := h3.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal e8))
    have h5 : ENNReal.ofReal (Real.exp (growthExponent d (2 * (q * θ)) * H - C * (1 + H / h) - Real.log 8)) ≤ X ^ θ := by
      rw [Real.exp_sub _ (Real.log 8), Real.exp_log (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
      exact ENNReal.div_le_of_le_mul h4
    have h6 := ENNReal.rpow_le_rpow h5 (show 0 ≤ 1 / θ by positivity)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul] at h6
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans h6
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hA : growthExponent d (2 * q) * θ = growthExponent d (2 * (q * θ)) +
        (2 * q * θ) * (2 * q) / (2 * (d + 2)) * (1 / h) := by
      rw [show (1 : ℝ) / h = 1 - θ by rw [hθ]; ring]
      unfold growthExponent
      field_simp
      ring
    have hB : (2 * q * θ) * (2 * q) / (2 * (d + 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ θ)]
    have hHh : 0 ≤ H / h := by positivity
    have hC1 : (C + Real.log 8) * (1 + H / h) ≤ (2 * (C + Real.log 8)) * (1 + H / h) * θ := by
      have : 0 ≤ (C + Real.log 8) * (1 + H / h) := by positivity
      nlinarith
    have hC2 : H / h ≤ 2 * (1 + H / h) * θ := by nlinarith
    have hC3 : (2 * q * θ) * (2 * q) / (2 * (d + 2)) * (1 / h) * H ≤ H / h := by
      rw [mul_assoc, one_div_mul_eq_div]
      exact mul_le_of_le_one_left hHh hB
    have hl8 : 0 ≤ Real.log 8 * (H / h) := by positivity
    linear_combination H * hA + hC1 + hC2 + hC3 + hl8
  · have hso : SecondOrder.soCentre n (n + 2) (y : Fin d → ℤ) = y :=
      SecondOrder.soCentre_eq le_rfl (fun _ ↦ by simp) (by
        simpa only [sub_self] using Proof.recurrence_zero_mem_cellIndex d n (n + 2 - 2))
    have h1 := limomA_col_sq_le d hd cstar hcstar γ M hM hrot hnm y.2 ξ ω
    rw [lirange_cellMatrix_eq_cubeMatrix M hnm y ω] at h1
    rw [hso]
    have hE : 0 ≤ cubeError M m (latticePt n y) n (1 / 8) ω := homogErrorS_nonneg (by norm_num) ..
    obtain ⟨-, hY⟩ := measurable_nonneg_dissipation M hnm ξ y
    have hY := hY ω
    set E := cubeError M m (latticePt n y) n (1 / 8) ω
    set Y := dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n with hYdef
    set v := vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)
    have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hv : v ^ 2 ≤ Y * (2 * (1 + E) ^ 2) := by
      have h2 : v ^ 2 ≤ Y * (1 + Real.sqrt 2 * E + 2 * E ^ 2) := by
        rw [hYdef, div_mul_eq_mul_div, le_div_iff₀ hσ]
        linarith only [h1]
      exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hY)
    have hE1 : 0 ≤ 1 + E := by linarith
    calc v ^ (2 * (q * θ)) = (v ^ 2) ^ (q * θ) := limomA_rpow_two_mul (vecNorm_nonneg _) _
      _ ≤ (Y * (2 * (1 + E) ^ 2)) ^ (q * θ) := Real.rpow_le_rpow (sq_nonneg _) hv (by nlinarith)
      _ = (Y ^ q) ^ θ * (2 ^ (q * (h - 1)) * (1 + E) ^ (2 * (q * (h - 1)))) ^ (1 / h) := by
        have e : q * (h - 1) * (1 / h) = q * θ := by
          rw [← ht4]
          field_simp
        rw [Real.mul_rpow hY (by positivity), Real.rpow_mul hY, limomA_rpow_two_mul hE1,
          ← Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul (show 0 ≤ 2 * (1 + E) ^ 2 by positivity) (q * (h - 1)), e]

/-- The orders of Step 4: `r = 2 q/θ` and `r' = 2 q/θ²`. -/
private theorem upper_orders {q h : ℝ} (hh : 16 ≤ h) (hq : 3 / 4 ≤ q) (hq1 : q ≤ 1) :
    1 ≤ 2 * q / (1 - 1 / h) ∧ 1 ≤ 2 * q / (1 - 1 / h) ^ 2 ∧ 2 * q / (1 - 1 / h) ^ 2 ≤ 5 / 2 ∧
      1 / (2 * q / (1 - 1 / h)) = 1 / (2 * q / (1 - 1 / h) * h) + 1 / (2 * q / (1 - 1 / h) ^ 2) ∧
      1 ≤ 1 / (1 - 1 / h) ^ 2 ∧ 1 / (1 - 1 / h) ^ 2 ≤ 1 + 3 / h := by
  obtain ⟨ht1, ht2, -, -⟩ := theta_bounds hh
  have hh0 : 0 < h := by linarith
  have e2 : 1 / h = 1 - (1 - 1 / h) := by ring
  have e3 : 3 / h = 3 * (1 - (1 - 1 / h)) := by ring
  rw [e3]
  have e4 : 1 / (2 * q / (1 - 1 / h) * h) = 1 / (2 * q / (1 - 1 / h)) * (1 / h) := by rw [one_div_mul_one_div]
  rw [e4]
  generalize 1 - 1 / h = θ at *
  rw [e2]
  have ht0 : 0 < θ := by linarith
  have hq0 : 0 < q := by linarith
  have hsq : 225 / 256 ≤ θ ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ ht0]; linarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · field_simp; ring
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ (1 - θ) * (3 * θ ^ 2 - θ - 1) := mul_nonneg (by linarith) (by nlinarith)
    linarith

/-- The exponent of Step 4. -/
private theorem upper_exponent (d : ℕ) (hd : 2 ≤ d) {q h H C L : ℝ} (hh : 16 ≤ h) (hq : 3 / 4 ≤ q) (hq1 : q ≤ 1)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    (growthExponent d (2 * q / (1 - 1 / h) ^ 2) / (2 * q / (1 - 1 / h) ^ 2) * H + C * (1 + H / h)) * (2 * q / (1 - 1 / h)) *
        (1 - 1 / h) + L ≤ growthExponent d (2 * q) * H + (2 * C + 2 + L) * (1 + H / h) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := upper_orders hh hq hq1
  obtain ⟨ht1, -, -, -⟩ := theta_bounds hh
  have hh0 : 0 < h := by linarith
  have hHh : 0 ≤ H / h := by positivity
  generalize 1 - 1 / h = θ at *
  have ht0 : 0 < θ := by linarith
  have hq0 : 0 < q := by linarith
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e : 2 * q / θ * θ = 2 * q := by field_simp
  rw [mul_assoc _ (2 * q / θ) θ, e]
  have hA : growthExponent d (2 * q / θ ^ 2) / (2 * q / θ ^ 2) * (2 * q) = growthExponent d (2 * q) +
      (2 * q) * (2 * q) / (2 * (d + 2)) * (1 / θ ^ 2 - 1) := by
    unfold growthExponent
    field_simp
    ring
  have hB : (2 * q) * (2 * q) / (2 * (d + 2)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hC1 : (2 * q) * (2 * q) / (2 * (d + 2)) * (1 / θ ^ 2 - 1) * H ≤ 2 * (1 + H / h) := by
    calc _ ≤ 1 / 2 * (3 / h) * H := by gcongr; linarith
      _ = 3 / 2 * (H / h) := by ring
      _ ≤ _ := by linarith
  have hC2 : C * (1 + H / h) * (2 * q) ≤ C * (1 + H / h) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hC3 : 0 ≤ L * (H / h) := by positivity
  linear_combination H * hA + hC1 + hC2 + hC3

/-- The pointwise bound of Step 4. -/
private theorem upper_pointwise {q h θ Y O E K : ℝ} (hh : 0 < h) (hθ : 0 < θ) (hq : 0 ≤ q) (hY : 0 ≤ Y) (hO : 0 ≤ O)
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hv : Y ≤ O ^ 2 * (K * E ^ 4)) :
    Y ^ q ≤ (O ^ (2 * q / θ)) ^ θ * (K ^ (q * h) * E ^ (4 * (q * h))) ^ (1 / h) := by
  have e1 : (O ^ (2 * q / θ)) ^ θ = (O ^ 2) ^ q := by
    rw [← Real.rpow_mul hO, ← limomA_rpow_two_mul hO]
    congr 1
    field_simp
  have e2 : (K ^ (q * h) * E ^ (4 * (q * h))) ^ (1 / h) = (K * E ^ 4) ^ q := by
    have e3 : E ^ (4 * (q * h)) = (E ^ 4) ^ (q * h) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hE]
      norm_num
    rw [e3, ← Real.mul_rpow hK (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
  rw [e1, e2, ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow hY hv hq

/-- The constant of Step 4. -/
private theorem upper_constant {q h K : ℝ} (hh : 0 < h) (hq1 : q ≤ 1) (hK : 1 ≤ K) :
    (K ^ (q * h) * 2 ^ (4 * (q * h))) ^ (1 / h) ≤ K * 16 := by
  have hK0 : 0 ≤ K := by linarith
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK0, ← Real.rpow_mul (by norm_num),
    show q * h * (1 / h) = q by field_simp, show 4 * (q * h) * (1 / h) = 4 * q by field_simp]
  refine mul_le_mul (Real.rpow_le_self_of_one_le hK hq1) ?_ (by positivity) hK0
  calc (2 : ℝ) ^ (4 * q) ≤ 2 ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 16 := by norm_num

/-- **Step 4.** The upper bound for the orders `3/4 ≤ q ≤ 1`, at scales `m ≥ n + k_b + 6`. -/
theorem exists_upper_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (kb : ℕ) (C γ₀ : ℝ), 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ q : ℝ, 3 / 4 ≤ q → q ≤ 1 → ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n m : ℤ, n + kb + 6 ≤ m →
      molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      let H := height M.nu γ cstar m n
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (growthExponent d (2 * q) * H + C * (1 + H / blockLength κ γ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨kb, C, γ₁, hC, hγ₁, H1⟩ := exists_oscillation_moment d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, H2⟩ := exists_error_moment d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, -, H3⟩ := limomA_sigma d hd cstar hcstar
  obtain ⟨Cb, hCb, H4⟩ := limomA_dissipation_le_osc d hd cstar hcstar
  set K : ℝ := Cb * Real.exp 1 with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hCb (Real.one_le_exp zero_le_one)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hK16 : 0 < K * 16 := by linarith
  have hlK : 0 ≤ Real.log (K * 16) := Real.log_nonneg (by linarith)
  refine ⟨kb, 2 * C + 2 + Real.log (K * 16), min γ₁ (min γ₂ γ₃), by positivity, by positivity,
    fun γ hγ hle M hM hrot q hq hq1 ξ hξ n m hnm hρ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh, H2⟩ := H2 γ hγ hle.2.1
  intro H
  set h : ℝ := (blockLength κ γ : ℝ)
  obtain ⟨ht1, -, ht3, -⟩ := theta_bounds hh
  obtain ⟨hr, hr', hr'P, hrr, -, -⟩ := upper_orders hh hq hq1
  have hh0 : 0 < h := by linarith
  have ht0 : 0 < 1 - 1 / h := by linarith
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hqh : 12 ≤ q * h := by nlinarith
  have hqh' : q * h ≤ h := mul_le_of_le_one_left hh0.le hq1
  have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
  have hM0 (y : Fin d → ℤ) (ω : ℤ → ShellField d) : 0 ≤ chainOscillation M m ξ n y (n + 3) ω := by
    unfold chainOscillation cubeOscillation normalizedL2On
    positivity
  have hE0 (y : Fin d → ℤ) (ω : ℤ → ShellField d) : 0 ≤ 1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω :=
    add_nonneg zero_le_one (homogErrorS_nonneg (by norm_num) ..)
  have h1 := H1 γ hγ hle.1 M hM hrot ξ hξ n m hnm hρ _ _ hr hr' hr'P hrr
  have h2 := lintegral_cellAvg_le_rpow_mul M.P.toMeasure (I := cellIndex d n (m - 2))
    (u := fun y ω ↦ (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q)
    (f := fun y ω ↦ chainOscillation M m ξ n y (n + 3) ω ^ (2 * q / (1 - 1 / h)))
    (g := fun y ω ↦ K ^ (q * h) * (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ (4 * (q * h)))
    (fun y ↦ (limomA_measurable_chainOscillation M m ξ (by omega) y.2).pow_const _)
    (fun y ↦ ((measurable_const.add (limomA_measurable_cubeError M m _ _)).pow_const _).const_mul _)
    (fun y ω ↦ Real.rpow_nonneg (hM0 y ω) _)
    (fun y ω ↦ mul_nonneg (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg (hE0 y ω) _))
    ht0.le (one_div_nonneg.2 hh0.le) ht3 fun y ω ↦ by
      refine upper_pointwise hh0 ht0 (by linarith) ((measurable_nonneg_dissipation M (by omega) ξ y).2 ω) (hM0 y ω)
        (hE0 y ω) hK0 ?_
      have hσ : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
      rw [div_le_iff₀ hσ]
      refine (H4 γ M hM hrot n m (by omega) y y.2 ξ ω).trans ?_
      calc _ ≤ Cb * (Real.exp 1 * sigmaBar M n) * (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
              chainOscillation M m ξ n y (n + 3) ω ^ 2 := by
            have := (H3 γ hγ hle.2.2 M hM hrot).2 n
            have := hE0 y ω
            gcongr
        _ = _ := by rw [hK]; ring
  have h3 := H2 M hM hrot n (n + 3) m (by omega) (4 * (q * h)) (by linarith) (by linarith) K hK0 (q * h)
  refine h2.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h1 ht0.le)
    (ENNReal.rpow_le_rpow h3 (one_div_nonneg.2 hh0.le))).trans ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (upper_constant hh0 hq1 hK1) (by positivity)).trans ?_)
  rw [← Real.exp_mul, ← Real.exp_mul]
  nth_rw 1 [← Real.exp_log hK16]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (upper_exponent d hd hh hq hq1 hH0 hC.le hlK)

end ScalarMultifractal.Typical.Height
