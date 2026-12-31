module

public import AnomalousScaling.Model.Core.Rotation
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.OneBlock
import IntermittentField.Exponents.Conventions.Moment
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# `L^p` limit of the row moments of the cell matrices

If `B^k_y → B_y` in `L^p` in operator norm for each of finitely many `y`, then the averaged row moments
`E (|S|⁻¹ ∑_y |B^k_y e|^p)` converge to those of `B`, provided the limit is finite: by Minkowski's inequality
in `ℓ^p(S)` the functions `(|S|⁻¹ ∑_y |B_y e|^p)^{1/p}` converge in `L^p`, and
`exconv_tendsto_lintegral_rpow` identifies the limits of the `p`-th moments.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Minkowski's inequality for the normalized `ℓ^p` norm on a finite index set. -/
theorem incrate_lp_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |((∑ i, a i ^ p) / Nat.card ι) ^ (1 / p) - ((∑ i, b i ^ p) / Nat.card ι) ^ (1 / p)| ≤
      ((∑ i, |a i - b i| ^ p) / Nat.card ι) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hN : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have hq : 0 ≤ 1 / p := by positivity
  have hS : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) → 0 ≤ ∑ i, f i ^ p := fun f hf ↦
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hf i) _
  have hM := fun (f g : ι → ℝ) ↦ Real.Lp_add_le Finset.univ f g hp
  have h1 : (∑ i, a i ^ p) ^ (1 / p) ≤ (∑ i, |a i - b i| ^ p) ^ (1 / p) + (∑ i, b i ^ p) ^ (1 / p) := by
    have := hM (fun i ↦ a i - b i) b
    simpa [abs_of_nonneg (ha _), abs_of_nonneg (hb _)] using this
  have h2 : (∑ i, b i ^ p) ^ (1 / p) ≤ (∑ i, |a i - b i| ^ p) ^ (1 / p) + (∑ i, a i ^ p) ^ (1 / p) := by
    have := hM (fun i ↦ b i - a i) a
    simpa [abs_of_nonneg (ha _), abs_of_nonneg (hb _), abs_sub_comm] using this
  simp only [Real.div_rpow (hS _ ha) hN.le, Real.div_rpow (hS _ hb) hN.le,
    Real.div_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (a i - b i)) _) hN.le]
  rw [← sub_div, abs_div, abs_of_pos (Real.rpow_pos_of_pos hN _)]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (Real.rpow_pos_of_pos hN _).le

/-- `| |Ae| - |Be| | ≤ ‖A - B‖` for a unit vector `e`. -/
theorem incrate_abs_row_sub_le (A B : Mat d) {e : Vec d} (he : vecNorm e = 1) :
    |vecNorm (matVecMul A e) - vecNorm (matVecMul B e)| ≤ matrixOperatorNorm (A - B) := by
  have h1 : matVecMul A e - matVecMul B e = matVecMul (A - B) e := by
    ext i
    simp [matVecMul, sub_mul, Finset.sum_sub_distrib]
  have h2 := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (A - B) e
  rw [he, mul_one] at h2
  refine le_trans ?_ h2
  rw [← h1]
  simpa [vecNorm] using abs_norm_sub_norm_le (WithLp.toLp 2 (matVecMul A e) : EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 (matVecMul B e))

theorem incrate_continuous_row (e : Vec d) : Continuous fun B : Mat d ↦ vecNorm (matVecMul B e) := by
  unfold vecNorm matVecMul
  fun_prop

/-- If `B^k_y → B_y` in `L^p` (operator norm) for each of finitely many `y`, the averaged row moments
`E (|ι|⁻¹ ∑_y |B^k_y e|^p)` converge to those of `B`, provided the latter is finite. -/
theorem incrate_tendsto_rows {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [Nonempty ι]
    {F : Filter κ} {p : ℝ} (hp : 1 ≤ p) {e : Vec d} (he : vecNorm e = 1) (Bk : κ → ι → Ω → Mat d) (B : ι → Ω → Mat d)
    (hk : ∀ k y, AEMeasurable (Bk k y) μ) (h0 : ∀ y, AEMeasurable (B y) μ)
    (hLp : ∀ y, Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (Bk k y ω - B y ω) ^ p) ∂μ)
      F (𝓝 0))
    (hfin : ∫⁻ ω, ENNReal.ofReal ((∑ y, vecNorm (matVecMul (B y ω) e) ^ p) / Nat.card ι) ∂μ < ⊤) :
    Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal ((∑ y, vecNorm (matVecMul (Bk k y ω) e) ^ p) / Nat.card ι) ∂μ)
      F (𝓝 (∫⁻ ω, ENNReal.ofReal ((∑ y, vecNorm (matVecMul (B y ω) e) ^ p) / Nat.card ι) ∂μ)) := by
  have hp0 : 0 < p := by linarith
  have hN : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have hn : ∀ x : ι → Ω → ℝ, ∀ ω, (∀ y, 0 ≤ x y ω) → 0 ≤ (∑ y, x y ω ^ p) / Nat.card ι :=
    fun x ω hx ↦ div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hx y) _) hN.le
  have hpw : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / p)) ^ p = x := fun x hx ↦ by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hrow := incrate_continuous_row e
  set a : κ → ι → Ω → ℝ := fun k y ω ↦ vecNorm (matVecMul (Bk k y ω) e) with ha
  set b : ι → Ω → ℝ := fun y ω ↦ vecNorm (matVecMul (B y ω) e) with hb
  have ha0 : ∀ k y ω, 0 ≤ a k y ω := fun _ _ _ ↦ vecNorm_nonneg _
  have hb0 : ∀ y ω, 0 ≤ b y ω := fun _ _ ↦ vecNorm_nonneg _
  have hf : ∀ k, AEMeasurable (fun ω ↦ ((∑ y, a k y ω ^ p) / Nat.card ι) ^ (1 / p)) μ := fun k ↦
    ((Finset.aemeasurable_fun_sum _ fun y _ ↦
      (hrow.measurable.comp_aemeasurable (hk k y)).pow_const p).div_const _).pow_const _
  have hg : AEMeasurable (fun ω ↦ ((∑ y, b y ω ^ p) / Nat.card ι) ^ (1 / p)) μ :=
    ((Finset.aemeasurable_fun_sum _ fun y _ ↦
      (hrow.measurable.comp_aemeasurable (h0 y)).pow_const p).div_const _).pow_const _
  set δ : κ → ι → Ω → ℝ := fun k y ω ↦ matrixOperatorNorm (Bk k y ω - B y ω) with hδ
  have hδm : ∀ k y, AEMeasurable (fun ω ↦ ENNReal.ofReal (δ k y ω ^ p)) μ := fun k y ↦
    (gndesc_measurable_matrixOperatorNorm.comp_aemeasurable (gndesc_aemeasurable_add_sub (hk k y) (h0 y)).2).pow_const p
      |>.ennreal_ofReal
  have hlim : Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (|((∑ y, a k y ω ^ p) / Nat.card ι) ^ (1 / p) -
      ((∑ y, b y ω ^ p) / Nat.card ι) ^ (1 / p)| ^ p) ∂μ) F (𝓝 0) := by
    have hbound : ∀ k ω, ENNReal.ofReal (|((∑ y, a k y ω ^ p) / Nat.card ι) ^ (1 / p) -
        ((∑ y, b y ω ^ p) / Nat.card ι) ^ (1 / p)| ^ p) ≤
        ENNReal.ofReal ((Nat.card ι : ℝ)⁻¹) * ∑ y, ENNReal.ofReal (δ k y ω ^ p) := fun k ω ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ Real.rpow_nonneg (matrixOperatorNorm_nonneg _) _,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := incrate_lp_sub_le hp (fun y ↦ a k y ω) (fun y ↦ b y ω) (ha0 k · ω) (hb0 · ω)
      have h2 : ((∑ y, |a k y ω - b y ω| ^ p) / Nat.card ι) ^ (1 / p) ≤
          ((∑ y, δ k y ω ^ p) / Nat.card ι) ^ (1 / p) := by
        refine Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hN.le) (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (abs_nonneg _)
          (incrate_abs_row_sub_le _ _ he) hp0.le) hN.le) (by positivity)
      calc _ ≤ (((∑ y, δ k y ω ^ p) / Nat.card ι) ^ (1 / p)) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) (h1.trans h2) hp0.le
        _ = _ := by
            rw [hpw _ (div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg
              (matrixOperatorNorm_nonneg _) _) hN.le), div_eq_inv_mul]
    have hup : Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal ((Nat.card ι : ℝ)⁻¹) * ∑ y, ENNReal.ofReal (δ k y ω ^ p) ∂μ)
        F (𝓝 0) := by
      have : ∀ k, ∫⁻ ω, ENNReal.ofReal ((Nat.card ι : ℝ)⁻¹) * ∑ y, ENNReal.ofReal (δ k y ω ^ p) ∂μ =
          ENNReal.ofReal ((Nat.card ι : ℝ)⁻¹) * ∑ y, ∫⁻ ω, ENNReal.ofReal (δ k y ω ^ p) ∂μ := fun k ↦ by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun y _ ↦ hδm k y]
      simp_rw [this]
      simpa using ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun y _ ↦ hLp y)
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ zero_le)
      fun k ↦ lintegral_mono (hbound k)
  have hfin' : ∫⁻ ω, ENNReal.ofReal ((((∑ y, b y ω ^ p) / Nat.card ι) ^ (1 / p)) ^ p) ∂μ < ⊤ := by
    simpa only [hpw _ (hn b _ (hb0 · _))] using hfin
  have := exconv_tendsto_lintegral_rpow hp hf hg (fun k ω ↦ Real.rpow_nonneg (hn _ ω (ha0 k · ω)) _)
    (fun ω ↦ Real.rpow_nonneg (hn _ ω (hb0 · ω)) _) hfin' hlim
  simpa only [hpw _ (hn b _ (hb0 · _)), hpw _ (hn _ _ (ha0 _ · _))] using this

end IntermittentField
