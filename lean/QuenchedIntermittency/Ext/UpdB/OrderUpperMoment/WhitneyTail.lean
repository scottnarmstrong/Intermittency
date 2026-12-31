module

public import QuenchedIntermittency.Ext.UpdB.OrderWhitney.Columns
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Prelim.Count.AnnularColumns
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockMeasurable
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.ColumnTail
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.CubeTail

/-! # The tails of the columns of the block Whitney estimate

Step 5f(e) of Section 11 (`sections/12-order.tex:250–258`). The column `Z_ι + Z^m_ι` is at most
`U + V` with an exponential moment of `U` at the scale `C γ` and with a stretched exponential tail
of `V` at an exponentially small scale. The constants do not depend on `L_h`. The column
`ε_h Z^h_ι` has the same property, with `C ε_h γ` in place of `C γ`.
-/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.OrderTiltEvent
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

/-- The column `Z_ι + Z^m_ι` of Step 5c about `x`. -/
@[expose] noncomputable def mainColumn {d : ℕ} [NeZero d] (M : ABKModel d) (Cd : ℝ) (Lh : ℤ)
    (x : Vec d) (ι : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  countZS (1 / 1024) Cd M.nu (sigmaBar M) ∅ ω x ι +
    whitneyResponseColumn (1 / 1024) Cd M.nu (sigmaBar M) (fun a ↦ Set.Ioc (a - Lh) (a - 2)) ω x ι

/-- The column `ε_h Z^h_ι` of Step 5c about `x`. -/
@[expose] noncomputable def homColumn {d : ℕ} [NeZero d] (M : ABKModel d) (Cd : ℝ) (Lh : ℤ)
    (x : Vec d) (ι : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  whitneyResponseColumn (1 / 1024) Cd M.nu (sigmaBar M) (fun a ↦ Set.Iic (a - Lh)) ω x ι

theorem measurable_mainColumn {d : ℕ} [NeZero d] (M : ABKModel d) {Cd : ℝ} (hCd : 100 ≤ Cd)
    (Lh : ℤ) (x : Vec d) (ι : ℤ) : Measurable (mainColumn M Cd Lh x ι) :=
  (measurable_countZ_s M (by norm_num) hCd ∅ x ι).add
    (OrderBlock.measurable_whitneyResponseColumn M _ hCd _ x ι)

theorem measurable_homColumn {d : ℕ} [NeZero d] (M : ABKModel d) {Cd : ℝ} (hCd : 100 ≤ Cd)
    (Lh : ℤ) (x : Vec d) (ι : ℤ) : Measurable (homColumn M Cd Lh x ι) :=
  OrderBlock.measurable_whitneyResponseColumn M _ hCd _ x ι

/-- The decomposition of a column from the decompositions of its variables. -/
private theorem exists_column_witness (s D θ : ℝ) (hs : 0 < s) (hD : 0 ≤ D) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (S : ℕ → Set κ) (X : ℕ → κ → Ω → ℝ≥0∞) (Y : Ω → ℝ≥0∞) (σ τ : ℝ), 0 < σ → 0 < τ →
      (∀ n, (S n).Finite ∧ ((S n).ncard : ℝ) ≤ D * (3 : ℝ) ^ (θ * ((n : ℝ) + 1))) →
      (∀ n, ∀ y ∈ S n, ∃ U V : Ω → ℝ, Measurable U ∧ Measurable V ∧
        (∀ᵐ ω ∂μ, X n y ω ≤ ENNReal.ofReal (U ω) + ENNReal.ofReal (V ω)) ∧
        IsBigOWith μ (gammaSigma 1) U σ ∧ IsBigOWith μ (gammaSigma (1 / 4)) V τ) →
      Measurable Y →
      (∀ ω, Y ω ≤ ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) *
        ⨆ y ∈ S n, X n y ω) →
      ∃ U V : Ω → ℝ, Measurable U ∧ Measurable V ∧ (∀ ω, 0 ≤ U ω) ∧ (∀ ω, 0 ≤ V ω) ∧
        (∀ ω, (Y ω).toReal ≤ U ω + V ω) ∧ (∀ᵐ ω ∂μ, Y ω ≠ ∞) ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (U ω / (C * σ))) ∂μ ≤ 2 ∧
        ∀ z : ℝ, 0 ≤ z → μ {ω | z < V ω} ≤
          ENNReal.ofReal (C * Real.exp (-((z / (C * τ)) ^ (1 / 4 : ℝ)))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_column_tail 1 s D θ one_pos hs hD hθ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_column_tail (1 / 4) s D θ (by norm_num) hs hD hθ
  have hC₁0 := zero_lt_one.trans_le hC₁
  have hC₂0 := zero_lt_one.trans_le hC₂
  let C := max (6 * C₁ ^ 2) C₂
  refine ⟨C, hC₂.trans (le_max_right _ _), ?_⟩
  intro Ω κ _ μ _ S X Y σ τ hσ hτ hS hX hY hYX
  choose! U V hU hV hle hUt hVt using hX
  let col (U : ℕ → κ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
    ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) *
      ⨆ y ∈ S n, ENNReal.ofReal (U n y ω)
  have hcol {U : ℕ → κ → Ω → ℝ} (hU : ∀ n, ∀ y ∈ S n, Measurable (U n y)) : Measurable (col U) :=
    Measurable.tsum fun n ↦ Measurable.const_mul (Measurable.biSup _ (hS n).1.countable
      fun y hy ↦ (hU n y hy).ennreal_ofReal) _
  have ht₁ := h₁ μ S U σ hσ hS hUt
  have ht₂ := h₂ μ S V τ hτ hS hVt
  have hf₁ : ∀ᵐ ω ∂μ, col U ω ≠ ∞ := ae_ne_top_of_tail one_pos hσ hC₁0 ht₁
  have hf₂ : ∀ᵐ ω ∂μ, col V ω ≠ ∞ := ae_ne_top_of_tail (by norm_num) hτ hC₂0 ht₂
  have hsum : ∀ᵐ ω ∂μ, Y ω ≤ col U ω + col V ω := by
    have hall : ∀ᵐ ω ∂μ, ∀ n, ∀ y ∈ S n,
        X n y ω ≤ ENNReal.ofReal (U n y ω) + ENNReal.ofReal (V n y ω) :=
      ae_all_iff.2 fun n ↦ (ae_ball_iff (hS n).1.countable).2 (hle n)
    filter_upwards [hall] with ω hω
    refine (hYX ω).trans ?_
    dsimp only [col]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_right (iSup₂_le fun y hy ↦ (hω n y hy).trans (add_le_add ?_ ?_)) _
    · exact le_iSup₂ (f := fun y (_ : y ∈ S n) ↦ ENNReal.ofReal (U n y ω)) y hy
    · exact le_iSup₂ (f := fun y (_ : y ∈ S n) ↦ ENNReal.ofReal (V n y ω)) y hy
  have hlt {W : ℝ≥0∞} {z : ℝ} (hz : 0 ≤ z) (h : z < W.toReal) : ENNReal.ofReal z < W := by
    by_contra hcon
    exact absurd (ENNReal.toReal_le_of_le_ofReal hz (not_lt.1 hcon)) (not_le.2 h)
  refine ⟨fun ω ↦ (col U ω).toReal, fun ω ↦ max 0 ((Y ω).toReal - (col U ω).toReal),
    (hcol hU).ennreal_toReal, measurable_const.max (hY.ennreal_toReal.sub
      (hcol hU).ennreal_toReal), fun _ ↦ ENNReal.toReal_nonneg, fun _ ↦ le_max_left _ _,
    fun ω ↦ sub_le_iff_le_add'.1 (le_max_right _ _), ?_, ?_, fun z hz ↦ ?_⟩
  · filter_upwards [hf₁, hf₂, hsum] with ω h3 h4 h5
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h3, h4⟩) h5
  · refine le_trans (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      (lintegral_exp_div_le_two hC₁ hσ (hcol hU).ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg)
        fun z hz ↦ (measure_mono fun ω hω ↦ hlt hz hω).trans ((ht₁ z hz).trans_eq ?_))
    · exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.le)
    · rw [Real.rpow_one]
  · have h3 : μ {ω | z < max 0 ((Y ω).toReal - (col U ω).toReal)} ≤
        μ {ω | ENNReal.ofReal z < col V ω} := by
      refine measure_mono_ae ?_
      filter_upwards [hf₁, hf₂, hsum] with ω h3 h4 h5 h6
      have h7 := (lt_max_iff.1 h6).resolve_left (not_lt.2 hz)
      have h8 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3, h4⟩) h5
      rw [ENNReal.toReal_add h3 h4] at h8
      exact hlt hz (by linarith only [h7, h8])
    refine h3.trans ((ht₂ z hz).trans (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
      (zero_le_one.trans (hC₂.trans (le_max_right _ _)))
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hz (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ.le)) (by norm_num)

/-- A stretched exponential tail at the scale `K e^{-1/(Kγ)}`, for small `γ`. -/
private theorem tail_at_small_scale {C K γ z : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (hγ : 0 < γ)
    (hγ₁ : γ ≤ (2 * K ^ 2 * C)⁻¹) (hz : 0 ≤ z) :
    C * Real.exp (-((z / (C * (K * Real.exp (-1 / (K * γ))))) ^ (1 / 4 : ℝ))) ≤
      C * Real.exp (-((z * Real.exp ((2 * K)⁻¹ / γ)) ^ (1 / 4 : ℝ))) := by
  have hC0 := zero_lt_one.trans_le hC
  have hK0 := zero_lt_one.trans_le hK
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC0.le
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hz
  have h1 : C * K ≤ Real.exp ((2 * K)⁻¹ / γ) := by
    refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [le_div_iff₀ hγ]
    calc C * K * γ ≤ C * K * (2 * K ^ 2 * C)⁻¹ := by gcongr
      _ = _ := by field_simp
  have h2 : Real.exp (-1 / (K * γ)) =
      (Real.exp ((2 * K)⁻¹ / γ) * Real.exp ((2 * K)⁻¹ / γ))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1
    field_simp
    ring
  have h3 : (C * (K * Real.exp (-1 / (K * γ))))⁻¹ =
      Real.exp ((2 * K)⁻¹ / γ) * Real.exp ((2 * K)⁻¹ / γ) / (C * K) := by
    rw [h2]
    have := Real.exp_ne_zero ((2 * K)⁻¹ / γ)
    generalize Real.exp ((2 * K)⁻¹ / γ) = e at this
    field_simp
  rw [h3, le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

private theorem whitney_card {d : ℕ} {Cd : ℝ} (hCd : 100 ≤ Cd) (x : Vec d) (ι : ℤ) (n : ℕ) :
    (whitneyCentres Cd ∅ x ι (ι - 1 - n)).Finite ∧
      ((whitneyCentres Cd ∅ x ι (ι - 1 - n)).ncard : ℝ) ≤
        2 * 3 ^ d * (3 : ℝ) ^ ((d : ℝ) * ((n : ℝ) + 1)) := by
  have h := ncard_whitneyCentres_le hCd ∅ x ι (ι - 1 - n)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [← Real.rpow_intCast]
  congr 2
  push_cast
  ring

/-- The columns `Z_ι + Z^m_ι`, with constants independent of `L_h`. -/
theorem exists_mainColumn_tail (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (Cd : ℝ) (hCd : 100 ≤ Cd) :
    ∃ C c₁ γ₀ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (Lh : ℤ) (x : Vec d) (ι : ℤ), ∃ U V : (ℤ → ShellField d) → ℝ,
          Measurable U ∧ Measurable V ∧ (∀ ω, 0 ≤ U ω) ∧ (∀ ω, 0 ≤ V ω) ∧
          (∀ ω, (mainColumn M Cd Lh x ι ω).toReal ≤ U ω + V ω) ∧
          (∀ᵐ ω ∂M.P.toMeasure, mainColumn M Cd Lh x ι ω ≠ ∞) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (U ω / (C * γ))) ∂M.P.toMeasure ≤ 2 ∧
          ∀ z : ℝ, 0 ≤ z → M.P.toMeasure {ω | z < V ω} ≤
            ENNReal.ofReal (C * Real.exp (-((z * Real.exp (c₁ / γ)) ^ (1 / 4 : ℝ)))) := by
  obtain ⟨K, γ₁, hK, hγ₁, h⟩ := exists_cubeVariable_tail d cstar hcstar
  obtain ⟨B, hB, hw⟩ := exists_column_witness (1 / 1024) (2 * 3 ^ d) d (by norm_num)
    (by positivity) (by positivity)
  have hK0 := zero_lt_one.trans_le hK
  have hB0 := zero_lt_one.trans_le hB
  have hK2 : 1 ≤ 2 * K := by linarith only [hK]
  refine ⟨B * (2 * K), (2 * (2 * K))⁻¹, min γ₁ (2 * (2 * K) ^ 2 * B)⁻¹,
    one_le_mul_of_one_le_of_one_le hB hK2, by positivity, lt_min hγ₁ (by positivity), ?_⟩
  intro γ M hM hR hγ Lh x ι
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let X (n : ℕ) (y : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    2 * (ENNReal.ofReal (homogErrorS (1 / 1024) 1 y (ι - 1 - n) (coeffField M.nu (ι - 1 - n - 2) ω)
      (sigmaBar M (ι - 1 - n - 2)) ^ 2) + cutoffResponse M 2 (ι - 1 - n) y ω)
  obtain ⟨U, V, hU, hV, hU0, hV0, hle, hf, hUm, hVt⟩ := hw M.P.toMeasure
    (fun n ↦ whitneyCentres Cd ∅ x ι (ι - 1 - n)) X (mainColumn M Cd Lh x ι) (2 * K * γ)
    (2 * K * Real.exp (-1 / (2 * K * γ))) (by positivity) (by positivity)
    (whitney_card hCd x ι) (fun n y _ ↦ by
      obtain ⟨U, V, hU, hV, hle, hUt, hVt⟩ := h γ M hM hR (hγ.trans (min_le_left _ _))
        (ι - 1 - n) y
      refine ⟨fun ω ↦ 2 * U ω, fun ω ↦ 2 * V ω, hU.const_mul 2, hV.const_mul 2, ?_,
        mul_assoc 2 K γ ▸ hUt.const_mul zero_le_two,
        (hVt.const_mul zero_le_two).mono_scale ?_⟩
      · filter_upwards [hle] with ω hω
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ← mul_add,
          ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hω 2
      · rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [hK0]) hγ0.le))
    (measurable_mainColumn M hCd Lh x ι) fun ω ↦ by
      dsimp only [mainColumn, countZS, whitneyResponseColumn, whitneyColumn]
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun n ↦ ?_
      rw [← mul_add]
      refine mul_le_mul_right ?_ _
      have hX {W : ℝ≥0∞} {y : Vec d} (hy : y ∈ whitneyCentres Cd ∅ x ι (ι - 1 - n))
          (hW : 2 * W ≤ X n y ω) :
          2 * W ≤ ⨆ y ∈ whitneyCentres Cd ∅ x ι (ι - 1 - n), X n y ω :=
        hW.trans (le_iSup₂ (f := fun y (_ : y ∈ whitneyCentres Cd ∅ x ι (ι - 1 - n)) ↦ X n y ω)
          y hy)
      have hhalf {A B T : ℝ≥0∞} (hA : 2 * A ≤ T) (hB : 2 * B ≤ T) : A + B ≤ T := by
        rcases le_total A B with hAB | hAB
        · exact (add_le_add_left hAB B).trans ((two_mul B).symm.trans_le hB)
        · exact (add_le_add_right hAB A).trans ((two_mul A).symm.trans_le hA)
      refine hhalf ?_ ?_
      · rw [ENNReal.mul_iSup]
        refine iSup_le fun y ↦ ?_
        rw [ENNReal.mul_iSup]
        exact iSup_le fun hy ↦ hX hy (mul_le_mul_right le_self_add 2)
      · rw [ENNReal.mul_iSup]
        refine iSup_le fun y ↦ ?_
        rw [ENNReal.mul_iSup]
        refine iSup_le fun hy ↦ hX hy (mul_le_mul_right (le_trans ?_ le_add_self) 2)
        exact iSup₂_le fun b hb ↦ le_iSup₂ (f := fun (b : ℤ) (_ : b ≤ ι - 1 - n - 2) ↦
          ENNReal.ofReal (coarseJ (cube y (ι - 1 - n)) (coeffField M.nu b ω) (sigmaBar M b))) b hb.2
  refine ⟨U, V, hU, hV, hU0, hV0, hle, hf, ?_, fun z hz ↦ (hVt z hz).trans
    (ENNReal.ofReal_le_ofReal ((tail_at_small_scale hB hK2 hγ0 (hγ.trans (min_le_right _ _))
      hz).trans ?_))⟩
  · rwa [mul_assoc]
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB0.le hK2) (Real.exp_pos _).le

/-- The columns `ε_h Z^h_ι`, for `L_h ≥ C_hom |log ε_h|`. -/
theorem exists_homColumn_tail (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (Cd : ℝ) (hCd : 100 ≤ Cd) :
    ∃ C Chom c₁ γ₀ : ℝ, 1 ≤ C ∧ 8 ≤ Chom ∧ 0 < c₁ ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), γ ≤ ε / C → ∀ Lh : ℤ, Chom * |Real.log ε| ≤ Lh →
        ∀ (x : Vec d) (ι : ℤ), ∃ U V : (ℤ → ShellField d) → ℝ,
          Measurable U ∧ Measurable V ∧ (∀ ω, 0 ≤ U ω) ∧ (∀ ω, 0 ≤ V ω) ∧
          (∀ ω, (homColumn M Cd Lh x ι ω).toReal ≤ U ω + V ω) ∧
          (∀ᵐ ω ∂M.P.toMeasure, homColumn M Cd Lh x ι ω ≠ ∞) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (U ω / (C * ε * γ))) ∂M.P.toMeasure ≤ 2 ∧
          ∀ z : ℝ, 0 ≤ z → M.P.toMeasure {ω | z < V ω} ≤
            ENNReal.ofReal (C * Real.exp (-((z * Real.exp (c₁ / γ)) ^ (1 / 4 : ℝ)))) := by
  obtain ⟨K, Chom, γ₁, hK, hChom, hγ₁, h⟩ := exists_cutoffResponse_tail d cstar hcstar
  obtain ⟨B, hB, hw⟩ := exists_column_witness (1 / 1024) (2 * 3 ^ d) d (by norm_num)
    (by positivity) (by positivity)
  have hK0 := zero_lt_one.trans_le hK
  have hB0 := zero_lt_one.trans_le hB
  refine ⟨B * K, Chom, (2 * K)⁻¹, min γ₁ (2 * K ^ 2 * B)⁻¹,
    one_le_mul_of_one_le_of_one_le hB hK, hChom, by positivity, lt_min hγ₁ (by positivity), ?_⟩
  intro γ M hM hR hγ ε hε hγε Lh hLh x ι
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hε0 : 0 < ε := hε.1
  obtain ⟨U, V, hU, hV, hU0, hV0, hle, hf, hUm, hVt⟩ := hw M.P.toMeasure
    (fun n ↦ whitneyCentres Cd ∅ x ι (ι - 1 - n)) (fun n y ↦ cutoffResponse M Lh (ι - 1 - n) y)
    (homColumn M Cd Lh x ι) (K * ε * γ) (K * Real.exp (-1 / (K * γ))) (by positivity)
    (by positivity) (whitney_card hCd x ι) (fun n y _ ↦ h γ M hM hR (hγ.trans (min_le_left _ _)) ε
      hε (hγε.trans (div_le_div_of_nonneg_left hε0.le hK0 (le_mul_of_one_le_left hK0.le hB)))
      Lh hLh (ι - 1 - n) y)
    (measurable_homColumn M hCd Lh x ι) fun ω ↦ le_rfl
  refine ⟨U, V, hU, hV, hU0, hV0, hle, hf, ?_, fun z hz ↦ (hVt z hz).trans
    (ENNReal.ofReal_le_ofReal ((tail_at_small_scale hB hK hγ0 (hγ.trans (min_le_right _ _))
      hz).trans ?_))⟩
  · rwa [mul_assoc B, mul_assoc B]
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB0.le hK) (Real.exp_pos _).le

end QuenchedIntermittency.OrderMoment
