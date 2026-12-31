module

public import IntermittentField.Zero.Corollaries.Average
public import IntermittentField.Inviscid.MeasureExists.Scale
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import AnomalousScaling.Block.Block.Matrix

/-! # Transfer of the `L^p` clause for differences of cell matrices (09:6)

For the clause `∫⁻ ofReal (cellAvg ‖B_i − B_j‖^p) → 0` of Corollary 3.7(b): if the arrays `U₀` and `U`
satisfy `U₀ ≤ U + 2 δ` and `‖δ_N‖_{L^q} ≤ 1/N`, the clause passes from `U` to `U₀`
(`zcor_tendsto_cellAvg_pow`).
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The cell average is monotone and affine in the data. -/
theorem zcor_cellAvg_le {I : Set (Fin d → ℤ)} (hI : I.Finite) (hne : I.Nonempty)
    (f g : (Fin d → ℤ) → ℝ) (a c : ℝ) (h : ∀ y ∈ I, f y ≤ a * g y + c) :
    cellAvg I (fun y ↦ f y) ≤ a * cellAvg I (fun y ↦ g y) + c := by
  classical
  have hcard : (Nat.card I : ℝ) = hI.toFinset.card := by rw [Nat.card_eq_card_finite_toFinset hI]
  have hpos : (0 : ℝ) < hI.toFinset.card := by
    obtain ⟨y, hy⟩ := hne
    exact_mod_cast Finset.card_pos.2 ⟨y, hI.mem_toFinset.2 hy⟩
  have hav : ∀ F : (Fin d → ℤ) → ℝ, cellAvg I (fun y ↦ F y) =
      (∑ y ∈ hI.toFinset, F y) / hI.toFinset.card := fun F ↦ by
    have := hI.fintype
    rw [cellAvg, hcard, finsum_eq_sum_of_fintype]
    congr 1
    exact (Finset.sum_subtype hI.toFinset (fun x ↦ by simp) fun y ↦ F y).symm
  rw [hav, hav, mul_div_assoc', div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
  calc ∑ y ∈ hI.toFinset, f y ≤ ∑ y ∈ hI.toFinset, (a * g y + c) :=
        Finset.sum_le_sum fun y hy ↦ h y (hI.mem_toFinset.1 hy)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring

/-- `(u + v)^p ≤ 2^p (u^p + v^p)` for `u, v ≥ 0`, `p > 0`. -/
theorem zcor_rpow_add_le {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < p) :
    (u + v) ^ p ≤ 2 ^ p * (u ^ p + v ^ p) := by
  have hup := Real.rpow_nonneg hu p
  have hvp := Real.rpow_nonneg hv p
  rcases le_total u v with h | h
  · calc (u + v) ^ p ≤ (2 * v) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp.le
      _ = 2 ^ p * v ^ p := Real.mul_rpow (by norm_num) hv
      _ ≤ _ := by gcongr; linarith
  · calc (u + v) ^ p ≤ (2 * u) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp.le
      _ = 2 ^ p * u ^ p := Real.mul_rpow (by norm_num) hu
      _ ≤ _ := by gcongr; linarith

/-- The operator norm of a difference of differences. -/
theorem zcor_opnorm_diff_le [NeZero d] (a b a' b' : Mat d) :
    matrixOperatorNorm (a' - b') ≤
      matrixOperatorNorm (a - b) + matrixOperatorNorm (a - a') + matrixOperatorNorm (b - b') := by
  have hadd : ∀ A B : Mat d, matrixOperatorNorm (A + B) ≤ matrixOperatorNorm A + matrixOperatorNorm B :=
    fun A B ↦ by simpa using matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (A + B) A
  have hneg : ∀ A : Mat d, matrixOperatorNorm (-A) = matrixOperatorNorm A := fun A ↦ by
    rw [← neg_one_smul ℝ A, AnomalousScaling.Block.blk_matrixOperatorNorm_smul]; simp
  have : a' - b' = (a - b) + (b - b') + -(a - a') := by abel
  rw [this]
  refine (hadd _ _).trans ?_
  rw [hneg]
  linarith [hadd (a - b) (b - b'), show (a - b) + (b - b') = a - b' by abel]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `‖δ_N‖_{L^q} ≤ 1/N` for `q ≥ 1` and `N ≥ q`, then `∫⁻ δ_N^p → 0` for every `p > 0`. -/
theorem zcor_tendsto_lintegral_pow (P : ℕ → Measure Ω) [∀ N, IsProbabilityMeasure (P N)]
    (δ : ℕ → Ω → ℝ) (hδ0 : ∀ N ω, 0 ≤ δ N ω) (hδm : ∀ᶠ N in atTop, AEMeasurable (δ N) (P N))
    (hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (δ N) (ENNReal.ofReal q) (P N) ≤ ENNReal.ofReal (1 / N)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (δ N ω ^ p) ∂P N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 / (N : ℝ)) ^ p) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := p)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hp] at this
    exact this.comp (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hδm, hnorm (max p 1) (le_max_right _ _)] with N h hN
  have hq : eLpNorm (δ N) (ENNReal.ofReal p) (P N) ≤ ENNReal.ofReal (1 / N) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left p 1))).trans hN
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top h.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at hq
  have : ∫⁻ ω, ENNReal.ofReal (δ N ω ^ p) ∂P N = eLpNorm' (δ N) p (P N) ^ p := by
    rw [← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.enorm_eq_ofReal (hδ0 N ω), ENNReal.ofReal_rpow_of_nonneg (hδ0 N ω) hp.le]
  rw [this]
  exact ENNReal.rpow_le_rpow hq hp.le

/-- **The `L^p` clause for the difference of two cell matrices** (09:6): if `U₀ ≤ U + 2 δ` on the cells
of `I N` and `δ_N → 0` in every `L^q`, then `∫⁻ cellAvg U^p → 0` implies `∫⁻ cellAvg U₀^p → 0`. -/
theorem zcor_tendsto_cellAvg_pow (I : ℕ → Set (Fin d → ℤ)) (hI : ∀ N, (I N).Finite)
    (hne : ∀ N, (I N).Nonempty) (P : ℕ → Measure Ω) [∀ N, IsProbabilityMeasure (P N)]
    (U U₀ : ℕ → (Fin d → ℤ) → Ω → ℝ) (hU : ∀ N y ω, 0 ≤ U N y ω) (δ : ℕ → Ω → ℝ)
    (hδ0 : ∀ N ω, 0 ≤ δ N ω) (hδm : ∀ᶠ N in atTop, AEMeasurable (δ N) (P N))
    (hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (δ N) (ENNReal.ofReal q) (P N) ≤ ENNReal.ofReal (1 / N))
    (hle : ∀ᶠ N in atTop, ∀ y ∈ I N, ∀ᵐ ω ∂P N, U₀ N y ω ≤ U N y ω + 2 * δ N ω)
    (hU₀ : ∀ N y ω, 0 ≤ U₀ N y ω) {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦ U N y ω ^ p) ∂P N) atTop
      (𝓝 0)) :
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦ U₀ N y ω ^ p) ∂P N) atTop
      (𝓝 0) := by
  have hb := zcor_tendsto_lintegral_pow P δ hδ0 hδm hnorm hp
  have hlim : Tendsto (fun N ↦ ENNReal.ofReal (2 ^ p) *
      ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦ U N y ω ^ p) ∂P N +
      ENNReal.ofReal (4 ^ p) * ∫⁻ ω, ENNReal.ofReal (δ N ω ^ p) ∂P N) atTop (𝓝 0) := by
    simpa using ((ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul hb (Or.inr ENNReal.ofReal_ne_top)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hle, hδm] with N hN hm
  have hae : ∀ᵐ ω ∂P N, ∀ y ∈ I N, U₀ N y ω ≤ U N y ω + 2 * δ N ω :=
    (ae_ball_iff (hI N).countable).2 hN
  have hmeas : AEMeasurable (fun ω ↦ ENNReal.ofReal (4 ^ p) * ENNReal.ofReal (δ N ω ^ p)) (P N) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable (hm.pow_const p)).const_mul _
  calc ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦ U₀ N y ω ^ p) ∂P N
      ≤ ∫⁻ ω, (ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (cellAvg (I N) fun y ↦ U N y ω ^ p) +
        ENNReal.ofReal (4 ^ p) * ENNReal.ofReal (δ N ω ^ p)) ∂P N := by
        refine lintegral_mono_ae (hae.mono fun ω hω ↦ ?_)
        have hr : cellAvg (I N) (fun y ↦ U₀ N y ω ^ p) ≤ 2 ^ p * cellAvg (I N) (fun y ↦ U N y ω ^ p) +
            4 ^ p * δ N ω ^ p := by
          refine zcor_cellAvg_le (hI N) (hne N) (fun y ↦ U₀ N y ω ^ p) (fun y ↦ U N y ω ^ p) (2 ^ p)
            (4 ^ p * δ N ω ^ p) fun y hy ↦ ?_
          calc U₀ N y ω ^ p ≤ (U N y ω + 2 * δ N ω) ^ p :=
                Real.rpow_le_rpow (hU₀ N y ω) (hω y hy) hp.le
            _ ≤ 2 ^ p * (U N y ω ^ p + (2 * δ N ω) ^ p) :=
                zcor_rpow_add_le (hU N y ω) (by linarith [hδ0 N ω]) hp
            _ = _ := by
                have h4 : (2 : ℝ) ^ p * 2 ^ p = 4 ^ p := by
                  rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
                rw [Real.mul_rpow (by norm_num) (hδ0 N ω), mul_add, ← mul_assoc, h4]
        refine (ENNReal.ofReal_le_ofReal hr).trans ((ENNReal.ofReal_add_le).trans ?_)
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ p),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 ^ p)]
    _ = ENNReal.ofReal (2 ^ p) * ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦ U N y ω ^ p) ∂P N +
        ENNReal.ofReal (4 ^ p) * ∫⁻ ω, ENNReal.ofReal (δ N ω ^ p) ∂P N := by
        rw [lintegral_add_right' _ hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end IntermittentField
