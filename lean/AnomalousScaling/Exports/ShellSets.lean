module

public import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Weighted.Shells.Tails
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shell sums over a set of bounded diameter

The proof of Lemma 8.6(c) (`sections/08-weighted.tex:171-175`) uses of the window only the
diameter of the set on which the shells are measured. Here the set is any `U` of diameter at most
`C₀ 3^l`; it is covered by finitely many window neighbourhoods of scale `l`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Exports

open AnomalousScaling.Root AnomalousScaling.Weighted

/-- Finitely many windows of scale `l`, their number depending only on `d` and `C₀`, whose
neighbourhoods cover any set of diameter at most `C₀ 3^l`. -/
private theorem shellSet_cover (d : ℕ) [NeZero d] {C₀ : ℝ} (l : ℤ) {U : Set (Vec d)}
    (hU : ∀ x ∈ U, ∀ y ∈ U, vecNorm (x - y) ≤ C₀ * (3 : ℝ) ^ l) :
    ∃ w : (Fin d → Finset.Icc (-(⌈C₀⌉ + 1)) (⌈C₀⌉ + 1)) → Window d,
      (∀ v, (w v).scale = l) ∧ U ⊆ ⋃ v, (w v).nbhd (rhoC d + 3) := by
  have hq : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Vec d, ∀ x ∈ U, vecNorm (x - x₀) ≤ C₀ * (3 : ℝ) ^ l := by
    rcases U.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨0, fun x hx ↦ hx.elim⟩
    · exact ⟨y, fun x hx ↦ hU x hx y hy⟩
  let z₀ : Fin d → ℤ := fun i ↦ round (x₀ i / (3 : ℝ) ^ l)
  let w : (Fin d → Finset.Icc (-(⌈C₀⌉ + 1)) (⌈C₀⌉ + 1)) → Window d := fun v ↦
    { rot := 1
      centre := (3 : ℝ) ^ l • fun i ↦ ((z₀ i + (v i : ℤ) : ℤ) : ℝ)
      scale := l
      centre_mem := ⟨fun i ↦ 9 * (z₀ i + (v i : ℤ)), by
        funext i
        have h9 : (3 : ℝ) ^ l = 3 ^ (l - 2) * 9 := by
          rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ three_ne_zero, sub_add_cancel]
        simp only [Pi.smul_apply, smul_eq_mul, h9, Int.cast_mul, Int.cast_ofNat, mul_assoc]⟩ }
  refine ⟨w, fun _ ↦ rfl, fun x hx ↦ ?_⟩
  let z : Fin d → ℤ := fun i ↦ round (x i / (3 : ℝ) ^ l)
  have hz (i : Fin d) : z i - z₀ i ∈ Finset.Icc (-(⌈C₀⌉ + 1)) (⌈C₀⌉ + 1) := by
    have hi : |x i / (3 : ℝ) ^ l - x₀ i / (3 : ℝ) ^ l| ≤ C₀ := by
      rw [← sub_div, abs_div, abs_of_pos hq, div_le_iff₀ hq]
      exact le_trans (PiLp.norm_apply_le (WithLp.toLp 2 (x - x₀)) i) (hx₀ x hx)
    have h₁ := abs_le.mp (abs_sub_round (x i / (3 : ℝ) ^ l))
    have h₂ := abs_le.mp (abs_sub_round (x₀ i / (3 : ℝ) ^ l))
    have h₃ := abs_le.mp hi
    have hc := Int.le_ceil C₀
    have hlo : ((-(⌈C₀⌉ + 1) : ℤ) : ℝ) ≤ ((z i - z₀ i : ℤ) : ℝ) := by
      push_cast
      dsimp only [z, z₀]
      linarith only [h₁.2, h₂.1, h₃.1, hc]
    have hhi : ((z i - z₀ i : ℤ) : ℝ) ≤ ((⌈C₀⌉ + 1 : ℤ) : ℝ) := by
      push_cast
      dsimp only [z, z₀]
      linarith only [h₁.1, h₂.2, h₃.2, hc]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let v : Fin d → Finset.Icc (-(⌈C₀⌉ + 1)) (⌈C₀⌉ + 1) := fun i ↦ ⟨z i - z₀ i, hz i⟩
  let y : Vec d := (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)
  have hy : (w v).centre = y := by
    funext i
    simp only [w, v, y, add_sub_cancel]
  have hmem : y ∈ (w v).carrier := by
    refine ⟨y, ?_, Matrix.one_mulVec y⟩
    change y ∈ cube (w v).centre l
    rw [hy, mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    positivity
  have hcoord (i : Fin d) : |(x - y) i| ≤ (3 : ℝ) ^ l / 2 := by
    have he : (x - y) i = (3 : ℝ) ^ l * (x i / (3 : ℝ) ^ l - z i) := by
      rw [mul_sub, mul_div_cancel₀ _ hq.ne']
      rfl
    rw [he, abs_mul, abs_of_pos hq, div_eq_mul_one_div ((3 : ℝ) ^ l)]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) hq.le
  have hnorm : vecNorm (x - y) ≤ Real.sqrt d * ((3 : ℝ) ^ l / 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [vecNorm, EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    refine (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Set.mem_iUnion.2 ⟨v, y, hmem, hnorm.trans_lt ?_⟩
  have hd : (0 : ℝ) < Real.sqrt d :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  have hρ : 0 ≤ rhoC d := by unfold rhoC rho2; positivity
  change Real.sqrt d * ((3 : ℝ) ^ l / 2) < (rhoC d + 3) * Real.sqrt d * (3 : ℝ) ^ l
  have hprod := mul_pos hd hq
  nlinarith only [hprod, mul_nonneg hρ hprod.le]

/-- **AZ Lemma 8.6(c)**, as its proof gives it on a set `U` of diameter at most `C₀ 3^l`: with
`ζ_k = 3^{-γk} (3^k ‖∇j_k‖_{L^∞(U)} + 3^{2k} ‖∇²j_k‖_{L^∞(U)})`, every series
`X = ∑_{k>l} α_k ζ_k` with `α_k ≥ 0`, `∑ α_k ≤ 1`, has `E exp(c X²) ≤ 2` and a Gaussian tail,
with `c` depending only on `d` and `C₀`. -/
theorem shellSeries_gaussian_of_diam_le (d : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (M : ABKModel d) (l : ℤ) (U : Set (Vec d)),
      (∀ x ∈ U, ∀ y ∈ U, vecNorm (x - y) ≤ C₀ * (3 : ℝ) ^ l) →
      let ζ : ℤ → (ℤ → ShellField d) → ℝ := fun k ω ↦
        (3 : ℝ) ^ (-(M.gamma * k)) *
          ((3 : ℝ) ^ k * sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv (ω k) x)) '' U) +
            (3 : ℝ) ^ (2 * k) *
              sSup ((fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x)) '' U))
      ∀ α : {k : ℤ // l < k} → ℝ, (∀ k, 0 ≤ α k) → Summable α → (∑' k, α k) ≤ 1 →
        (∀ᵐ ω ∂M.P.toMeasure, Summable fun k ↦ α k * ζ k ω) ∧
        (∫⁻ ω, ENNReal.ofReal (Real.exp (c * (∑' k, α k * ζ k ω) ^ 2)) ∂M.P.toMeasure) ≤ 2 ∧
        ∀ t : ℝ, 0 ≤ t →
          M.P.toMeasure {ω | t < ∑' k, α k * ζ k ω} ≤
            ENNReal.ofReal (2 * Real.exp (-(c * t ^ 2))) := by
  obtain ⟨c, hc, hc₁, hwin⟩ := windowShellSum_gaussian d
  let ι := Fin d → Finset.Icc (-(⌈C₀⌉ + 1)) (⌈C₀⌉ + 1)
  have : Nonempty ι := by
    have h0 : (0 : ℤ) ≤ ⌈C₀⌉ := Int.ceil_nonneg hC₀
    exact ⟨fun _ ↦ ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  let N : ℝ := Fintype.card ι
  have hN : 1 ≤ N := Nat.one_le_cast.2 Fintype.card_pos
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  refine ⟨c / N ^ 2, by positivity,
    (div_le_self hc.le (one_le_pow₀ hN)).trans hc₁, fun M l U hU ↦ ?_⟩
  intro ζ α hα hs hA
  have := neZero_of_model M
  obtain ⟨w, hwl, hcov⟩ := shellSet_cover d l hU
  let σ : ι → ℤ → (ℤ → ShellField d) → ℝ := fun v k ω ↦ windowShellSize M.gamma k (w v) (ω k)
  have hσ₀ (v k ω) : 0 ≤ σ v k ω := windowShellSize_nonneg _ _ _ _
  have hσm (v : ι) (k : ℤ) : Measurable (σ v k) :=
    (measurable_windowShellSize M.gamma k (w v)).comp (measurable_pi_apply k)
  have hζ₀ (k : ℤ) (ω) : 0 ≤ ζ k ω := by
    have h₁ : 0 ≤ sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv (ω k) x)) '' U) :=
      Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ matrixDerivativeNorm_nonneg _
    have h₂ : 0 ≤ sSup ((fun x ↦
        matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x)) '' U) :=
      Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ matrixSecondDerivativeNorm_nonneg _
    dsimp only [ζ]
    positivity
  have hζσ (k : ℤ) (ω) : ζ k ω ≤ ∑ v, σ v k ω := by
    have bound (f : Vec d → ℝ) (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) :
        sSup (f '' U) ≤ ∑ v, sSup (f '' (w v).nbhd (rhoC d + 3)) := by
      have h₀ (v : ι) : 0 ≤ sSup (f '' (w v).nbhd (rhoC d + 3)) :=
        Real.sSup_nonneg fun _ ⟨x, _, h⟩ ↦ h ▸ hf₀ x
      refine Real.sSup_le (fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_) (Finset.sum_nonneg fun v _ ↦ h₀ v)
      obtain ⟨v, hv⟩ := Set.mem_iUnion.1 (hcov hx)
      exact (le_csSup (bddAbove_image_nbhd hf _ _) (Set.mem_image_of_mem f hv)).trans
        (Finset.single_le_sum (fun v _ ↦ h₀ v) (Finset.mem_univ v))
    simp only [σ, windowShellSize, ← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (bound _ ?_ fun _ ↦ matrixDerivativeNorm_nonneg _)
        (zpow_nonneg zero_le_three _))
      (mul_le_mul_of_nonneg_left (bound _ ?_ fun _ ↦ matrixSecondDerivativeNorm_nonneg _)
        (zpow_nonneg zero_le_three _))) (Real.rpow_nonneg zero_le_three _)
    · exact matrixDerivativeNorm_continuous.comp (ShellField.deriv (ω k)).continuous
    · exact matrixSecondDerivativeNorm_continuous.comp (ShellField.secondDeriv (ω k)).continuous
  have hX (v : ι) : (∀ᵐ ω ∂M.P.toMeasure, Summable fun k ↦ α k * σ v k ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c * (∑' k, α k * σ v k ω) ^ 2)) ∂M.P.toMeasure) ≤ 2 := by
    obtain rfl := hwl v
    exact (hwin M (w v)).1 α hα hs hA
  have hXm (v : ι) : Measurable fun ω ↦ ∑' k, α k * σ v k ω := by
    have he : (fun ω ↦ ∑' k, α k * σ v k ω) =
        fun ω ↦ (∑' k, ENNReal.ofReal (α k * σ v k ω)).toReal := by
      funext ω
      rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
      exact tsum_congr fun k ↦ (ENNReal.toReal_ofReal (mul_nonneg (hα k) (hσ₀ _ _ _))).symm
    rw [he]
    exact (Measurable.tsum fun k : {k : ℤ // l < k} ↦
      ((hσm v k.1).const_mul (α k)).ennreal_ofReal).ennreal_toReal
  let Y : (ℤ → ShellField d) → ℝ := fun ω ↦ ∑ v, ∑' k, α k * σ v k ω
  have hYm : Measurable Y := Finset.measurable_fun_sum _ fun v _ ↦ hXm v
  have hdom : ∀ᵐ ω ∂M.P.toMeasure, (Summable fun k ↦ α k * ζ k ω) ∧
      0 ≤ (∑' k, α k * ζ k ω) ∧ (∑' k, α k * ζ k ω) ≤ Y ω := by
    filter_upwards [ae_all_iff.2 fun v ↦ (hX v).1] with ω hω
    have hsum : Summable fun k : {k : ℤ // l < k} ↦ ∑ v, α k * σ v k ω :=
      summable_sum fun v _ ↦ hω v
    have hle (k : {k : ℤ // l < k}) : α k * ζ k ω ≤ ∑ v, α k * σ v k ω := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hζσ _ _) (hα k)
    have hz : Summable fun k : {k : ℤ // l < k} ↦ α k * ζ k ω :=
      hsum.of_nonneg_of_le (fun k ↦ mul_nonneg (hα k) (hζ₀ _ _)) hle
    refine ⟨hz, tsum_nonneg fun k ↦ mul_nonneg (hα k) (hζ₀ _ _), ?_⟩
    exact (hz.tsum_le_tsum hle hsum).trans_eq (Summable.tsum_finsetSum fun v _ ↦ hω v)
  have hYexp : (∫⁻ ω, ENNReal.ofReal (Real.exp (c / N ^ 2 * Y ω ^ 2)) ∂M.P.toMeasure) ≤ 2 := by
    have hpt (ω) : ENNReal.ofReal (Real.exp (c / N ^ 2 * Y ω ^ 2)) ≤
        ∑ v, ENNReal.ofReal N⁻¹ *
          ENNReal.ofReal (Real.exp (c * (∑' k, α k * σ v k ω) ^ 2)) := by
      simp only [← ENNReal.ofReal_mul (inv_nonneg.2 hN₀.le)]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : Y ω ^ 2 ≤ N * ∑ v, (∑' k, α k * σ v k ω) ^ 2 := by
        simpa only [Finset.card_univ] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v ↦ ∑' k, α k * σ v k ω)
      have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : ι ↦ N⁻¹)
        (p := fun v ↦ c * (∑' k, α k * σ v k ω) ^ 2) (fun _ _ ↦ inv_nonneg.2 hN₀.le)
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hN₀.ne')
        (fun _ _ ↦ Set.mem_univ _)
      simp only [smul_eq_mul] at hJ
      refine le_trans (Real.exp_le_exp.2 ?_) hJ
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
      field_simp
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_finsetSum _ fun v _ ↦
      ((((hXm v).pow_const 2).const_mul c).exp.ennreal_ofReal).const_mul _]
    refine (Finset.sum_le_sum fun v _ ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le
      (mul_le_mul_right (hX v).2 _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast (Fintype.card ι),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hN₀.ne', ENNReal.ofReal_one,
      one_mul]
  refine ⟨hdom.mono fun _ h ↦ h.1, le_trans (lintegral_mono_ae ?_) hYexp, fun t ht ↦ ?_⟩
  · filter_upwards [hdom] with ω h
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.2.1 h.2.2 2) (by positivity)))
  · refine le_trans (measure_mono_ae ?_)
      (measure_lt_of_lintegral_shell_exp (by positivity) hYm hYexp ht)
    filter_upwards [hdom] with ω h
    exact fun hω ↦ lt_of_lt_of_le hω h.2.2

end AnomalousScaling.Exports
