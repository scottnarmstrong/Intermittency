module

public import QuenchedIntermittency.Lower.Cells.Good
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Weighted.Children.TreeChild
import IntermittentField.Frozen.structureFn_eq_structureFunction
import QuenchedIntermittency.Ext.UpdB.Extended.WindowMoments
import QuenchedIntermittency.Ext.Window.DirectionMoment
import QuenchedIntermittency.Lower.Cells.Index
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The second window test at the orders `p ≤ Λ γ ^ (-1/2)`

§11, Step 8.5. The mean of the maximal observable of a window is bounded by the running maximum of
the structure functions at every order `p ≤ Λ γ ^ (-1/2)`. When the structure function is
nondecreasing up to a factor two, Markov's inequality gives the test (B2) of a good cell with
failure probability `1/1000`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Markov's inequality for the average of a finite family with a common bound for the means. -/
private theorem order_average_markov {Ω V : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Finset V) {F : V → Ω → ℝ≥0∞} (hF : ∀ u ∈ T, Measurable (F u)) {B t : ℝ≥0∞}
    (hB : ∀ u ∈ T, ∫⁻ ω, F u ω ∂μ ≤ B) (ht₀ : t ≠ 0) (ht : t ≠ ⊤) :
    μ {ω | t < (∑ u ∈ T, F u ω) / T.card} ≤ B / t := by
  have hsum : Measurable fun ω ↦ ∑ u ∈ T, F u ω := Finset.measurable_fun_sum T hF
  refine (measure_mono fun ω hω ↦ (show t ≤ _ from le_of_lt hω)).trans
    ((meas_ge_le_lintegral_div (hsum.div_const _).aemeasurable ht₀ ht).trans
      (ENNReal.div_le_div_right ?_ t))
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ hsum, lintegral_finsetSum _ hF]
  calc _ ≤ (T.card * B) * (T.card : ℝ≥0∞)⁻¹ := by
        gcongr
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul T _ B hB
    _ = B * ((T.card : ℝ≥0∞) * (T.card : ℝ≥0∞)⁻¹) := by ring
    _ ≤ B := mul_le_of_le_one_right bot_le (ENNReal.mul_inv_le_one _)

/-- The test (B2) of a good cell fails with probability at most `1/1000`, at every order
`2 ≤ p ≤ Λ γ ^ (-1/2)`, when the structure functions below the window are at most twice the one at
the scale `l + 2`, which is positive and finite. -/
theorem order_bottom_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ Cδ K2 : ℝ, 1 ≤ Cδ ∧ 1 ≤ K2 ∧ ∀ Λ : ℝ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p ∈ Set.Icc 2 (Λ * γ ^ (-(1 / 2 : ℝ))),
      ∀ (n l : ℤ) (hl : n + 5 ≤ l),
      structureFn M e' p (l + 2) n (by omega) ≠ 0 → structureFn M e' p (l + 2) n (by omega) ≠ ⊤ →
      (∀ (l' : ℤ) (h : n + 2 ≤ l'), l' ≤ l + 2 →
        structureFn M e' p l' n h ≤ 2 * structureFn M e' p (l + 2) n (by omega)) →
      ∀ zQ uJ : Fin d → ℤ,
        M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ} ≤ 1 / 1000 := by
  obtain ⟨C, Cδ, _, _, _, hC, hCδ, -, -, -, H⟩ := orderStep3_windowMoments_fixedOrder d hd hcstar
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨Cδ, 2000 * d * (C * d), hCδ, ?_, fun Λ ↦ ?_⟩
  · have h := one_le_mul_of_one_le_of_one_le hC hd₁
    nlinarith only [h, hd₁]
  obtain ⟨γ₀, hγ₀, H⟩ := H (3 / 4) (by norm_num) 1 le_rfl Λ
  refine ⟨γ₀, hγ₀.1, fun γ hγ hle M hM hrot e' he p hp n l hl h₀ htop hS zQ uJ ↦ ?_⟩
  have hγ₁ : γ ≤ 1 / 256 := hle.trans hγ₀.2
  have hp₀ : 0 ≤ p := zero_le_two.trans hp.1
  set S := structureFn M e' p (l + 2) n (by omega) with hSdef
  have hh : (((blockLength (3 / 4) γ).toNat : ℕ) : ℤ) = blockLength (3 / 4) γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))
  have hdir (i : Fin d) : vecNorm (Pi.single i (1 : ℝ)) = 1 := by simp [vecNorm]
  have hmeas (u : Fin d → ℤ) : Measurable fun ω ↦ lowFlatSum M ω Cδ n p l u :=
    Finset.measurable_fun_sum _ fun i _ ↦
      wtChildren_measurable_flatObservable M Cδ _ (l + 2)
        (show n + 2 ≤ (lowWindow l u).scale by change n + 2 ≤ l - 3; omega) hp₀
  have hmean (u : Fin d → ℤ) : ∫⁻ ω, lowFlatSum M ω Cδ n p l u ∂M.P.toMeasure ≤
      ENNReal.ofReal (2 * d * (C * d) ^ p) * S := by
    have hw : n + 2 ≤ (lowWindow l u).scale := by change n + 2 ≤ l - 3; omega
    have hi (i : Fin d) : ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (l + 2)
        (lowWindow l u) ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) * (ENNReal.ofReal ((d : ℝ) ^ p) * (2 * S)) := by
      refine ((H γ ⟨hγ, hle⟩ p ⟨by linarith only [hp.1], hp.2⟩ M hM hrot _ hh n _ (hdir i) _ hw
        (l + 2) (by change l - 3 ≤ l + 2; omega)).1).trans (mul_le_mul_right ?_ _)
      refine Finset.sup_le fun l' hl' ↦ ?_
      have hl'' : n + 2 ≤ l' ∧ l' ≤ l - 3 := Finset.mem_Icc.1 hl'
      rw [← structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ₁⟩ M hM hrot n _ _ (hdir i)
        (hdir i) p hp.1 l' hl''.1]
      exact (qwindow_structureFn_direction_le_of_one_le hd hcstar M hM hrot
        (by linarith only [hp.1]) hl''.1 he (hdir i)).trans
          (mul_le_mul_right (hS l' hl''.1 (by omega)) _)
    unfold lowFlatSum
    rw [lintegral_finsetSum _ fun i _ ↦ wtChildren_measurable_flatObservable M Cδ _ (l + 2) hw hp₀]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hi i).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Real.mul_rpow hC₀.le (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    ring
  have hfin : (lowFarIndex l zQ uJ).Finite :=
    (lowCellsOf_finite (by omega : l - 5 ≤ l) zQ).subset fun _ hu ↦ hu.1
  have hK : 0 < (2000 * d * (C * d)) ^ p := by positivity
  have hKp : 1000 * (2 * d * (C * d) ^ p) ≤ (2000 * d * (C * d)) ^ p := by
    rw [Real.mul_rpow (x := 2000 * d) (y := C * d) (by positivity) (by positivity)]
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2000 * d by linarith only [hd₁])
      (by linarith only [hp.1] : (1 : ℝ) ≤ p)
    rw [Real.rpow_one] at h
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (C * d) ^ p by positivity)
    refine le_trans (le_of_eq ?_) h'
    ring
  have hmain := order_average_markov M.P.toMeasure hfin.toFinset (fun u _ ↦ hmeas u)
    (fun u _ ↦ hmean u) (mul_ne_zero (ENNReal.ofReal_pos.2 hK).ne' h₀)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop)
  refine (measure_mono fun ω hω ↦ ?_).trans (hmain.trans ?_)
  · have h := not_le.1 hω
    rwa [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin] at h
  · rw [ENNReal.mul_div_mul_right _ _ h₀ htop, ← ENNReal.ofReal_div_of_pos hK,
      show (1 / 1000 : ℝ≥0∞) = ENNReal.ofReal (1 / 1000) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hK).2 ?_)
    linarith only [hKp]

end QuenchedIntermittency
