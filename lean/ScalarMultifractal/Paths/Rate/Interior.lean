module

public import ScalarMultifractal.Paths.Rate.CellBound

import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Ext.Path.CellBound
import LagrangianIntermittency.Frozen.exit_estimate
import ScalarMultifractal.Paths.Rate.Weight

/-!
# The column moments over the interior cells

`sections/12-paths.tex:24-28`. In the mean, the average of `|𝔹_Q ξ|^p` over the interior cells is at most
`C (1+N)^{13p/2} 3^{-np} Θ_p + C 3^{-θN}`, `N = m - n`, for every rate `θ`: the cells with weight above `C (1+N)^{13}`
are rare, and `|𝔹_Q ξ| ≤ d 3^N` on them.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open LagrangianIntermittency LagrangianIntermittency.PathMoments
open scoped ENNReal NNReal

namespace ScalarMultifractal.Paths.Rate

variable {d : ℕ}

/-- The average over the cells, as a finite sum in `ℝ≥0∞`. -/
private theorem ofReal_cellAvg {s : Set (Fin d → ℤ)} (hs : s.Finite) {f : (Fin d → ℤ) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hne : s.Nonempty) :
    ENNReal.ofReal (cellAvg s fun y ↦ f y) = (s.ncard : ℝ≥0∞)⁻¹ * ∑ y ∈ hs.toFinset, ENNReal.ofReal (f y) := by
  have := hs.fintype
  have hc : 0 < s.ncard := (Set.ncard_pos hs).2 hne
  rw [cellAvg, finsum_eq_sum_of_fintype, ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hf y, div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity), Nat.card_coe_set_eq, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hc),
    ENNReal.ofReal_natCast]
  congr 2
  exact (Finset.sum_subtype _ (fun y ↦ hs.mem_toFinset) f).symm

/-- **The interior cells in the mean.** -/
theorem exists_columnMoment_interior_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₀ → ∀ p θ : ℝ, 2 ≤ p → 0 ≤ θ →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m n : ℤ, n + 2 ≤ m → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ljlowB_columnMoment M p m n (ljlowB_interiorCells d n m) ξ ≤
        ENNReal.ofReal (C * (1 + ((m : ℝ) - n)) ^ (13 * p / 2) * (3 : ℝ) ^ (-(n * p))) *
            ljlowA_theta M hd hγ p m n (Measure.dirac ξ) +
          ENNReal.ofReal (C * (3 : ℝ) ^ (-(θ * ((m : ℝ) - n)))) := by
  obtain ⟨Cex, cex, hCex, hcex, -, hexit⟩ := exit_estimate d hd
  obtain ⟨C₁, ε₀, γ₁, Creg, CA, hC₁, -, -, hγ₁, -, hexit⟩ := hexit cstar hcstar
  obtain ⟨γ₂, hγ₂, htail⟩ := weight_tail d hd hcstar.1
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hγle p θ hp hθ ↦ ?_⟩
  have hlog : 0 < |Real.log γ| := abs_pos.2 (Real.log_neg hγ.1 (by linarith [hγ.2])).ne
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨C₀, hC₀, htail⟩ := htail (1 + (p + θ) * Real.log 3) (C₁ * γ * |Real.log γ| ^ 6)
    (le_add_of_nonneg_right (by positivity)) (by have := hγ.1; positivity)
  have hCm : 0 < max Cex cex⁻¹ := (by linarith : (0 : ℝ) < Cex).trans_le (le_max_left _ _)
  set A : ℝ := 3 ^ d * max Cex cex⁻¹ * C₀ with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A ^ (p / 2) + (d : ℝ) ^ p * C₀, by positivity, fun M hM hRot m n hnm ξ hξ ↦ ?_⟩
  have := neZero_of_model M
  obtain ⟨hΞ, hex⟩ := hexit γ hγ (hγle.trans (min_le_left _ _)) M hM hRot
  set Ξ : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ↦ exitThreshold M Creg CA ε₀ (n + 1) (latticePt n y) with hΞd
  set N : ℝ := (m : ℝ) - n with hN
  have hN2 : 2 ≤ N := by rw [hN]; have : ((n + 2 : ℤ) : ℝ) ≤ m := by exact_mod_cast hnm
                         push_cast at this; linarith
  set Λ : ℝ := C₀ * (1 + N) ^ 13 with hΛ
  set P := M.P.toMeasure with hP
  set I := cellIndex d n (m - 2) with hI
  have hfin : I.Finite := finite_cellIndex d n (m - 2)
  have hne : I.Nonempty := by
    rw [← Set.ncard_pos hfin, TwoLevel.ncard_cellIndex_eq_pow (by omega)]; positivity
  set K : ℝ≥0∞ := (I.ncard : ℝ≥0∞) with hK
  have hK0 : K ≠ 0 := by rw [hK, Nat.cast_ne_zero]; exact ((Set.ncard_pos hfin).2 hne).ne'
  have hKt : K ≠ ⊤ := ENNReal.natCast_ne_top _
  set B : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ω ↦ Book.Ch02.vecNorm
    (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) with hB
  have hB0 (y ω) : 0 ≤ B y ω := norm_nonneg _
  set D : ℝ := (d * (3 : ℝ) ^ (m - n)) ^ p with hD
  set bad : (Fin d → ℤ) → Set (ℤ → ShellField d) := fun y ↦
    toMeasurable P {ω | Λ < ljlowA_weight M m n y (Ξ y ω) ω} with hbad
  set a : ℝ := ((3 : ℝ) ^ (2 * n) / (3 ^ d * max Cex cex⁻¹ * Λ)) ^ (p / 2) with ha
  have hΛ0 : 0 < Λ := by positivity
  have ha0 : 0 < a := by positivity
  have hreg : ∀ᵐ ω ∂P, ω ∈ OmegaReg d γ := by
    obtain ⟨hmeas, hfull, -⟩ := ivbridge_regEvent_properties M hM hcstar.1
    have h : ∀ᵐ ω ∂P, ω ∈ ivbridge_regEvent M := (mem_ae_iff_prob_eq_one hmeas).2 hfull
    rw [← hM.1]
    exact h
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (cellAvg I fun y ↦
      (ljlowB_interiorCells d n m).indicator (fun z ↦ B z ω ^ p) y.1) ≤
      ENNReal.ofReal a⁻¹ * ljlowA_quenchedTheta M hd hγ p m n ξ ω +
        K⁻¹ * ∑ y ∈ hfin.toFinset, (bad y).indicator (fun _ ↦ ENNReal.ofReal D) ω := by
    filter_upwards [hreg, ae_all_iff.2 fun y ↦ hex m n hnm (n + 1) (by omega) (latticePt n y)] with ω hω hE
    classical
    rw [ofReal_cellAvg hfin (f := fun y ↦ (ljlowB_interiorCells d n m).indicator (fun z ↦ B z ω ^ p) y)
      (fun y ↦ Set.indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (hB0 z ω) _) y) hne]
    set G := hfin.toFinset.filter fun y ↦ y ∈ ljlowB_interiorCells d n m ∧ ljlowA_weight M m n y (Ξ y ω) ω ≤ Λ
    have h1 := average_goodCells_le_theta M hd hγ hcstar hM hRot hnm hω ξ hCex hcex hp (Ξ := fun y ↦ Ξ y ω)
      (fun y ↦ (hΞ _ _).1 ω) (Λ := Λ) (fun y _ t ht htn hC x hx ↦ by
        have e : (3 : ℝ) ^ (2 * (n + 1 - n)) = 9 := by rw [add_sub_cancel_left]; norm_num
        have h := hE y _ (Set.mem_insert_of_mem _ rfl) t ht htn
        rw [e, add_sub_cancel_right] at h
        exact h hC x (subset_closure hx)) G (fun y hy ↦ by
        have := Finset.mem_filter.1 hy
        exact ⟨hfin.mem_toFinset.1 this.1, this.2⟩)
    have h2 : K⁻¹ * ∑ y ∈ G, ENNReal.ofReal (B y ω ^ p) ≤
        ENNReal.ofReal a⁻¹ * ljlowA_quenchedTheta M hd hγ p m n ξ ω := by
      refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h1)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one, one_mul]
    refine le_trans ?_ (add_le_add_left h2 _)
    rw [← mul_add, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun y hy ↦ ?_)
    by_cases hyS : y ∈ ljlowB_interiorCells d n m
    · rw [Set.indicator_of_mem hyS]
      by_cases hW : ljlowA_weight M m n y (Ξ y ω) ω ≤ Λ
      · rw [ite_eq_left ⟨hyS, hW⟩]; exact le_self_add
      · refine le_trans ?_ le_add_self
        rw [Set.indicator_of_mem (show ω ∈ bad y from subset_toMeasurable P _ (lt_of_not_ge hW))]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hB0 _ _)
          (Ext.Path.cellMatrix_apply_le M hnm (hfin.mem_toFinset.1 hy) ω hξ) (by linarith))
    · rw [Set.indicator_of_notMem hyS, ENNReal.ofReal_zero]; exact zero_le
  have hbadP (y : Fin d → ℤ) : P (bad y) ≤ ENNReal.ofReal (C₀ * Real.exp (-((1 + (p + θ) * Real.log 3) * N))) := by
    rw [hbad, measure_toMeasurable]
    exact htail γ M hM hRot (hγle.trans (min_le_right _ _)) (by omega) y (Ξ y) (hΞ _ _).1 (hΞ _ _).2.2.2.1 N
      (by linarith)
  have hm (y : Fin d → ℤ) : Measurable ((bad y).indicator fun _ ↦ ENNReal.ofReal D) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  refine (lintegral_mono_ae hpt).trans ?_
  have hms : Measurable fun ω ↦ ∑ y ∈ hfin.toFinset, (bad y).indicator (fun _ ↦ ENNReal.ofReal D) ω :=
    Finset.measurable_fun_sum _ fun y _ ↦ hm y
  rw [lintegral_add_right _ (hms.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ljlowA_theta, lintegral_dirac,
    lintegral_const_mul _ hms, lintegral_finsetSum _ fun y _ ↦ hm y]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) ?_
  · have e : a⁻¹ = A ^ (p / 2) * (1 + N) ^ (13 * p / 2) * (3 : ℝ) ^ (-(n * p)) := by
      rw [ha, ← Real.inv_rpow (by positivity), inv_div,
        show 3 ^ d * max Cex cex⁻¹ * Λ / (3 : ℝ) ^ (2 * n) = A * (1 + N) ^ (13 : ℝ) * (3 : ℝ) ^ (-(2 * n : ℝ)) by
          rw [hA, hΛ, Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
          congr 1
          · norm_cast; ring
          · exact_mod_cast (Real.rpow_intCast 3 (2 * n)).symm,
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)]
      congr 2 <;> ring_nf
    rw [e]
    have : 0 < (d : ℝ) ^ p * C₀ := by positivity
    gcongr
    linarith
  · refine (mul_le_mul' le_rfl (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal D *
      ENNReal.ofReal (C₀ * Real.exp (-((1 + (p + θ) * Real.log 3) * N)))) fun y _ ↦ ?_)).trans ?_
    · rw [lintegral_indicator_const (measurableSet_toMeasurable _ _)]
      exact mul_le_mul' le_rfl (hbadP y)
    · rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, ← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, one_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : D = (d : ℝ) ^ p * (3 : ℝ) ^ (N * p) := by
        rw [hD, Real.mul_rpow hd0.le (by positivity), Real.rpow_mul (by norm_num), hN, ← Int.cast_sub,
          Real.rpow_intCast]
      have e2 : Real.exp (-((1 + (p + θ) * Real.log 3) * N)) ≤ (3 : ℝ) ^ (-(N * p)) * (3 : ℝ) ^ (-(θ * N)) := by
        rw [← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num)]
        exact Real.exp_le_exp.2 (by nlinarith only [hN2])
      have e3 : (3 : ℝ) ^ (N * p) * (3 : ℝ) ^ (-(N * p)) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      calc D * (C₀ * Real.exp (-((1 + (p + θ) * Real.log 3) * N)))
          ≤ (d : ℝ) ^ p * (3 : ℝ) ^ (N * p) * (C₀ * ((3 : ℝ) ^ (-(N * p)) * (3 : ℝ) ^ (-(θ * N)))) := by
            rw [e1]; gcongr
        _ = (d : ℝ) ^ p * C₀ * (3 : ℝ) ^ (-(θ * N)) * ((3 : ℝ) ^ (N * p) * (3 : ℝ) ^ (-(N * p))) := by ring
        _ ≤ _ := by
            rw [e3, mul_one]
            have : 0 < A ^ (p / 2) := by positivity
            gcongr
            linarith

end ScalarMultifractal.Paths.Rate
