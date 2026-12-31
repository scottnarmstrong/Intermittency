module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Exponents.Oscillation.Sum.Sum
public import QuenchedIntermittency.Ext.UpdB.Extended.InviscidMax
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Shared.OrthogonalHaar
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Conventions.Frob.Zero
import IntermittentField.Exponents.Oscillation.Fatou
import IntermittentField.Exponents.Oscillation.Fixed
import IntermittentField.Exponents.Oscillation.FixedMain
import IntermittentField.Exponents.Oscillation.Limit
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Inviscid.Limit.Solution
import QuenchedIntermittency.Ext.UpdB.Extended.WindowMoments

/-!
# The cells of a fixed depth in the interior of the unit cube

`sections/12-order.tex:90`: at the orders `2 ≤ p ≤ γ ^ (-1 + δ)` the `p`-th moment of the inviscid cell
gradients `𝔹_Q ξ` over the cells of scale `-k` which meet `½D` is at most `C ^ p 𝒮⁰_p(k)`, with `C`
independent of `γ` and `p`. For `k ≥ 5` the cells are covered by finitely many windows, and the mean of the
maximal observable is bounded by the running maximum (`orderStep3_windowMoments`). For `k ≤ 4` the cell
gradients are bounded by the maximum principle.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The cells of `exoscCells` are measurable in the realization. -/
theorem order_aemeasurable_exoscCells (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (W : Set (Vec d)) (ξ : Vec d) (p : ℝ), 0 ≤ p → ∀ k : ℤ, 0 ≤ k →
        AEMeasurable (fun ω ↦ exoscCells W ω ξ p k) M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, HM⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot W ξ p hp k hk ↦ ?_⟩
  have hfin := exosc_finite_cellsIn (d := d) k W
  simp only [exoscCells, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.aemeasurable_fun_sum _ fun y hy ↦ ?_
  have hsub := (gndesc_cellIndex_eq (d := d) (show -k ≤ 0 by omega) ▸ (hfin.mem_toFinset.1 hy).1 :
    y ∈ {y | cube (latticePt (-k) y) (-k) ⊆ cube 0 0})
  refine HM γ hγ hle M hM hrot (-k) y hsub
    (fun B ↦ (3 : ℝ) ^ (-(k * d : ℤ)) * vecNorm (matVecMul B ξ) ^ p) ?_
  have hv : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ξ) := by
    unfold vecNorm matVecMul
    fun_prop
  exact continuous_const.mul (hv.rpow_const fun _ ↦ Or.inr hp)

/-- One component of the cell gradients, at the depths `k ≥ 5`. -/
private theorem component_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 → ∀ t : ℕ,
        ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-((t : ℤ) + 5)) 0 |
          (cube (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5)) ∩
            Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
          (3 : ℝ) ^ (-(((t : ℤ) + 5) * d : ℤ)) * |vecDot e (matVecMul (inviscidCellMatrix 0
            (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5)) ω) ξ)| ^ p) ∂M.P.toMeasure ≤
        ENNReal.ofReal (123 ^ d * (27 * Real.sqrt d) ^ p * C ^ p) * exexistSeq M e p (t + 2) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, Cδ, Csl, csg, cT, hC, -, -, -, -, HW⟩ := orderStep3_windowMoments d hd hcstar
  obtain ⟨γ₁, hγ₁, HW⟩ := HW (3 / 4) (by norm_num) δ hδ
  obtain ⟨γ₂, hγ₂, HT⟩ := exosc_ae_tendsto_gen d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HS⟩ := order_tendsto_structureMax d hd cstar hcstar
  refine ⟨C, hC, min γ₁ (min γ₂ γ₃), lt_min hγ₁.1 (lt_min hγ₂ hγ₃), ?_⟩
  intro γ hγ hle p hp M hM hrot e ξ he hξ t
  have hle₁ := hle.trans (min_le_left ..)
  have hle₂ := hle.trans ((min_le_right ..).trans (min_le_left ..))
  have hle₃ := hle.trans ((min_le_right ..).trans (min_le_right ..))
  have hp₀ : 0 < p := by linarith only [hp.1]
  have he₀ : e ≠ 0 := fun h ↦ by simp [h, vecNorm] at he
  obtain ⟨ν, hν⟩ := order_exists_seq_viscosity
  have hB := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (123 ^ d * (27 * Real.sqrt d) ^ p * C ^ p))
    (HS γ hγ hle₃ M hM hrot e he p hp.1 (-((t : ℤ) + 5)) (-3) (t + 2) (by omega)
      (by push_cast; ring)) (Or.inr ENNReal.ofReal_ne_top)).comp hν
  refine exosc_fatou (fun j ↦ ENNReal.measurable_ofReal.comp_aemeasurable
    (exosc_aemeasurable_sum_gen { M with nu := (ν j).1, nu_pos := (ν j).2 } (k := (t : ℤ) + 5)
      (by omega) (Metric.ball 0 (1 / 4)) e ξ hp₀.le ((3 : ℝ) ^ (-(((t : ℤ) + 5) * d : ℤ)))))
    ?_ hB (Eventually.of_forall fun j ↦ ?_)
  · filter_upwards [HT γ hγ hle₂ M hM hrot ((t : ℤ) + 5) (by omega) (Metric.ball 0 (1 / 4)) e ξ hp₀
      ((3 : ℝ) ^ (-(((t : ℤ) + 5) * d : ℤ)))] with ω hω
    exact (ENNReal.tendsto_ofReal hω).comp hν
  · exact exosc_cells_nu { M with nu := (ν j).1, nu_pos := (ν j).2 } Cδ (C ^ p) t he₀ hp₀ hξ _
      fun m _ ↦ (HW γ ⟨hγ, hle₁⟩ p hp { M with nu := (ν j).1, nu_pos := (ν j).2 } hM hrot
        (-((t : ℤ) + 5)) e he (exoscWindow m) rfl (by change _ ≤ (-(((0 : ℕ) : ℤ) + 3) : ℤ); omega) 0
        (by change (-(((0 : ℕ) : ℤ) + 3) : ℤ) ≤ 0; omega)).1

/-- The cells of a bounded depth, by the maximum principle for the inviscid solution. -/
private theorem shallow_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ : ℕ) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p : ℝ, 1 ≤ p →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ k : ℕ, k ≤ k₀ → ∀ W : Set (Vec d),
        ∫⁻ ω, ENNReal.ofReal (exoscCells W ω ξ p k) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C ^ p) * exexistSeq M e' p k := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, HL⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  obtain ⟨γ₂, hγ₂, HF⟩ := scale_face d hd cstar hcstar
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = d * (d * ((3 : ℝ) ^ k₀ * Real.sqrt d)) := ⟨_, rfl⟩
  have hR₀ : 0 < R := by rw [hR]; positivity
  refine ⟨R / (3 / 4), by positivity, min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro γ hγ hle p hp M hM hrot e' ξ he hξ k hk W
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨α, -, HL⟩ := HL γ hγ (hle.trans (min_le_left ..))
  have hfin := exosc_finite_cellsIn (d := d) k W
  have hpt : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (exoscCells W ω ξ p k) ≤ ENNReal.ofReal (R ^ p) := by
    filter_upwards [(HL M hM hrot).1] with ω hω
    have hcell : ∀ y ∈ hfin.toFinset, (3 : ℝ) ^ (-((k : ℤ) * d : ℤ)) * vecNorm (matVecMul
        (inviscidCellMatrix 0 (latticePt (-(k : ℤ)) y) (-(k : ℤ)) ω) ξ) ^ p ≤
          (3 : ℝ) ^ (-((k : ℤ) * d : ℤ)) * R ^ p := fun y hy ↦ by
      have hsub := (gndesc_cellIndex_eq (d := d) (show -(k : ℤ) ≤ 0 by omega) ▸ (hfin.mem_toFinset.1 hy).1 :
        y ∈ {y | cube (latticePt (-(k : ℤ)) y) (-(k : ℤ)) ⊆ cube 0 0})
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vecNorm_nonneg _) ?_ hp₀) (by positivity)
      have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm
        (inviscidCellMatrix 0 (latticePt (-(k : ℤ)) y) (-(k : ℤ)) ω) ξ
      rw [hξ, mul_one] at h
      refine h.trans ((matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
        ((matrixFrobeniusNorm_le_sum_abs_entries _).trans ?_))
      have h₁ (i j : Fin d) := (ivcells_entry_bound (fun ξ ↦ (hω 0 ξ).1) hsub i j).trans
        (mul_le_mul_of_nonneg_right (by
          rw [zpow_neg, inv_inv, zpow_natCast]
          exact pow_le_pow_right₀ (by norm_num) hk) (Real.sqrt_nonneg d) :
            _ ≤ (3 : ℝ) ^ k₀ * Real.sqrt d)
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h₁ i j).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hR]
    have hcard : (hfin.toFinset.card : ℝ) ≤ 3 ^ (k * d) := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      have h := Set.ncard_le_ncard (Set.sep_subset (cellIndex d (-(k : ℤ)) 0) fun y ↦
        (cube (latticePt (-(k : ℤ)) y) (-(k : ℤ)) ∩ W).Nonempty) (finite_cellIndex d _ 0)
      rw [TwoLevel.ncard_cellIndex_eq_pow (by omega), show (0 - -(k : ℤ)).toNat = k by omega,
        mul_comm d] at h
      exact_mod_cast h
    refine ENNReal.ofReal_le_ofReal ?_
    rw [exoscCells, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine (Finset.sum_le_card_nsmul _ _ _ hcell).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    refine mul_le_of_le_one_left (by positivity) ?_
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const, measure_univ, mul_one, Real.div_rpow hR₀.le (by norm_num)]
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl
    ((HF γ hγ (hle.trans (min_le_right ..)) M hM hrot e' he p hp).2 (max (k : ℤ) 2) (le_max_right ..)))
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]

/-- **(e.ord1.osc), the fixed cells.** At the orders `2 ≤ p ≤ γ ^ (-1 + δ)` the cells of scale `-k`
which meet `½D` satisfy `E ∑_Q |Q| |𝔹_Q ξ|^p ≤ C ^ p 𝒮⁰_p(k)`. The constant `C` is chosen before `γ`
and `p`. -/
theorem order_fixed_cells (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ k : ℕ,
        ∫⁻ ω, ENNReal.ofReal (exoscCells (Metric.ball 0 (1 / 4)) ω ξ p k) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C ^ p) * exexistSeq M e' p k := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, hC₁, γ₁, hγ₁, H₁⟩ := component_le d hd cstar hcstar hδ
  obtain ⟨C₂, hC₂, γ₂, hγ₂, H₂⟩ := shallow_le d hd cstar hcstar 4
  obtain ⟨γ₃, hγ₃, HF⟩ := exconv_frob_zero d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, HM⟩ := order_exexistSeq_monotone d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, HC⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hC₁₀ : 0 < C₁ := zero_lt_one.trans_le hC₁
  refine ⟨max C₂ (d * (123 ^ d * (27 * Real.sqrt d) * C₁ * (d : ℝ) ^ (1 / 2 : ℝ))), by positivity,
    min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), by positivity, fun γ hγ hle p hp ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄, hle₅⟩ := hle
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 123 ^ d * (27 * Real.sqrt d) ^ p * C₁ ^ p := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAdef]; positivity
  have hconst : (d : ℝ) ^ (p - 1) * (d * (A * (d : ℝ) ^ (p / 2))) ≤
      (d * (123 ^ d * (27 * Real.sqrt d) * C₁ * (d : ℝ) ^ (1 / 2 : ℝ))) ^ p := by
    have h₁ : (d : ℝ) ^ (p - 1) * d = (d : ℝ) ^ p := by
      rw [Real.rpow_sub_one hd₀.ne', div_mul_cancel₀ _ hd₀.ne']
    have h₂ : ((d : ℝ) ^ (1 / 2 : ℝ)) ^ p = (d : ℝ) ^ (p / 2) := by
      rw [← Real.rpow_mul hd₀.le]
      congr 1
      ring
    rw [← mul_assoc, h₁, Real.mul_rpow hd₀.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hC₁₀.le, Real.mul_rpow (x := 123 ^ d) (by positivity) (by positivity), h₂,
      hAdef]
    have h₃ : (123 : ℝ) ^ d ≤ (123 ^ d) ^ p :=
      Real.self_le_rpow_of_one_le (one_le_pow₀ (by norm_num)) hp₁
    gcongr
  intro M hM hrot e' ξ he' hξ k
  rcases le_or_gt k 4 with hk₄ | hk₄
  · exact (H₂ γ hγ hle₂ p hp₁ M hM hrot e' ξ he' hξ k hk₄ _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hC₂.le (le_max_left ..) hp₀.le)) le_rfl)
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 5 := ⟨k - 5, by omega⟩
  have hcast : ((t + 5 : ℕ) : ℤ) = (t : ℤ) + 5 := by push_cast; rfl
  have hdir (a : Fin d) : vecNorm (Pi.single a (1 : ℝ) : Vec d) = 1 := by simp [vecNorm]
  have hcomp (a : Fin d) := (H₁ γ hγ hle₁ p hp M hM hrot (Pi.single a 1) ξ (hdir a) hξ t).trans
    (mul_le_mul' (le_of_eq (congrArg ENNReal.ofReal hAdef.symm))
      (show exexistSeq M (Pi.single a 1) p (t + 2) ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * exexistSeq M e' p (t + 5) by
        have h := HF γ hγ hle₃ M hM hrot e' (Pi.single a 1) he' (hdir a) p hp.1 0
          (-((t + 2 : ℕ) : ℤ)) (by push_cast; omega)
        rw [exexistSeq_eq M _ p (n := t + 2) _ (by ring), exexistSeq_eq M _ p (n := t + 2) _ (by ring)] at h
        exact (h.1.trans h.2).trans
          (mul_le_mul' le_rfl (HM γ hγ hle₄ M hM hrot e' he' p hp₁ (by omega)))))
  have hfin := exosc_finite_cellsIn (d := d) ((t : ℤ) + 5) (Metric.ball 0 (1 / 4))
  have hpt (ω : ℤ → ShellField d) := exosc_pointwise hp₁ _ hfin
    ((3 : ℝ) ^ (-(((t : ℤ) + 5) * d : ℤ))) (by positivity)
    (fun y ↦ inviscidCellMatrix 0 (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5)) ω) ξ
  simp only [exoscCells, hcast]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun a _ ↦ ?_]
  · refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ hcomp a)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal (hconst.trans
      (Real.rpow_le_rpow (by positivity) (le_max_right ..) hp₀.le))) le_rfl)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hd₀.le, ENNReal.ofReal_mul hA.le,
      ENNReal.ofReal_natCast]
    ring
  · refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    simp only [finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.aemeasurable_fun_sum _ fun y hy ↦ ?_
    have hsub := (gndesc_cellIndex_eq (d := d) (show -((t : ℤ) + 5) ≤ 0 by omega) ▸
      (hfin.mem_toFinset.1 hy).1 :
        y ∈ {y | cube (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5)) ⊆ cube 0 0})
    exact HC γ hγ hle₅ M hM hrot _ y hsub (fun B ↦ (3 : ℝ) ^ (-(((t : ℤ) + 5) * d : ℤ)) *
      |vecDot (Pi.single a 1) (matVecMul B ξ)| ^ p) (continuous_const.mul
        ((exosc_continuous_vecDot_mulVec _ ξ).abs.rpow_const fun _ ↦ Or.inr (by linarith only [hp₁])))

end QuenchedIntermittency
