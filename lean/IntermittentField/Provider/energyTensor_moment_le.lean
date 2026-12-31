module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height

import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Dissipation.Moments.Energy.Pointwise
import IntermittentField.Dissipation.Moments.Osc.Products
import IntermittentField.Frozen.chainOscillation_moment_le
import IntermittentField.Frozen.cubeError_moment_le
import IntermittentField.Frozen.log_structureFn_sub_height_le

/-! Proof of the dissipation moment bound in Proposition 4.6. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

private theorem energy_shifted_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Ω → ℝ} (hE : Measurable E) (hE₀ : ∀ ω, 0 ≤ E ω)
    {r a C : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : eLpNorm E (ENNReal.ofReal r) μ ≤ ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal ((1 + a * E ω) ^ r) ∂μ) ≤
      ENNReal.ofReal ((1 + a) ^ r * (1 + C ^ r)) := by
  have hm : (∫⁻ ω, ENNReal.ofReal (E ω ^ r) ∂μ) ≤ ENNReal.ofReal (C ^ r) := by
    have hn : eLpNorm E (ENNReal.ofReal r) μ = eLpNorm' E r μ := by
      rw [eLpNorm_eq_eLpNorm' ((ENNReal.ofReal_pos.mpr hr).ne') ENNReal.ofReal_ne_top
        hE.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
    calc
      _ = ∫⁻ ω, ‖E ω‖ₑ ^ r ∂μ := by
        congr 1
        funext ω
        rw [Real.enorm_of_nonneg (hE₀ ω), ENNReal.ofReal_rpow_of_nonneg (hE₀ ω) hr.le]
      _ ≤ _ := by
        rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hr, ← hn,
          ← ENNReal.ofReal_rpow_of_nonneg hC hr.le]
        exact ENNReal.rpow_le_rpow h hr.le
  let D := (1 + a) ^ r
  have hD : 0 ≤ D := Real.rpow_nonneg (by linarith only [ha]) _
  have hb (ω : Ω) : (1 + a * E ω) ^ r ≤ D * (1 + E ω ^ r) := by
    have hz : 0 ≤ 1 + a * E ω := by linarith only [mul_nonneg ha (hE₀ ω)]
    by_cases hw : E ω ≤ 1
    · have hp := Real.rpow_le_rpow hz (add_le_add_right
        (mul_le_mul_of_nonneg_left hw ha) 1) hr.le
      exact (by simpa only [mul_one] using hp : _ ≤ D).trans
        (le_mul_of_one_le_right hD (le_add_of_nonneg_right (Real.rpow_nonneg (hE₀ ω) _)))
    · have hw' : 1 ≤ E ω := le_of_not_ge hw
      have hp := Real.rpow_le_rpow hz (show 1 + a * E ω ≤ (1 + a) * E ω by
        rw [add_mul, one_mul]; exact add_le_add_left hw' _) hr.le
      rw [Real.mul_rpow (by linarith only [ha] : 0 ≤ 1 + a) (hE₀ ω)] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hD)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (D * (1 + E ω ^ r)) ∂μ :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hb ω)
    _ = ENNReal.ofReal D * (1 + ∫⁻ ω, ENNReal.ofReal (E ω ^ r) ∂μ) := by
      simp only [ENNReal.ofReal_mul hD, ENNReal.ofReal_add zero_le_one
        (Real.rpow_nonneg (hE₀ _) _), ENNReal.ofReal_one]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hC _),
        ENNReal.ofReal_one]
      exact mul_le_mul' le_rfl (add_le_add_right hm _)

/-- Proposition 4.6, first bound of `e.dissipation.fixed`: moments of the dissipation. -/
theorem energyTensor_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∀ q : ℝ, 1 ≤ q → ∃ γq : ℝ, 0 < γq ∧ ∀ T : ℝ, ∃ CqT : ℝ,
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γq → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      height M.nu γ cstar m n ≤ T →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          vecDot e (matVecMul (energyTensor M m (cube (latticePt n (y : Fin d → ℤ)) n) ω) e) ^ q)
        ∂M.P.toMeasure ≤ ENNReal.ofReal CqT := by
  obtain ⟨Hosc, hHosc, hosc⟩ := chainOscillation_moment_le d hd cstar hcstar κ hκ
  obtain ⟨_, _, _, Hcross, _, _, _, _, _, hHcross, _⟩ :=
    log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  obtain ⟨C, c, γerr, hC, hc, hγerr, herr⟩ := cubeError_moment_le d hd cstar hcstar κ hκ
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γσ, hγσ, hratio⟩ := hdiff cstar hcstar.1
  obtain ⟨K, hK, hdeep⟩ := energy_deep_bound d hd
  refine ⟨max Hosc Hcross, le_trans hHcross (le_max_right _ _), ?_⟩
  intro q hq
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨γosc, hγosc, hosc⟩ := hosc (4 * q) (by linarith only [hq])
  let γsmall := min c 1 / (8 * q)
  let γq := min γosc (min γσ (min γerr γsmall))
  have hsmall : 0 < γsmall := div_pos (lt_min hc one_pos) (by positivity)
  refine ⟨γq, lt_min hγosc (lt_min hγσ.1 (lt_min hγerr hsmall)), ?_⟩
  intro T
  obtain ⟨CM, hCM⟩ := hosc T
  let B := ((3 : ℝ) ^ (6 : ℤ)) ^ d
  let ES := (3 : ℝ) ^ (2 * q) * (1 + C ^ (2 * q))
  let ED := (2 : ℝ) ^ (8 * q) * (1 + C ^ (8 * q))
  refine ⟨max (B ^ q * ES) (K ^ q * (ED + max 0 CM)), ?_⟩
  intro R hR γ hγ hγq hh M hM hRot e he n m hm hρ hT
  let := neZero_of_model M
  have hγosc' := hγq.trans (min_le_left _ _)
  have hγσ' := hγq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ' := hγq.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγsmall' : γ ≤ γsmall :=
    hγq.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrγ := (le_div_iff₀ (show 0 < 8 * q by positivity)).mp hγsmall'
  have hblock : Hosc * (1 + R) ≤ blockLength κ γ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hR])).trans hh
  let I := cellIndex d n (m - 2)
  let : Fintype I := (finite_cellIndex d n (m - 2)).fintype
  let : Nonempty I := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  let Y (y : I) (ω : ℤ → ShellField d) :=
    vecDot e (matVecMul (energyTensor M m (cube (latticePt n (y : Fin d → ℤ)) n) ω) e)
  let E (x : Vec d) (l : ℤ) := cubeError M m x l (1 / 32)
  have hE (x : Vec d) (l : ℤ) : Measurable (E x l) :=
    Root.measurable_rootAdjustedError M.nu_pos (R := 1) (one_mem _) x l m
      (by norm_num) (Annealed.sigmaBar M l).2
  have hE₀ (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d) : 0 ≤ E x l ω :=
    homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hErr (x : Vec d) {l : ℤ} (hl : l ≤ m) {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 8 * q) :
      eLpNorm (E x l) (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal C := by
    have hmul := (mul_le_mul_of_nonneg_right hr' hγ.le).trans (mul_comm γ (8 * q) ▸ hrγ)
    have hrc : r ≤ c / γ := (le_div_iff₀ hγ).mpr (hmul.trans (min_le_left _ _))
    refine (herr γ hγ hγ' M hM hRot m x l hl r hr hrc).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right (zero_le_one.trans hC) (Real.sqrt_le_one.mpr
      (hmul.trans (min_le_right _ _)))
  change (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ Y y ω ^ q) ∂M.P.toMeasure) ≤ _
  by_cases hmdeep : n + 6 ≤ m
  swap
  · have hB : 0 ≤ B := by dsimp [B]; positivity
    let V (ω : ℤ → ShellField d) := (1 + 2 * E 0 m ω) ^ (2 * q)
    have hV (ω : ℤ → ShellField d) : 0 ≤ V ω :=
      Real.rpow_nonneg (by linarith only [hE₀ 0 m ω]) _
    have hAV := osc_lintegral_cellAvg_le M.P.toMeasure I
      (f := fun _ ↦ V)
      (fun _ ↦ (Real.continuous_rpow_const (by positivity)).measurable.comp
        ((measurable_const.mul (hE 0 m)).const_add 1))
      (fun _ ↦ hV) (fun _ ↦ energy_shifted_moment (hE 0 m) (hE₀ 0 m)
        (by positivity) (by norm_num) (zero_le_one.trans hC)
        (hErr 0 le_rfl (by linarith only [hq]) (by linarith only [hq])))
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (B ^ q * cellAvg I (fun _ ↦ V ω)) ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
        simp only [cellAvg, finsum_eq_sum_of_fintype, ← mul_div_assoc, Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
        obtain ⟨hY, hb⟩ := energy_shallow_bound hd M e he hm (by omega) y.2 ω
        have h : Y y ω ^ q ≤ (B * (1 + 2 * E 0 m ω) ^ 2) ^ q :=
          Real.rpow_le_rpow hY hb hq₀.le
        have hv : ((1 + 2 * E 0 m ω) ^ (2 : ℕ)) ^ q = V ω := by
          symm
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul
            (by linarith only [hE₀ 0 m ω] : 0 ≤ 1 + 2 * E 0 m ω) 2 q
        rwa [Real.mul_rpow hB (sq_nonneg _), hv] at h
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB _)]
        simp only [ENNReal.ofReal_mul (Real.rpow_nonneg hB _)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (by simpa only [ES, show (1 : ℝ) + 2 = 3 by norm_num] using hAV)
  have hs : sigmaBar M (n + 3) ≤ 2 * sigmaBar M m := by
    have h := ((hratio γ M hM).2 hγσ' (n + 3) m (by omega)).1
    change 1 / 2 * sigmaBar M (n + 3) ≤ sigmaBar M m at h
    linarith only [h]
  let X (y : I) (ω : ℤ → ShellField d) := 1 + E (latticePt n y) (n + 3) ω
  let O (y : I) (ω : ℤ → ShellField d) := chainOscillation M m e n y (n + 3) ω
  let A (ω : ℤ → ShellField d) := cellAvg I fun y ↦ X y ω ^ (8 * q)
  let F (ω : ℤ → ShellField d) := cellAvg I fun y ↦ O y ω ^ (4 * q)
  have hX (y : I) (ω : ℤ → ShellField d) : 0 ≤ X y ω := by
    dsimp [X]
    linarith only [hE₀ (latticePt n y) (n + 3) ω]
  have hO (y : I) (ω : ℤ → ShellField d) : 0 ≤ O y ω := by
    unfold O chainOscillation cubeOscillation
    exact mul_nonneg (by positivity) (normalizedL2On_nonneg ..)
  have hA (ω) : 0 ≤ A ω := by
    simp only [A, cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hX y ω) _) (Nat.cast_nonneg _)
  have hF (ω) : 0 ≤ F ω := by
    simp only [F, cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hO y ω) _) (Nat.cast_nonneg _)
  have hmX (y : I) : Measurable (fun ω ↦ X y ω ^ (8 * q)) :=
    (Real.continuous_rpow_const (by positivity)).measurable.comp
      ((hE (latticePt n y) (n + 3)).const_add 1)
  have hmA : Measurable (fun ω ↦ ENNReal.ofReal (A ω)) := by
    simp only [A, cellAvg, finsum_eq_sum_of_fintype]
    exact ((Finset.measurable_sum _ fun y _ ↦ hmX y).div_const _).ennreal_ofReal
  have hEA : (∫⁻ ω, ENNReal.ofReal (A ω) ∂M.P.toMeasure) ≤ ENNReal.ofReal ED := by
    refine osc_lintegral_cellAvg_le M.P.toMeasure I hmX
      (fun y ω ↦ Real.rpow_nonneg (hX y ω) _) (fun y ↦ ?_)
    simpa only [one_mul, one_add_one_eq_two] using energy_shifted_moment
      (hE (latticePt n y) (n + 3)) (hE₀ (latticePt n y) (n + 3))
      (by positivity : 0 < 8 * q) zero_le_one (zero_le_one.trans hC)
      (hErr (latticePt n y) (by omega : n + 3 ≤ m) (by linarith only [hq]) le_rfl)
  have hEF : (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) ≤ ENNReal.ofReal (max 0 CM) :=
    (hCM R hR γ hγ hγosc' hblock M hM hRot e he n m hmdeep hρ hT).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (K ^ q * (A ω + F ω)) ∂M.P.toMeasure := by
      refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      simp only [A, F, cellAvg, finsum_eq_sum_of_fintype, ← add_div, ← Finset.sum_add_distrib,
        ← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
      obtain ⟨hY, hb⟩ := hdeep M e n m hmdeep hs y y.2 ω
      change Y y ω ≤ K * (X y ω ^ 4 * O y ω ^ 2) at hb
      refine (Real.rpow_le_rpow hY hb hq₀.le).trans ?_
      rw [Real.mul_rpow hK (mul_nonneg (pow_nonneg (hX y ω) _) (sq_nonneg _)),
        Real.mul_rpow (pow_nonneg (hX y ω) _) (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK _)
      have hx := (Real.rpow_natCast_mul (hX y ω) 4 q).symm
      have ho := (Real.rpow_natCast_mul (hO y ω) 2 q).symm
      simp only [Nat.cast_ofNat] at hx ho
      have hxs : X y ω ^ (8 * q) = (X y ω ^ (4 * q)) ^ (2 : ℕ) := by
        rw [show 8 * q = (4 * q) * 2 by ring, Real.rpow_mul (hX y ω), Real.rpow_two]
      have hos : O y ω ^ (4 * q) = (O y ω ^ (2 * q)) ^ (2 : ℕ) := by
        rw [show 4 * q = (2 * q) * 2 by ring, Real.rpow_mul (hO y ω), Real.rpow_two]
      rw [hx, ho, hxs, hos]
      nlinarith only [sq_nonneg (X y ω ^ (4 * q) - O y ω ^ (2 * q)),
        mul_nonneg (Real.rpow_nonneg (hX y ω) (4 * q)) (Real.rpow_nonneg (hO y ω) (2 * q))]
    _ ≤ _ := by
      have hED : 0 ≤ ED := by dsimp [ED]; positivity
      have hKq := Real.rpow_nonneg hK q
      simp only [ENNReal.ofReal_mul hKq, ENNReal.ofReal_add (hA _) (hF _),
        ENNReal.ofReal_add hED (le_max_left _ _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmA]
      exact mul_le_mul' le_rfl (add_le_add hEA hEF)

end

end IntermittentField.Provider
