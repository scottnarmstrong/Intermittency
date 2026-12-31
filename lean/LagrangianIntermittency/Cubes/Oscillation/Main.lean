module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
import IntermittentField.Dissipation.Moments.Osc.Weights
import IntermittentField.Dissipation.Moments.Osc.Directional
import IntermittentField.Dissipation.Moments.Osc.Products
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import LagrangianIntermittency.Cubes.Oscillation.Arith
import LagrangianIntermittency.Cubes.Oscillation.Assemble
import LagrangianIntermittency.Cubes.Oscillation.CellMoment
import LagrangianIntermittency.Cubes.Oscillation.Chain
import LagrangianIntermittency.Cubes.Oscillation.Count
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Cubes.Oscillation.Height

/-! # Oscillation moments of growing order (Proposition 4.3, Steps 1–3)

The moment bound of `chainOscillation_moment_growing_le`, without the measurability clause. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

/-- Proposition 4.3, `e.osc`, the moment bound. -/
theorem liosc_moment (d : ℕ) (hd : 2 ≤ d) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 →
    ∃ cx γx C Hx : ℝ, 0 < cx ∧ cx ≤ 1 ∧ 0 < γx ∧ 1 ≤ C ∧ 1 ≤ Hx ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γx → Hx * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + kb + 6 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ j : ℤ, n + 3 ≤ j → j ≤ m - kb - 3 →
    ∀ r : ℝ, 2 ≤ r → r ≤ cx * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          chainOscillation M m ξ n y j ω ^ r) ∂M.P.toMeasure) ^ (1 / r) ≤
        ENNReal.ofReal (C * Real.exp (growthExponent d r / r *
          (height M.nu γ cstar m (j - 2) + C / blockLength κ γ *
            heightError R (height M.nu γ cstar m (j - 2))))) := by
  obtain ⟨kb, Kb, ε, hkb, hKb, hε, hε1, hchain⟩ := liosc_chain d hd
  refine ⟨kb, hkb, fun cstar hcstar κ hκ ↦ ?_⟩
  obtain ⟨γσ, hγσ, hchain⟩ := hchain cstar hcstar κ hκ
  obtain ⟨c, γhat, C1, Hstar, hc, hc1, hγhat, hγ256, hC1, hH, hF⟩ :=
    liosc_F_moment d hd cstar hcstar κ hκ
  have hHb : 0 < ((kb + 2 : ℕ) : ℝ) := by positivity
  have hα : 0 < Real.log 2 / ((kb + 2 : ℕ) : ℝ) := div_pos (Real.log_pos (by norm_num)) hHb
  have hβ : 0 < 4 * Real.log (4 * Kb) := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hδ : 0 < Real.log 2 / ((kb + 2 : ℕ) : ℝ) / (4 * Real.log (4 * Kb)) := div_pos hα hβ
  obtain ⟨c₂, γw, hc₂, hγw, hA⟩ := liosc_A_moment d hd cstar hcstar hε hε1 hβ hδ (kb + 2)
  obtain ⟨γh, hγh, -, hblock⟩ := Range.exists_block_length_threshold hκ.1 0
    (a := 1) one_pos 1 (c' := (2 * c₂ / c) ^ 2) (by positivity)
  let α : ℝ := Real.log 2 / ((kb + 2 : ℕ) : ℝ)
  let D := Real.exp (α * (((kb + 2 : ℕ) : ℝ) + 1))
  let L := (1 - Real.exp (-α))⁻¹
  let Top := Real.sqrt d * (3 : ℝ) ^ (kb + 2) * Kb
  let K0 := 3 * (D * L) * (Real.sqrt d * Real.exp (2 * C1 + (1 + C1) * Real.log 3) + Top)
  let Cf := max (max K0 (2 + 2 * C1)) 1
  refine ⟨c / 2, min γhat (min γσ (min γw γh)), Cf, max Hstar 2, by positivity, by linarith,
    lt_min hγhat (lt_min hγσ (lt_min hγw hγh)), le_max_right _ _, (le_max_left _ _).trans' hH, ?_⟩
  intro R hR γ hγ hγx hh M hM hRot ξ hξ n m hnm hρ j hj1 hj2 r hr hrc
  have hγhat' : γ ≤ γhat := hγx.trans (min_le_left _ _)
  have hγσ' : γ ≤ γσ := hγx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγw' : γ ≤ γw :=
    hγx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγh' : γ ≤ γh :=
    hγx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hR1 : (1 : ℝ) ≤ 1 + R := by linarith only [hR]
  have hmax2 : (2 : ℝ) ≤ max Hstar 2 := le_max_right _ _
  have hblock0 : (2 : ℝ) ≤ (blockLength κ γ : ℝ) :=
    calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
      _ ≤ max Hstar 2 * (1 + R) := mul_le_mul hmax2 hR1 zero_le_one (by linarith only [hmax2])
      _ ≤ _ := hh
  have hγblock : γ * (blockLength κ γ : ℝ) ≤ (2 * c₂ / c) ^ 2 := by
    have hhcast : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ :=
      Int.toNat_of_nonneg (by exact_mod_cast (by linarith only [hblock0] : (0 : ℝ) ≤ blockLength κ γ))
    have hcast : ((blockLength κ γ).toNat : ℝ) = (blockLength κ γ : ℝ) := by exact_mod_cast hhcast
    have := (hblock γ hγ hγh' (blockLength κ γ).toNat hhcast).2
    simpa only [Real.rpow_one, hcast] using this
  have hhS : Hstar * (1 + R) ≤ (blockLength κ γ : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hR])) hh
  have hRh : 1 + R ≤ (blockLength κ γ : ℝ) := by
    have := mul_le_mul_of_nonneg_right hH (by linarith only [hR] : (0 : ℝ) ≤ 1 + R)
    linarith only [this, hhS]
  set h : ℝ := (blockLength κ γ : ℝ) with hhdef
  obtain ⟨r', hrr', hr'2, hr'c, hpq, hrh, hp1, hexp⟩ :=
    liosc_orders d hc hc₂ hγ hr hblock0 hγblock hrc
  have hr0 : 0 < r := by linarith only [hr]
  have hp : 0 < r * h := by linarith only [hp1]
  have hq : 0 < r' := by linarith only [hr, hrr']
  have := neZero_of_model M
  let I := cellIndex d n (m - 2)
  have : Fintype I := (finite_cellIndex d n (m - 2)).fintype
  have : Nonempty I := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  let J : ℤ := m - kb - 3
  let H := height M.nu γ cstar m (j - 2)
  let E' := growthExponent d r' / r' * (H + C1 / h * heightError R H)
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hE0 : 0 ≤ E' := by
    have : 0 ≤ growthExponent d r' := by unfold growthExponent; positivity
    have h2 := liosc_heightError_nonneg hR hH0
    positivity
  let Yall := (Real.sqrt d * Real.exp (2 * C1 + (1 + C1) * Real.log 3) + Top) * Real.exp E'
  have hTop : 0 ≤ Top := by positivity
  have hY : 0 ≤ Yall := by positivity
  let w (i : ℤ) := Real.exp (-α * ((i - j : ℤ) : ℝ)) * Real.exp (α * (((kb + 2 : ℕ) : ℝ) + 1))
  let s := Finset.Icc j (J + 1)
  have hw : ∀ i ∈ s, 0 ≤ w i := fun i _ ↦ by positivity
  have hwL : ∑ i ∈ s, w i ≤ L * D := by
    unfold w
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (osc_sum_decay_le hα j (J + 1)) (Real.exp_pos _).le
  have hAm (i : ℤ) (hi : i ∈ s) (y : I) : Measurable (liosc_A M ε (4 * Real.log (4 * Kb))
      (α / (4 * Real.log (4 * Kb))) (kb + 2) n m J j i y) := by
    have hi' := Finset.mem_Icc.mp hi
    have hle : min i J + ((kb + 2 : ℕ) : ℤ) ≤ m := by omega
    exact Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_const.max ((osc_measurable_badCount M (latticePt n y) m j _ hle ε).sub_const _)))
  have hFm (i : ℤ) (hi : i ∈ s) (y : I) : Measurable (liosc_F M ξ n m J Top i y) := by
    have hi' := Finset.mem_Icc.mp hi
    by_cases hiJ : i ≤ J
    · have hk : i - 3 + 2 = i - 1 := by omega
      have := osc_measurable_ancestor_norm M ξ (by omega : n ≤ i - 3) (by omega : i - 3 + 2 ≤ m) y
      unfold liosc_F
      simp only [ite_eq_left hiJ]
      rwa [hk] at this
    · unfold liosc_F
      simp only [ite_eq_right hiJ]
      exact measurable_const
  have hA₀ (i : ℤ) (y : I) (ω : ℤ → ShellField d) :
      0 ≤ liosc_A M ε (4 * Real.log (4 * Kb)) (α / (4 * Real.log (4 * Kb))) (kb + 2) n m J j i y ω :=
    (Real.exp_pos _).le
  have hF₀ (i : ℤ) (y : I) (ω : ℤ → ShellField d) : 0 ≤ liosc_F M ξ n m J Top i y ω := by
    unfold liosc_F
    split_ifs
    · exact Book.Ch02.vecNorm_nonneg _
    · exact hTop
  have hU₀ (y : I) (ω : ℤ → ShellField d) : 0 ≤ chainOscillation M m ξ n y j ω := by
    unfold chainOscillation cubeOscillation normalizedL2On
    positivity
  have hmajor (y : I) (ω : ℤ → ShellField d) : chainOscillation M m ξ n y j ω ≤
      ∑ i ∈ s, w i * (liosc_A M ε (4 * Real.log (4 * Kb)) (α / (4 * Real.log (4 * Kb)))
        (kb + 2) n m J j i y ω * liosc_F M ξ n m J Top i y ω) :=
    hchain γ hγ hγσ' M hM hRot ξ hξ n m hnm y y.2 ω j hj1 hj2 _ _ _ rfl rfl rfl
  have hpc : r * h ≤ c₂ / γ := (le_div_iff₀ hγ).mpr hrh
  have hAmom (i : ℤ) (hi : i ∈ s) :
      (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ liosc_A M ε (4 * Real.log (4 * Kb))
        (α / (4 * Real.log (4 * Kb))) (kb + 2) n m J j i y ω ^ (r * h)) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (3 ^ (r * h)) := by
    have hi' := Finset.mem_Icc.mp hi
    refine osc_lintegral_cellAvg_le M.P.toMeasure I (fun y ↦
      (Real.continuous_rpow_const hp.le).measurable.comp (hAm i hi y))
      (fun y ω ↦ Real.rpow_nonneg (hA₀ i y ω) _) fun y ↦ ?_
    refine (hA γ hγ hγw' M hM hRot n m J j i hi'.1 hj2 (by omega) y (r * h) hp.le hpc).trans ?_
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_one_le (by norm_num) hp1)
  have hFmom (i : ℤ) (hi : i ∈ s) :
      (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ liosc_F M ξ n m J Top i y ω ^ r')
        ∂M.P.toMeasure) ≤ ENNReal.ofReal (Yall ^ r') := by
    have hi' := Finset.mem_Icc.mp hi
    exact hF R hR γ hγ hγhat' hhS M hM hRot ξ hξ n m J j i (by omega) hj2 (by omega) hi'.1 hi'.2
      hρ Top hTop r' (by linarith only [hr, hrr']) hr'c
  have key := liosc_assemble M.P.toMeasure I s (w := w) (L := L * D) hw hwL hAm hFm
    (fun i hi y ω ↦ hA₀ i y ω) (fun i hi y ω ↦ hF₀ i y ω) hU₀ hmajor (by linarith only [hr])
    hp hq hpq (by norm_num : (0 : ℝ) ≤ 3) hY hAmom hFmom
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hBR := liosc_heightError_nonneg hR hH0
  have hE1 : E' ≤ growthExponent d r / r * (H + Cf / h * heightError R H) := by
    refine (hexp H _ C1 (by linarith only [hC1]) hH0 (liosc_le_heightError hR hH0)).trans ?_
    have hA0 : 0 ≤ growthExponent d r / r := by unfold growthExponent; positivity
    have h2 : (2 + 2 * C1) ≤ Cf := (le_max_right _ _).trans (le_max_left _ _)
    gcongr
  have hK : K0 ≤ Cf := (le_max_left _ _).trans (le_max_left _ _)
  calc L * D * (3 * Yall) = K0 * Real.exp E' := by simp only [Yall, K0]; ring
    _ ≤ Cf * Real.exp (growthExponent d r / r * (H + Cf / h * heightError R H)) :=
        mul_le_mul hK (Real.exp_le_exp.mpr hE1) (Real.exp_pos _).le
          (by positivity)

end LagrangianIntermittency
