module

public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import QuenchedIntermittency.Ext.Upd.Mixing.Energy
import QuenchedIntermittency.Ext.Upd.Mixing.LogRates
import QuenchedIntermittency.Frozen.lower_bound_ninth
import QuenchedIntermittency.Common.Rates.LogRateMul

/-! The lower inequality of Theorem 3.14 at a fixed order, using the central ninth. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

private theorem tendsto_logb_ninth_prefactor {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 (c * ((k : ℝ) + 5) ^ C) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have h := (Common.qicommon_tendsto_logb_polyExp hc C 0).comp (tendsto_add_atTop_nat 2)
  have heq : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) + 3 = (k : ℝ) + 5 := by
    intro k
    push_cast
    ring
  simp only [zero_mul, Real.rpow_zero, mul_one] at h
  have hconst : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hmul := h.mul (hconst.const_add 1)
  simp only [add_zero, zero_mul] at hmul
  refine hmul.congr fun k ↦ ?_
  change (Real.logb 3 (c * (((k + 2 : ℕ) : ℝ) + 3) ^ C) / (((k + 2 : ℕ) : ℝ) + 2)) *
    (1 + 2 / ((k : ℝ) + 2)) = _
  rw [heq, Nat.cast_add, Nat.cast_ofNat]
  have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
  have h₄ : (k : ℝ) + 2 + 2 ≠ 0 := by positivity
  field_simp

private theorem lower_rate_from_recurrence {Ω V : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {S : ℕ → ℝ≥0∞} {T : Ω → V → ℕ → ℝ≥0∞} {E : ℕ → Ω → Prop} {c : ℝ} (hc : 0 < c) (C : ℝ)
    (hrec : ∀ m : ℕ → ℕ, Tendsto m atTop atTop → ∀ᵐ ω ∂P, ∃ᶠ j in atTop, E (m j) ω)
    (hcomparison : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, E k ω →
      ∀ ξ : V, ENNReal.ofReal (c * ((k : ℝ) + 5) ^ C) * S k ≤ T ω ξ k) :
    ∀ᵐ ω ∂P, ∀ ξ : V, upperLogRate S ≤ upperLogRate (T ω ξ) := by
  have hR (r : ℚ) (hr : ((r : ℝ) : EReal) < upperLogRate S) :
      ∀ᵐ ω ∂P, ∀ ξ : V, ((r : ℝ) : EReal) ≤ upperLogRate (T ω ξ) := by
    obtain ⟨s, hrs, hs⟩ := EReal.lt_iff_exists_real_btwn.1 hr
    have hrs' : (r : ℝ) < s := EReal.coe_lt_coe_iff.1 hrs
    obtain ⟨m, hm, hS⟩ := extraction_of_frequently_atTop (qmix_frequently_exp_le hs)
    have hmat := hm.tendsto_atTop
    have hpref := qmix_eventually_exp_le_of_logb (b := fun k ↦ c * ((k : ℝ) + 5) ^ C)
      (Eventually.of_forall fun _ ↦ mul_pos hc (Real.rpow_pos_of_pos (by positivity) C))
      (tendsto_logb_ninth_prefactor hc C) (a := (r : ℝ) - s) (sub_neg.2 hrs')
    filter_upwards [hrec m hmat, hcomparison] with ω hω hcmp ξ
    apply qmix_le_upperLogRate_of_frequently_exp_le
    refine hmat.frequently ?_
    refine (hω.and_eventually (hmat.eventually (hcmp.and hpref))).mono ?_
    intro j hj
    obtain ⟨hEj, hcmpj, hbj⟩ := hj
    refine le_trans ?_ (hcmpj hEj ξ)
    refine le_trans ?_ (mul_le_mul' hbj (hS j))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (congrArg Real.exp (by ring)))
  have hAll := ae_all_iff.2 (fun r : {r : ℚ // ((r : ℝ) : EReal) < upperLogRate S} ↦ hR r.1 r.2)
  filter_upwards [hAll] with ω hω ξ
  by_contra! h
  obtain ⟨s, hs, hs'⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨t, ht, ht'⟩ := EReal.lt_iff_exists_real_btwn.1 hs'
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 ht)
  have hrate := hω ⟨r, (EReal.coe_lt_coe_iff.2 hr').trans ht'⟩ ξ
  exact ((hs.trans (EReal.coe_lt_coe_iff.2 hr)).trans_le hrate).false

/-- On a disorder range depending on the molecular ceiling, the annealed upper rate bounds the
quenched upper rate below at each fixed admissible order and every unit direction. -/
theorem qmix_lower_rates (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
      ∃ γL : ℝ, 0 < γL ∧ ∀ (γ : ℝ), 0 < γ → γ ≤ γL →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
        ∀ (e : Vec d), vecNorm e = 1 → ∀ p : ℝ, 2 ≤ p →
          p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
          ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
            upperLogRate (fun k ↦ structureFn M e p (n + 2 + k) n (by omega)) ≤
              upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M p (n + 2 + k) n
                (by omega) ξ ω)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨c, _, Cn, hc, hc1, _, HN⟩ := lower_bound_ninth d hd cstar hcstar κ hκ
  obtain ⟨γE, hγE, HE⟩ := qmix_energy_recurrence d hd cstar hcstar
  refine ⟨c, hc, hc1, ?_⟩
  intro Cmol hCmol
  obtain ⟨γN, cn, hγN, hcn, _, H⟩ := HN Cmol hCmol
  refine ⟨min γE γN, lt_min hγE hγN, ?_⟩
  intro γ hγ hsmall M hM hrot n hmol e he p hp hpmax
  obtain ⟨η, hη, hη1, hrec⟩ := HE γ hγ (hsmall.trans (min_le_left _ _)) M hM hrot
  have hcompare := (H γ hγ (hsmall.trans (min_le_right _ _)) η hη hη1).2
    M hM hrot e he p hp hpmax n hmol
  let V := {ξ : Vec d // vecNorm ξ = 1}
  let E (k : ℕ) (ω : ℤ → ShellField d) := ∀ ξ : Vec d, vecNorm ξ = 1 →
    η ≤ vecDot ξ (matVecMul (energyTensor M (n + 2 + k) (cube 0 (n + 2 + k - 2)) ω) ξ)
  let c₀ := cn ^ p * η ^ (p / 2)
  have hc₀ : 0 < c₀ := mul_pos (Real.rpow_pos_of_pos hcn _) (Real.rpow_pos_of_pos hη _)
  have hrec' (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
      ∀ᵐ ω ∂M.P.toMeasure, ∃ᶠ j in atTop, E (m j) ω := by
    have htop : Tendsto (fun j ↦ n + 2 + (m j : ℤ)) atTop atTop := by
      exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop (R := ℤ) |>.comp hm)
    exact hrec _ htop
  have h := lower_rate_from_recurrence M.P.toMeasure
    (S := fun k ↦ structureFn M e p (n + 2 + k) n (by omega))
    (T := fun ω (ξ : V) k ↦ ENNReal.ofReal (spatialAvg M p (n + 2 + k) n (by omega) ξ.1 ω))
    hc₀ (-(Cn * γ * growthExponent d p)) hrec' ?_
  · filter_upwards [h] with ω hω ξ hξ
    exact hω ⟨ξ, hξ⟩
  · filter_upwards [hcompare] with ω hω
    filter_upwards [(tendsto_add_atTop_nat 2).eventually hω] with k hk hE ξ
    have heq : n + ((k + 2 : ℕ) : ℤ) = n + 2 + k := by omega
    have hnat : ((k + 2 : ℕ) : ℝ) + 3 = (k : ℝ) + 5 := by push_cast; ring
    simp only [heq, hnat] at hk
    exact hk (by omega) ξ.1 ξ.2 (hE ξ.1 ξ.2)

end QuenchedIntermittency
