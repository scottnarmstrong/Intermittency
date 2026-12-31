module

public import SpontaneousStochasticity.Interfaces.Tight
public import SpontaneousStochasticity.Classical.Tightness
import SpontaneousStochasticity.Tight.CompactContainment
import SpontaneousStochasticity.Tight.SmallModulus
import SpontaneousStochasticity.Tight.LargeModulus

/-! # The uniform path modulus and Appendix A tightness on the common event -/

public section

namespace SpontaneousStochasticity.Tight

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Tight
open scoped ENNReal NNReal Topology

private theorem tight_exists_small_grid {d : ℕ} (R : ℤ) {eta : ℝ} (heta : 0 < eta) :
    ∃ m : ℤ, m ≤ R ∧ Real.sqrt d * (3 : ℝ) ^ m < eta := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (3 : ℝ)⁻¹) (by norm_num : (3 : ℝ)⁻¹ < 1)).const_mul
      (Real.sqrt d * (3 : ℝ) ^ R))
  rw [mul_zero] at h
  obtain ⟨k, hk⟩ := (h.eventually_lt_const heta).exists
  refine ⟨R - (k : ℤ), by omega, ?_⟩
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, ← mul_assoc, ← inv_pow]
  exact hk

/-- The probability of a large modulus tends to zero uniformly over both
signs, all viscosities at most one, and starts in a fixed compact set. -/
theorem tight_compact_modulus {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {c : ℝ} (hc : 0 < c)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d)) (cc : Set (ShellSequence d))
    (hA : ∀ (m n : ℤ), (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaTight cc A)
    (K : Set (Vec d)) (hK : IsCompact K) (T : ℝ≥0) (hT : 0 < T)
    {eta ε : ℝ} (heta : 0 < eta) (hε : 0 < ε) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ →
      ∀ (negative : Bool) (x : Vec d), x ∈ K → ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ 1 →
        let sample := if negative then Gauge.negateOmegaReg j else j
        (Viscous.livePathLawFor hd hg sample nu x).toMeasure
          {w | eta < SpontaneousStochasticity.Classical.pathModulus w T δ} <
            ENNReal.ofReal (2 * ε) := by
  obtain ⟨R, hR⟩ := tight_compact_containment hd hg P hc A cc
    (fun m hm => hA m 0 (by omega) 0 (fun _ => ⟨0, by simp⟩)) j hj K hK T hT hε
  obtain ⟨m, hmR, hm⟩ := tight_exists_small_grid (d := d) (R.val : ℤ) heta
  have hstay (negative : Bool) (x : Vec d) (hx : x ∈ K) (nu : {r : ℝ // 0 < r})
      (hnu : nu.1 ≤ 1) := (hR negative x hx nu hnu).le
  obtain ⟨δs, ν₀, hδs, hν₀, hs⟩ :=
    tight_small_viscosity_modulus hd hg P hc A cc hA j hj K m R hmR T hm hε hstay
  obtain ⟨δl, hδl, hl⟩ :=
    tight_large_viscosity_modulus hd hg j K m R hmR T hm hε hν₀ hstay
  refine ⟨min δs δl, lt_min hδs hδl, ?_⟩
  intro δ hδ hδ₀ negative x hx nu hnu
  rcases le_total nu.1 ν₀ with h | h
  · exact hs δ (hδ₀.trans (min_le_left _ _)) negative x hx nu hnu h
  · exact hl δ hδ (hδ₀.trans (min_le_right _ _)) negative x hx nu hnu h

/-- The probability in the compact-start modulus estimate of §7.4,
with the supremum taken before the right-hand limit in the time step. -/
theorem tight_compact_modulus_limsup {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {c : ℝ} (hc : 0 < c)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d)) (cc : Set (ShellSequence d))
    (hA : ∀ (m n : ℤ), (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaTight cc A) (negative : Bool)
    (K : Set (Vec d)) (hK : IsCompact K) (T : ℝ≥0) (hT : 0 < T)
    {eta ε : ℝ} (heta : 0 < eta) (hε : 0 < ε) :
    let sample := if negative then Gauge.negateOmegaReg j else j
    limsup (fun δ : ℝ≥0 =>
      ⨆ (nu : {r : ℝ // 0 < r}) (_ : nu.1 ≤ 1) (x : Vec d) (_ : x ∈ K),
        (Viscous.livePathLawFor hd hg sample nu x).toMeasure
          {w | eta < SpontaneousStochasticity.Classical.pathModulus w T δ})
      (𝓝[>] 0) ≤ ENNReal.ofReal (2 * ε) := by
  intro sample
  obtain ⟨δ₀, hδ₀, hmod⟩ := tight_compact_modulus hd hg P hc A cc hA j hj K hK T hT heta hε
  apply limsup_le_of_le isCobounded_le_of_bot
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  exact iSup_le fun nu => iSup_le fun hnu => iSup_le fun x => iSup_le fun hx =>
    (hmod δ hδ.1 hδ.2.le negative x hx nu hnu).le

/-- The pointwise assertion of Proposition 2.6(ii) on the named common event. -/
theorem tightness_on_omega_tight : tightnessOnOmegaTightStmt := by
  intro d hd gamma hg P cc _ c hc A hA j hj negative K hK
  let sample := if negative then Gauge.negateOmegaReg j else j
  let S := {μ | ∃ (nu : {r : ℝ // 0 < r}), nu.1 ≤ 1 ∧
    ∃ x ∈ K, μ = (Viscous.livePathLawFor hd hg sample nu x).toMeasure}
  change IsTightMeasureSet S
  apply SpontaneousStochasticity.Classical.tightness_criterion K hK S
  · rintro μ ⟨nu, _, x, _, rfl⟩
    infer_instance
  · rintro μ ⟨nu, _, x, hx, rfl⟩
    obtain ⟨_, hM⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hg sample nu).1
    apply le_antisymm prob_le_one
    rw [← hM.2.2.1 x]
    exact measure_mono fun w (hw : w 0 = x) => show w 0 ∈ K by rwa [hw]
  · intro T hT eta heta
    apply tendsto_order.2
    refine ⟨fun a ha => (not_lt_of_ge zero_le ha).elim, ?_⟩
    intro b hb
    obtain ⟨a, ha, hab⟩ := exists_between hb
    have afin : a ≠ ⊤ := ne_top_of_lt hab
    have hε : 0 < a.toReal / 2 := half_pos (ENNReal.toReal_pos ha.ne' afin)
    obtain ⟨δ₀, hδ₀, hmod⟩ :=
      tight_compact_modulus hd hg P hc A cc hA j hj K hK T hT heta hε
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    have hδ' : δ ∈ Ioo (0 : ℝ≥0) δ₀ := hδ
    refine lt_of_le_of_lt (iSup_le fun μ => iSup_le fun hμ => ?_) hab
    obtain ⟨nu, hnu, x, hx, rfl⟩ := hμ
    have h := (hmod δ hδ'.1 hδ'.2.le negative x hx nu hnu).le
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_toReal afin] at h
    exact h

end SpontaneousStochasticity.Tight
