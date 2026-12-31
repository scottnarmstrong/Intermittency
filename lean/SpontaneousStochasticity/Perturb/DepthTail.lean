module

public import SpontaneousStochasticity.Perturb.Depth
public import SpontaneousStochasticity.Frozen.Defs.OmegaReg
import SpontaneousStochasticity.Provider.OmegaRegProperties
public import SpontaneousStochasticity.Interfaces.Common
import all SpontaneousStochasticity.Depth.Domination
import SpontaneousStochasticity.Depth.Sublevel
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The common event and the aggregate depth tail -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set CutoffRegularity Filter
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private noncomputable def perturbTailPrefactor (d : ℕ) (Creg : ℝ) : ℝ :=
  (3 : ℝ) ^ (d * 4) * Creg * Real.exp (Creg ^ 2)

private theorem perturb_depth_tail_exponent {Creg : ℝ} (hC : 0 < Creg)
    (hg : 0 < gamma) (t : ℝ) :
    -((1 - (1 - Creg * Real.sqrt gamma)) ^ 2 * (t - Creg)) / (Creg * gamma) =
      -Creg * (t - Creg) := by
  rw [show 1 - (1 - Creg * Real.sqrt gamma) = Creg * Real.sqrt gamma by ring,
    mul_pow, Real.sq_sqrt hg.le]
  field_simp

private theorem perturb_level_tail_arithmetic {Creg : ℝ} (hC : 0 < Creg)
    (k l : ℕ) :
    (3 : ℝ) ^ (d * (l + 4)) *
        (Creg * Real.exp (-Creg * ((k : ℝ) + (perturbDepthSlope d Creg : ℝ) * (l : ℝ) - Creg))) ≤
      perturbTailPrefactor d Creg * Real.exp (-Creg * (k : ℝ)) * (2⁻¹ : ℝ) ^ l := by
  have hc := perturbDepthSlope_mul_ge (d := d) hC
  have hcl := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) l)
  have hpow : (3 : ℝ) ^ (d * l) = Real.exp ((d : ℝ) * (l : ℝ) * Real.log 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    push_cast
    ring_nf
  have hx : Real.exp (-Real.log 3 * (l : ℝ)) = (3⁻¹ : ℝ) ^ l := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have he : (d : ℝ) * (l : ℝ) * Real.log 3 +
        -Creg * ((k : ℝ) + (perturbDepthSlope d Creg : ℝ) * (l : ℝ) - Creg) ≤
      Creg ^ 2 + (-Creg * (k : ℝ)) + (-Real.log 3 * (l : ℝ)) := by
    nlinarith only [hcl]
  rw [Nat.mul_add, pow_add, hpow]
  calc
    _ = ((3 : ℝ) ^ (d * 4) * Creg) * Real.exp
        ((d : ℝ) * (l : ℝ) * Real.log 3 +
          -Creg * ((k : ℝ) + (perturbDepthSlope d Creg : ℝ) * (l : ℝ) - Creg)) := by
      rw [Real.exp_add]
      ring
    _ ≤ ((3 : ℝ) ^ (d * 4) * Creg) * Real.exp
        (Creg ^ 2 + (-Creg * (k : ℝ)) + (-Real.log 3 * (l : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = perturbTailPrefactor d Creg * Real.exp (-Creg * (k : ℝ)) * (3⁻¹ : ℝ) ^ l := by
      rw [Real.exp_add, Real.exp_add, hx, perturbTailPrefactor, mul_assoc ((3 : ℝ) ^ (d * 4)), 
        ← mul_assoc Creg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) l)
      (by unfold perturbTailPrefactor; positivity)

private theorem measure_perturbDepth_ge (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) {Creg : ℝ} (hC : 0 < Creg) {m : ℤ}
    (htail : ∀ l : ℕ, ∀ v : {v // v ∈ perturbGrid d m l}, ∀ k : ℕ,
      P.toMeasure {ω | (k : ℕ∞) ≤
        localCutoffDepth hP nu (1 - Creg * Real.sqrt gamma) Creg (m - (l : ℤ)) m
          (triadicLatticePoint (m - (l : ℤ) - 2) v.1) ω} ≤
        ENNReal.ofReal (Creg * Real.exp (-Creg * ((k : ℝ) - Creg)))) (k : ℕ) :
    P.toMeasure {ω | (k : ℕ∞) ≤ perturbDepth hP nu Creg m ω} ≤
      ENNReal.ofReal (max 1 (2 * perturbTailPrefactor d Creg) * Real.exp (-Creg * (k : ℝ))) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr (le_max_left _ _))
  | succ k =>
    rw [perturbDepth_tail_event_succ]
    let B := perturbTailPrefactor d Creg * Real.exp (-Creg * ((k + 1 : ℕ) : ℝ))
    have hB : 0 ≤ B := by dsimp [B, perturbTailPrefactor]; positivity
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum
      (g := fun l : ℕ => ENNReal.ofReal (B * (2⁻¹ : ℝ) ^ l)) fun l => ?_).trans ?_)
    · refine (measure_iUnion_fintype_le P.toMeasure _).trans ?_
      let t := Creg * Real.exp (-Creg * (((k + 1 + perturbDepthSlope d Creg * l : ℕ) : ℝ) - Creg))
      have ht : 0 ≤ t := by dsimp [t]; positivity
      refine (Finset.sum_le_sum fun v _ => htail l v _).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
        perturbGrid_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      simpa only [B, t, Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_assoc,
        ← mul_assoc] using perturb_level_tail_arithmetic (d := d) hC (k + 1) l
    · change ∑' l : ℕ, ENNReal.ofReal (B * (2⁻¹ : ℝ) ^ l) ≤ _
      simp_rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_pow (by norm_num : 0 ≤ (2⁻¹ : ℝ))]
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
      norm_num only [ENNReal.ofReal_ofNat]
      rw [ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal (by
        dsimp [B]
        rw [mul_comm _ 2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

private theorem ae_perturb_depth_finite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℕ∞} {C Creg : ℝ} (hCreg : 0 < Creg)
    (htail : ∀ k : ℕ, μ {ω | (k : ℕ∞) ≤ Y ω} ≤
      ENNReal.ofReal (C * Real.exp (-Creg * (k : ℝ)))) :
    ∀ᵐ ω ∂μ, Y ω < ⊤ := by
  rw [ae_iff]
  simp only [lt_top_iff_ne_top, not_not]
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (C * Real.exp (-Creg * (k : ℝ))))
      atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hCreg))
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.const_mul C)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k => ?_) zero_le
  refine (measure_mono ?_).trans (htail k)
  intro ω hω
  change Y ω = ⊤ at hω
  simp only [mem_ofPred_eq, hω, le_top]

private theorem perturb_exp_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℕ∞} (hY : Measurable Y) {a c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (ha : a ≤ c / 2)
    (htail : ∀ k : ℕ, μ {ω | (k : ℕ∞) ≤ Y ω} ≤
      ENNReal.ofReal (K * Real.exp (-c * (k : ℝ)))) :
    Integrable (fun ω => Real.exp (a * ((Y ω).toNat : ℝ))) μ ∧
      (∫ ω, Real.exp (a * ((Y ω).toNat : ℝ)) ∂μ) ≤ K * (1 - Real.exp (-c / 2))⁻¹ := by
  let E (k : ℕ) := {ω | (k : ℕ∞) ≤ Y ω}
  let f (k : ℕ) := (E k).indicator (fun _ => ENNReal.ofReal (Real.exp (a * (k : ℝ))))
  have hE (k : ℕ) : MeasurableSet (E k) :=
    hY ((Set.to_countable (Ici (k : ℕ∞))).measurableSet)
  have hf (k : ℕ) : Measurable (f k) := measurable_const.indicator (hE k)
  have hdom (ω : Ω) : ENNReal.ofReal (Real.exp (a * ((Y ω).toNat : ℝ))) ≤ ∑' n, f n ω := by
    have hm : ω ∈ E (Y ω).toNat := by
      change ((Y ω).toNat : ℕ∞) ≤ Y ω
      exact ENat.natCast_toNat_le_self _
    calc
      _ = f (Y ω).toNat ω := (indicator_of_mem hm _).symm
      _ ≤ _ := ENNReal.le_tsum (f := fun n => f n ω) (Y ω).toNat
  let r := Real.exp (-c / 2)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc])
  have hr₀ : 0 ≤ r := Real.exp_nonneg _
  have hsum : (∫⁻ ω, ENNReal.ofReal (Real.exp (a * ((Y ω).toNat : ℝ))) ∂μ) ≤
      ENNReal.ofReal (K * (1 - r)⁻¹) := by
    refine (lintegral_mono hdom).trans ?_
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    calc
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (K * r ^ n) := by
        apply ENNReal.tsum_le_tsum
        intro n
        change (∫⁻ ω, (E n).indicator (fun _ => ENNReal.ofReal (Real.exp (a * (n : ℝ)))) ω ∂μ) ≤ _
        rw [lintegral_indicator_const (hE n)]
        refine (mul_le_mul_right (htail n) _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_left_comm, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK)
        change Real.exp (a * (n : ℝ) + -c * (n : ℝ)) ≤ Real.exp (-c / 2) ^ n
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hn := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) n)
        linarith only [hn]
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow hr₀]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr₀,
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr)]
  have hn : 0 ≤ᵐ[μ] fun ω => Real.exp (a * ((Y ω).toNat : ℝ)) :=
    Eventually.of_forall fun _ => Real.exp_nonneg _
  have hmeas : Measurable (fun ω => Real.exp (a * ((Y ω).toNat : ℝ))) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((Measurable.of_discrete
        (f := fun n : ℕ∞ => (n.toNat : ℝ))).comp hY)))
  have hint : Integrable (fun ω => Real.exp (a * ((Y ω).toNat : ℝ))) μ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (hsum.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK
    (inv_nonneg.mpr (sub_nonneg.mpr hr.le)))).mp hsum

private theorem perturb_moment_exponent {Creg p : ℝ} (hC : 0 ≤ Creg)
    (hp : 1 ≤ p) (hγ : gamma ≤ (4 * p)⁻¹ ^ (2 : ℕ)) :
    p * (Creg * Real.sqrt gamma) * Real.log 3 ≤ Creg / 2 := by
  have hp₀ : 0 < 4 * p := by linarith only [hp]
  have hs := Real.sqrt_le_sqrt hγ
  rw [Real.sqrt_sq (inv_nonneg.mpr hp₀.le)] at hs
  have hs' := (le_div_iff₀ hp₀).1 (by simpa only [one_div] using hs : Real.sqrt gamma ≤ 1 / (4 * p))
  have hplog : p * Real.sqrt gamma ≤ (1 : ℝ) / 4 := by linarith only [hs']
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  calc
    _ = Creg * ((p * Real.sqrt gamma) * Real.log 3) := by ring
    _ ≤ Creg * ((1 / 4 : ℝ) * 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hplog (by norm_num at hl ⊢; exact hl)
          (Real.log_nonneg (by norm_num)) (by norm_num)) hC
    _ = _ := by ring

/-- Aggregate depth tail and exponential moments at fixed viscosity. One
full-measure event bounds every grid depth, before either sign or weak
solution is chosen. -/
theorem perturb_depth_tail (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      1 ≤ C ∧ Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      Creg * Real.sqrt gamma0 * (perturbDepthSlope d Creg : ℝ) ≤ 1 / 4 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
        ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
          let β := Creg * Real.sqrt gamma
          let Y := perturbDepth hP nu Creg m
          @Measurable (ShellSequence d) ℕ∞ (Shell.lowerSigma m (openCube 0 (3 ^ (m + 3)))) _ Y ∧
          (∀ k : ℕ, P.toMeasure {ω | (k : ℕ∞) ≤ Y ω} ≤
            ENNReal.ofReal (C * Real.exp (-Creg * (k : ℝ)))) ∧
          (∀ p : ℝ, 1 ≤ p → gamma ≤ (4 * p)⁻¹ ^ (2 : ℕ) →
            let f := fun ω => (3 : ℝ) ^ (p * β * ((Y ω).toNat : ℝ))
            Integrable f P.toMeasure ∧ (∫ ω, f ω ∂P.toMeasure) ^ (1 / p) ≤ C) ∧
          (∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d gamma ∧ Y ω < ⊤ ∧
            ∀ l : ℕ, ∀ v ∈ perturbGrid d m l,
              localCutoffDepth hP nu (1 - β) Creg (m - (l : ℤ)) m
                (triadicLatticePoint (m - (l : ℤ) - 2) v) ω ≤
                  (((Y ω).toNat + perturbDepthSlope d Creg * l : ℕ) : ℕ∞)) := by
  obtain ⟨kC, C1, g₀, _, _, hCr, hg₀, hg₀cap, hβcap, hreg⟩ := hreg
  have hC : 0 < Creg := zero_lt_one.trans_le hCr
  let K := max 1 (2 * perturbTailPrefactor d Creg)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  let C := max K (K * (1 - Real.exp (-Creg / 2))⁻¹)
  have hC₁ : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  let M := (perturbDepthSlope d Creg : ℝ)
  let R := (4 * (Creg * (M + 1)))⁻¹
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hR : 0 < R := by dsimp [R]; positivity
  let g := min g₀ (R ^ (2 : ℕ))
  have hg : 0 < g := lt_min hg₀ (sq_pos_of_pos hR)
  have hcap : Creg * Real.sqrt g * M ≤ 1 / 4 := by
    have hs := Real.sqrt_le_sqrt (min_le_right g₀ (R ^ (2 : ℕ)))
    rw [Real.sqrt_sq hR.le] at hs
    calc
      _ ≤ Creg * R * (M + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le) (by linarith only)
          hM (mul_nonneg hC.le hR.le)
      _ = _ := by dsimp [R]; field_simp
  have hβg : Creg * Real.sqrt g ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left g₀ _))
    hC.le).trans hβcap
  refine ⟨g, C, hg, (min_le_left _ _).trans hg₀cap, hC₁, hβg, hcap, ?_⟩
  intro gamma P hP hγ m nu β Y
  have hγpos : 0 < gamma := by
    obtain ⟨hprefix, _, _, _, _, _⟩ := hP
    exact hprefix.gamma_pos
  have hγ₀ : gamma ≤ g₀ := hγ.trans (min_le_left _ _)
  have hβ : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ₀) hC.le).trans hβcap
  have hα : 0 < 1 - β := by linarith only [hβ]
  have hloc := measurable_perturbDepth hP nu hC.le hα m
  have hY := hloc.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have ht := measure_perturbDepth_ge hP nu hC (m := m) (fun l v k => by
    let j := m - (l : ℤ)
    let y := triadicLatticePoint (j - 2) v.1
    let X := literalCutoffDepth hP nu C1 (1 - β) kC j y
    have hjm : j ≤ m := sub_le_self _ (Int.natCast_nonneg l)
    obtain ⟨_, _, _, _, htail, htest⟩ := hreg hP hγ₀ j y nu (1 - β) hα le_rfl
    have hα₁ : 1 - β ≤ 1 := sub_le_self _ (mul_nonneg hC.le (Real.sqrt_nonneg _))
    have hdom : ∀ᵐ ω ∂P.toMeasure,
        localCutoffDepth hP nu (1 - β) Creg j m y ω ≤ (X ω : ℕ∞) := by
      filter_upwards [htest] with ω hω
      obtain ⟨_, hω, htest⟩ := hω
      have hX : 0 < X ω := by
        classical
        unfold X literalCutoffDepth
        dsimp only
        split <;> omega
      refine Depth.localCutoffDepth_le_of_global_tests hP nu hα₁ hC.le
        j m y hγpos ⟨ω, hω⟩ (X ω) hX ?_
      intro Q V s sign g hg u hu
      exact htest sign (some m) (fun n hn => by
        have hn' : n = m := Option.some.inj (Option.mem_def.mp hn).symm
        exact hn' ▸ hjm) g hg u hu V (Or.inl rfl)
    have h := Depth.localCutoffDepth_tail_of_ae_le hP nu (1 - β) Creg j m y X hdom htail k
    rw [perturb_depth_tail_exponent hC hγpos] at h
    exact h)
  refine ⟨hloc, fun k => (ht k).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))), ?_, ?_⟩
  · intro p hp hγp f
    have he (ω : ShellSequence d) : f ω =
        Real.exp ((p * β * Real.log 3) * ((Y ω).toNat : ℝ)) := by
      dsimp [f]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      ring_nf
    have ⟨hi, hb⟩ := perturb_exp_moment hY hC hK
      (perturb_moment_exponent hC.le hp hγp) ht
    rw [show f = fun ω => Real.exp ((p * β * Real.log 3) * ((Y ω).toNat : ℝ)) from funext he]
    refine ⟨hi, ?_⟩
    have hbound : (∫ ω, Real.exp ((p * β * Real.log 3) * ((Y ω).toNat : ℝ)) ∂P.toMeasure) ≤ C :=
      hb.trans (le_max_right _ _)
    refine (Real.rpow_le_rpow (integral_nonneg (fun _ => Real.exp_nonneg _))
      hbound (by positivity)).trans ?_
    have hpow : 1 / p ≤ 1 :=
      (div_le_iff₀ (zero_lt_one.trans_le hp)).2 (by simpa only [one_mul] using hp)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC₁ hpow
  · obtain ⟨hmeas, hfull, _⟩ := Provider.omegaReg_properties P hP
    filter_upwards [(mem_ae_iff_prob_eq_one hmeas).2 hfull, ae_perturb_depth_finite hC ht]
      with ω hω hfin
    refine ⟨hω, hfin, fun l v hv => ?_⟩
    have h := localCutoffDepth_le_perturbDepth hP nu Creg m ω hv
    rwa [Nat.cast_add, ENat.natCast_toNat_eq_self.mpr (ne_of_lt hfin)]

end SpontaneousStochasticity.Perturb
