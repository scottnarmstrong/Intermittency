module

public import AZCondensed.Local.Localized.GridTail
import Algsuperdiff.Section4.Provider.GoodEvents.Translate
import Algsuperdiff.Section4.Support.FluxCorrectedRepresentative
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The common localized-regularity witness

The countable supremum is taken in the extended nonnegative reals. Its
almost-sure finiteness follows from the uniform tail.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

/-- The exponential of the positive excess of the grid sum over its deterministic
linear threshold (the proof of Proposition 5.1). The scales are indexed by `K - 2 - n`. -/
@[expose] noncomputable def localizedWitness (M : ABKModel d) (z : Vec d) (K : ℤ)
    (a γ : ℝ) (ω : Cutoff.CutoffSample d) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (Real.exp (a * max 0
    ((Maximal.truncatedGridSum M z (K - 2 - (n : ℤ)) K ω).toReal -
      a * ((n : ℝ) + 2) * Real.sqrt γ)))

theorem one_le_localizedWitness (M : ABKModel d) (z : Vec d) (K : ℤ)
    {a γ : ℝ} (ha : 0 ≤ a) (ω : Cutoff.CutoffSample d) :
    1 ≤ localizedWitness M z K a γ ω := by
  refine le_trans ?_ (le_iSup _ (0 : ℕ))
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.2 (mul_nonneg ha (le_max_left _ _)))

theorem truncatedGridSum_ne_top (M : ABKModel d) (z : Vec d) (i K : ℤ)
    (ω : Cutoff.CutoffSample d) : Maximal.truncatedGridSum M z i K ω ≠ ∞ := by
  have h : Maximal.truncatedGridSum M z i K ω ≤ (Finset.Icc (i + 1) K).card := by
    unfold Maximal.truncatedGridSum
    refine iSup_le fun w ↦ (Finset.sum_le_sum fun j _ ↦ min_le_left _ _).trans_eq ?_
    simp
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h

private theorem aemeasurable_truncatedGridSum (M : ABKModel d) (z : Vec d) (i K : ℤ) :
    AEMeasurable (Maximal.truncatedGridSum M z i K) (Cutoff.cutoffSampleLaw M).toMeasure := by
  classical
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  let : NeZero d := AZCondensed.neZero_of_model M
  have h (w : ↥(latticeCubeSet d i K)) (j : ℤ) :
      AEMeasurable (fun ω : Cutoff.CutoffSample d ↦ min 1
        (⨆ L : {L : ℤ // j ≤ L}, ENNReal.ofReal (fluxCorrectedError M L.1 j (1 / 16)
          (Cutoff.translateCutoffSample (triadicLatticePoint i w.1)
            (Cutoff.translateCutoffSample z ω))))) μ := by
    let T := Cutoff.translateCutoffSample (triadicLatticePoint i w.1) ∘
      Cutoff.translateCutoffSample z
    have hT := (Algsuperdiff.Section4.Provider.GoodEvents.measurePreserving_translateCutoffSample
      M (triadicLatticePoint i w.1)).comp
      (Algsuperdiff.Section4.Provider.GoodEvents.measurePreserving_translateCutoffSample M z)
    refine (((measurable_const : Measurable (fun _ : Cutoff.CutoffSample d ↦ (1 : ℝ≥0∞))).min ((measurable_fluxCorrectedErrorObservableSup M j
      ⟨1 / 16, by norm_num⟩).comp hT.measurable)).aemeasurable).congr ?_
    filter_upwards [hT.quasiMeasurePreserving.ae
      (ae_forall_fluxCorrectedError_eq_representative M j ⟨1 / 16, by norm_num⟩)] with ω hω
    unfold fluxCorrectedErrorObservableSup
    change min 1 (⨆ L : {L : ℤ // j ≤ L},
      ENNReal.ofReal (fluxCorrectedErrorRepresentative M L.1 j ⟨1 / 16, by norm_num⟩ (T ω))) = _
    congr 1
    exact iSup_congr fun L ↦ (congrArg ENNReal.ofReal (hω L)).symm
  unfold Maximal.truncatedGridSum
  exact AEMeasurable.iSup fun w ↦ by
    refine (Finset.aemeasurable_sum (Finset.Icc (i + 1) K) fun j _ ↦ h w j).congr ?_
    exact ae_of_all _ fun ω ↦ Finset.sum_apply ω _ _

theorem aemeasurable_localizedWitness (M : ABKModel d) (z : Vec d) (K : ℤ)
    (a γ : ℝ) : AEMeasurable (localizedWitness M z K a γ)
      (Cutoff.cutoffSampleLaw M).toMeasure := by
  unfold localizedWitness
  refine AEMeasurable.iSup fun n ↦ ?_
  exact (Real.continuous_exp.measurable.comp_aemeasurable
    (aemeasurable_const.mul (aemeasurable_const.max
      ((aemeasurable_truncatedGridSum M z (K - 2 - (n : ℤ)) K).ennreal_toReal.sub
        aemeasurable_const)))).ennreal_ofReal

private theorem localizedWitness_event_subset (M : ABKModel d) (z : Vec d) (K : ℤ)
    {a γ t : ℝ} (ha : 0 < a) (hγ : 0 < γ) (ht : 0 ≤ t) :
    {ω | ENNReal.ofReal (Real.exp (a ^ 2 * Real.sqrt γ * t)) <
      localizedWitness M z K a γ ω} ⊆
      ⋃ n : ℕ, {ω | ENNReal.ofReal (a * Real.sqrt γ * ((n : ℝ) + 2 + t)) <
        Maximal.truncatedGridSum M z (K - 2 - (n : ℤ)) K ω} := by
  intro ω hω
  change ENNReal.ofReal (Real.exp (a ^ 2 * Real.sqrt γ * t)) < localizedWitness M z K a γ ω at hω
  unfold localizedWitness at hω
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hω
  refine Set.mem_iUnion.2 ⟨n, ?_⟩
  let A := Maximal.truncatedGridSum M z (K - 2 - (n : ℤ)) K ω
  have hA : A ≠ ∞ := truncatedGridSum_ne_top M z (K - 2 - (n : ℤ)) K ω
  change ENNReal.ofReal (Real.exp (a ^ 2 * Real.sqrt γ * t)) <
    ENNReal.ofReal (Real.exp (a * max 0 (A.toReal - a * ((n : ℝ) + 2) * Real.sqrt γ))) at hn
  have hlt : a ^ 2 * Real.sqrt γ * t <
      a * max 0 (A.toReal - a * ((n : ℝ) + 2) * Real.sqrt γ) :=
    Real.exp_lt_exp.mp ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hn)
  have hmax : a * Real.sqrt γ * t < max 0 (A.toReal - a * ((n : ℝ) + 2) * Real.sqrt γ) := by
    apply (mul_lt_mul_iff_right₀ ha).1
    convert hlt using 1; ring
  have hreal := (lt_max_iff.1 hmax).resolve_left (not_lt_of_ge (by positivity))
  change ENNReal.ofReal (a * Real.sqrt γ * ((n : ℝ) + 2 + t)) < A
  rw [← ENNReal.ofReal_toReal hA, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
  linarith only [hreal]

private theorem grid_geometric_bound {C a t : ℝ} (hC : 0 < C)
    (hb : C + 2 ≤ a ^ 2 / C) (ht : 0 ≤ t) (n : ℕ) :
    C * Real.exp (-(a ^ 2 * ((n : ℝ) + 2 + t) ^ 2 / (C * ((n : ℝ) + 2)))) ≤
      Real.exp (-2 * t) * (1 / 2) * (1 / 2) ^ n := by
  let b := a ^ 2 / C
  let r : ℝ := n + 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hb₁ : 1 ≤ b := by linarith only [hb, hC]
  have hsq : r + 2 * t ≤ (r + t) ^ 2 / r := by
    apply (le_div_iff₀ hr).2
    nlinarith only [sq_nonneg t]
  have harg : -(a ^ 2 * (r + t) ^ 2 / (C * r)) ≤ -2 * t + (-2 * b + -b * n) := by
    have h1 := mul_le_mul_of_nonneg_left hsq hb₀
    have h2 := mul_le_mul_of_nonneg_right hb₁ (show 0 ≤ 2 * t by positivity)
    have h3 : a ^ 2 * (r + t) ^ 2 / (C * r) = b * ((r + t) ^ 2 / r) := by
      dsimp [b]
      ring
    rw [h3]
    dsimp [r] at h1
    linarith only [h1, h2]
  have hhalf : Real.exp (-b) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos b)]
    linarith only [Real.add_one_le_exp b, hb₁]
  have hcoeff : C * Real.exp (-2 * b) ≤ 1 / 2 := by
    rw [show -2 * b = -(2 * b) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (2 * b), hb]
  calc
    _ ≤ C * Real.exp (-2 * t + (-2 * b + -b * n)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC.le
    _ = Real.exp (-2 * t) * (C * Real.exp (-2 * b)) * Real.exp (-b * n) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_comm (-b), Real.exp_nat_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (Real.exp_nonneg _))
        (pow_le_pow_left₀ (Real.exp_nonneg _) hhalf _) (by positivity) (by positivity)

/-- Equation (5.5). For sufficiently large auxiliary constant the same witness has an exponential
tail at the thresholds used in localized regularity. -/
theorem exists_localizedWitness_tail (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ a₀ γ₀ : ℝ, 0 < a₀ ∧ 0 < γ₀ ∧
      ∀ a : ℝ, a₀ ≤ a →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
      ∀ (z : Vec d) (K : ℤ) (t : ℝ), 0 ≤ t →
        (Cutoff.cutoffSampleLaw M).toMeasure
          {ω | ENNReal.ofReal (Real.exp (a ^ 2 * Real.sqrt γ * t)) <
            localizedWitness M z K a γ ω} ≤ ENNReal.ofReal (Real.exp (-2 * t)) := by
  obtain ⟨a₀, C, γ₀, ha₀, hC, hγ₀, hgrid⟩ := exists_truncatedGridSum_tail d hcstar
  let A := max a₀ (Real.sqrt (C * (C + 2)))
  refine ⟨A, γ₀, ha₀.trans_le (le_max_left _ _), hγ₀, ?_⟩
  intro a ha γ M hM hγ hsmall z K t ht
  have ha' := (le_max_left a₀ (Real.sqrt (C * (C + 2)))).trans ha
  have hb : C + 2 ≤ a ^ 2 / C := by
    apply (le_div_iff₀ hC).2
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (C * (C + 2)))
      ((le_max_right a₀ (Real.sqrt (C * (C + 2)))).trans ha) 2
    rw [Real.sq_sqrt (by positivity)] at h
    simpa only [mul_comm C] using h
  let E (n : ℕ) := {ω | ENNReal.ofReal (a * Real.sqrt γ * ((n : ℝ) + 2 + t)) <
      Maximal.truncatedGridSum M z (K - 2 - (n : ℤ)) K ω}
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  have hterm (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (Real.exp (-2 * t) / 2) *
      (2⁻¹ : ℝ≥0∞) ^ n := by
    have h := (hgrid a ha' γ M hM hγ hsmall z K (K - 2 - (n : ℤ))
      (by omega) t ht).1
    have he : (K : ℝ) - ((K - 2 - (n : ℤ) : ℤ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [he] at h
    refine h.trans ((ENNReal.ofReal_le_ofReal (grid_geometric_bound hC hb ht n)).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    congr 1
    · congr 1
      ring
    · rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat, one_div]
  calc
    _ ≤ μ (⋃ n, E n) := measure_mono
      (localizedWitness_event_subset M z K (ha₀.trans_le ha') hγ ht)
    _ ≤ ∑' n, μ (E n) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-2 * t) / 2) * (2⁻¹ : ℝ≥0∞) ^ n :=
      ENNReal.tsum_le_tsum hterm
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
        ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end AZCondensed.Local
