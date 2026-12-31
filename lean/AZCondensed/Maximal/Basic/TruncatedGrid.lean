module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.neZero_of_model
public import Algsuperdiff.Section4.Support.ErrorAtoms
public import Algsuperdiff.Section4.Support.Events
import Algsuperdiff.Frozen.Section4.MinimalScaleSeparation
import Algsuperdiff.Section4.Provider.GoodEvents.Translate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Truncated sums over the grid in localized regularity

The grid estimate uses ABK's minimal-scale separation at fractional
exponent `1/16`. The summands use the literal flux-corrected error.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.MinimalScale
open Algsuperdiff.Frozen.Section4 (goodEventAt minimal_scale_separation)
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

/-- The sum `A_i` in the proof of localized regularity (the proof of Proposition 5.1). The index set
is the grid of step `3^i` inside the cube of scale `K`. The error supremum is extended nonnegative
real so it can be truncated even if it is infinite. The sample is translated first by the cube
centre and then by the lattice point. -/
@[expose] noncomputable def truncatedGridSum (M : ABKModel d) (z : Vec d) (i K : ℤ)
    (ω : Cutoff.CutoffSample d) : ℝ≥0∞ :=
  letI : NeZero d := AZCondensed.neZero_of_model M
  ⨆ w : ↥(latticeCubeSet d i K), ∑ j ∈ Finset.Icc (i + 1) K,
    min 1 (⨆ L : {L : ℤ // j ≤ L},
      ENNReal.ofReal (fluxCorrectedError M L.1 j (1 / 16)
        (Cutoff.translateCutoffSample (triadicLatticePoint i w.1)
          (Cutoff.translateCutoffSample z ω))))

private theorem grid_length_cast {i K : ℤ} (hi : i ≤ K - 2) :
    (((K - (i + 1)).toNat : ℕ) : ℝ≥0∞) + 1 =
      ENNReal.ofReal ((K : ℝ) - i) := by
  have hn : (((K - (i + 1)).toNat : ℕ) : ℤ) = K - (i + 1) :=
    Int.toNat_of_nonneg (by omega)
  have he : (((K - (i + 1)).toNat : ℕ) : ℝ) + 1 = (K : ℝ) - i := by
    exact_mod_cast (show (((K - (i + 1)).toNat : ℕ) : ℤ) + 1 = K - i by omega)
  rw [← he, ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

private theorem truncatedGridSum_le_length (M : ABKModel d) (z : Vec d)
    {i K : ℤ} (hi : i ≤ K - 2) (ω : Cutoff.CutoffSample d) :
    truncatedGridSum M z i K ω ≤ ENNReal.ofReal ((K : ℝ) - i) := by
  classical
  unfold truncatedGridSum
  refine iSup_le fun w => (Finset.sum_le_sum fun j _ => min_le_left _ _).trans ?_
  have hcard : (Finset.Icc (i + 1) K).card = (K - (i + 1)).toNat + 1 := by
    rw [Int.card_Icc]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_add, Nat.cast_one,
    grid_length_cast hi]

private theorem ae_grid_error_eq (M : ABKModel d) :
    ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      ∀ (i j : ℤ) (w : Fin d → ℤ),
        (⨆ L : {L : ℤ // j ≤ L}, ENNReal.ofReal
          (@fluxCorrectedError d (AZCondensed.neZero_of_model M) M L.1 j (1 / 16)
            (Cutoff.translateCutoffSample (triadicLatticePoint i w) ω))) =
          fluxCorrectedErrorObservableSup M j ⟨1 / 16, by norm_num⟩
            (Cutoff.translateCutoffSample (triadicLatticePoint i w) ω) := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun w => ?_
  have h := (Algsuperdiff.Section4.Provider.GoodEvents.measurePreserving_translateCutoffSample
    M (triadicLatticePoint i w)).quasiMeasurePreserving.ae
      (ae_forall_fluxCorrectedError_eq_representative M j ⟨1 / 16, by norm_num⟩)
  filter_upwards [h] with ω hω
  unfold fluxCorrectedErrorObservableSup
  exact iSup_congr fun L => congrArg ENNReal.ofReal (hω L)

private theorem truncatedGridSum_le_of_scores (M : ABKModel d) (z : Vec d)
    {i K : ℤ} (hi : i ≤ K - 2) (δ : ℝ) (ω : Cutoff.CutoffSample d)
    (he : ∀ (j : ℤ) (w : Fin d → ℤ),
      (⨆ L : {L : ℤ // j ≤ L}, ENNReal.ofReal
        (@fluxCorrectedError d (AZCondensed.neZero_of_model M) M L.1 j (1 / 16)
          (Cutoff.translateCutoffSample (triadicLatticePoint i w)
            (Cutoff.translateCutoffSample z ω)))) =
        fluxCorrectedErrorObservableSup M j ⟨1 / 16, by norm_num⟩
          (Cutoff.translateCutoffSample (triadicLatticePoint i w)
            (Cutoff.translateCutoffSample z ω)))
    (hces : cesaroScore M (1 / 16) δ (by norm_num) (i + 1) K
      (Cutoff.translateCutoffSample z ω) ≤ ENNReal.ofReal δ)
    (hden : densityScore M (1 / 16) δ (by norm_num) (i + 1) K
      (Cutoff.translateCutoffSample z ω) ≤ ENNReal.ofReal δ) :
    truncatedGridSum M z i K ω ≤ ENNReal.ofReal ((K : ℝ) - i) * ENNReal.ofReal δ * 2 := by
  classical
  let r : ℝ≥0∞ := ((K - (i + 1)).toNat : ℝ≥0∞) + 1
  have hr0 : r ≠ 0 := by simp [r]
  have hrfin : r ≠ ∞ := by simp [r]
  rw [cesaroScore_eq_iSup, show i + 1 - 1 = i by omega] at hces
  rw [densityScore_eq_iSup, show i + 1 - 1 = i by omega] at hden
  unfold truncatedGridSum
  refine iSup_le fun w => ?_
  let y := triadicLatticePoint i w.1
  let ω' := Cutoff.translateCutoffSample z ω
  let G (j : ℤ) := goodEventAt M (cgEllipLowerConstant d) j y
    ⟨1 / 16, by norm_num⟩ (1 / 16 * Real.sqrt δ)
  let X (j : ℤ) (ω'' : Cutoff.CutoffSample d) :=
    fluxCorrectedErrorObservableSup M j ⟨1 / 16, by norm_num⟩
      (Cutoff.translateCutoffSample y ω'')
  have h1 := (le_iSup (fun v : ↥(latticeCubeSet d i K) =>
    centerCesaroScore M (1 / 16) δ (by norm_num)
      (triadicLatticePoint i v.1) (i + 1) K ω') w).trans hces
  have h2 := (le_iSup (fun v : ↥(latticeCubeSet d i K) =>
    centerDensityScore M (1 / 16) δ (by norm_num)
      (triadicLatticePoint i v.1) (i + 1) K ω') w).trans hden
  change r⁻¹ * (∑ j ∈ Finset.Icc (i + 1) K, (G j).indicator (X j) ω') ≤
    ENNReal.ofReal δ at h1
  change r⁻¹ * (∑ j ∈ Finset.Icc (i + 1) K,
    (G j)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω') ≤ ENNReal.ofReal δ at h2
  rw [ENNReal.inv_mul_le_iff hr0 hrfin] at h1 h2
  calc
    _ ≤ ∑ j ∈ Finset.Icc (i + 1) K,
        ((G j).indicator (X j) ω' + (G j)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω') := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [he j w.1]
      change min 1 (X j ω') ≤ _
      by_cases h : ω' ∈ G j
      · simp only [Set.indicator_of_mem h, Set.indicator_of_notMem
          (show ω' ∉ (G j)ᶜ from fun hc => hc h), add_zero]
        exact min_le_right _ _
      · simp only [Set.indicator_of_notMem h, Set.indicator_of_mem
          (show ω' ∈ (G j)ᶜ from h), zero_add]
        exact min_le_left _ _
    _ ≤ r * ENNReal.ofReal δ + r * ENNReal.ofReal δ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add h1 h2
    _ = _ := by rw [← two_mul, mul_comm 2, show r = _ from grid_length_cast hi]

/-- Proposition 5.1 (good grid). For the small threshold, the ABK minimal scale controls the
truncated grid sum on its good set. For the large threshold, the same bound holds on every sample.
The tail clause identifies the ABK witness and is uniform in the lower endpoint and in the excess
parameter. -/
theorem exists_truncatedGridSum_le_threshold (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ a C γ₀ : ℝ, 0 < a ∧ 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
      ∀ (z : Vec d) (K : ℤ),
        (∀ θ : ℝ, a * Real.sqrt γ / 2 ≤ θ → θ ≤ 1 / 2 →
          ∃ Z : Cutoff.CutoffSample d → ℕ∞, Measurable Z ∧
            (∀ N : ℕ, (Cutoff.cutoffSampleLaw M).toMeasure {ω | (N : ℕ∞) ≤ Z ω} ≤
              ENNReal.ofReal (C * Real.exp
                (-(((N : ℝ) - 1) * (1 / 16) ^ (9 : ℕ) * cstar ^ (2 : ℕ) *
                  θ ^ (2 : ℕ)) / (C * γ)))) ∧
            ∀ (i : ℤ), i ≤ K - 2 → ∀ t : ℝ, 0 ≤ t →
              θ = a * Real.sqrt γ / 2 * (1 + t / ((K : ℝ) - i)) →
              ∀ ω, Z ω ≤ (((K - i - 1).toNat : ℕ) : ℕ∞) →
                truncatedGridSum M z i K ω ≤
                  ENNReal.ofReal (a * Real.sqrt γ * ((K : ℝ) - i + t))) ∧
        (∀ (i : ℤ), i ≤ K - 2 → ∀ t : ℝ, 0 ≤ t →
          1 / 2 < a * Real.sqrt γ / 2 * (1 + t / ((K : ℝ) - i)) →
          ∀ ω, truncatedGridSum M z i K ω ≤
            ENNReal.ofReal (a * Real.sqrt γ * ((K : ℝ) - i + t))) := by
  classical
  obtain ⟨C, hC, hsep⟩ := minimal_scale_separation d
  let D : ℝ := C⁻¹ ^ (10 : ℕ) * cstar ^ (2 : ℕ) * (1 / 16) ^ (9 : ℕ)
  have hD : 0 < D := by dsimp [D]; positivity
  let a := 2 / Real.sqrt D
  have ha : 0 < a := div_pos two_pos (Real.sqrt_pos.2 hD)
  let γ₀ : ℝ := min (1 / 128) (C⁻¹ ^ (10 : ℕ) * cstar ^ (10 : ℕ))
  have hγ₀ : 0 < γ₀ := by dsimp [γ₀]; positivity
  refine ⟨a, C, γ₀, ha, hC, hγ₀, ?_⟩
  intro γ M hM hγ hsmall z K
  constructor
  · intro θ hθlo hθhi
    have hθ : 0 < θ := lt_of_lt_of_le (by positivity) hθlo
    have hroot : Real.sqrt γ ≤ θ * Real.sqrt D := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 hD)).1
      calc
        _ = a * Real.sqrt γ / 2 := by dsimp [a]; ring
        _ ≤ _ := hθlo
    have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg γ) hroot 2
    rw [Real.sq_sqrt hγ.le, mul_pow, Real.sq_sqrt hD.le] at hsquare
    have hγsep : M.gamma ≤ C⁻¹ ^ (10 : ℕ) *
        min (Disorder.cstar M ^ (10 : ℕ))
          (θ ^ (2 : ℕ) * Disorder.cstar M ^ (2 : ℕ) * (1 / 16) ^ (9 : ℕ)) := by
      rw [hM.1, hM.2.1, mul_min_of_nonneg _ _ (by positivity)]
      refine le_min (hsmall.trans (min_le_right _ _)) ?_
      calc
        γ ≤ θ ^ (2 : ℕ) * D := hsquare
        _ = _ := by dsimp [D]; ring
    have hwin : 8 * M.gamma ≤ 1 / 16 := by
      rw [hM.1]
      have h := hsmall.trans (min_le_left (1 / 128 : ℝ) _)
      linarith only [h]
    obtain ⟨Z, hZm, hZtail, hZgood⟩ := hsep M (1 / 16) θ
      ⟨by norm_num, by norm_num⟩ ⟨hθ, hθhi⟩ hγsep hwin K (by norm_num)
    let μ := (Cutoff.cutoffSampleLaw M).toMeasure
    have htr := Algsuperdiff.Section4.Provider.GoodEvents.measurePreserving_translateCutoffSample
      M z
    let P (ω : Cutoff.CutoffSample d) : Prop :=
      ∀ (i : ℤ), i ≤ K - 2 →
        Z (Cutoff.translateCutoffSample z ω) ≤ (((K - (i + 1)).toNat : ℕ) : ℕ∞) →
        truncatedGridSum M z i K ω ≤ ENNReal.ofReal ((K : ℝ) - i) * ENNReal.ofReal θ * 2
    have hvalid : ∀ᵐ ω ∂μ, P ω := by
      filter_upwards [htr.quasiMeasurePreserving.ae hZgood,
        htr.quasiMeasurePreserving.ae (ae_grid_error_eq M)] with ω hgood he
      intro i hi hZi
      have hh := hgood (i + 1) (by omega) hZi
      exact truncatedGridSum_le_of_scores M z hi θ ω (he i) hh.1 hh.2
    -- Enlarge the minimal scale to infinity on a measurable null set,
    -- so the implication for the literal error holds at every sample.
    let E := toMeasurable μ {ω | ¬ P ω}
    have hE : MeasurableSet E := measurableSet_toMeasurable _ _
    have hE0 : μ E = 0 := by
      change μ (toMeasurable μ {ω | ¬ P ω}) = 0
      rw [measure_toMeasurable]
      exact ae_iff.mp hvalid
    let Z' (ω : Cutoff.CutoffSample d) : ℕ∞ :=
      if ω ∈ E then ⊤ else Z (Cutoff.translateCutoffSample z ω)
    have hZ'm : Measurable Z' := Measurable.ite hE measurable_const
      (hZm.comp htr.measurable)
    refine ⟨Z', hZ'm, ?_, ?_⟩
    · intro N
      have hset : {ω | (N : ℕ∞) ≤ Z' ω} =ᵐ[μ]
          (Cutoff.translateCutoffSample z) ⁻¹' {ω | (N : ℕ∞) ≤ Z ω} := by
        have hω : ∀ᵐ ω ∂μ, ω ∉ E := ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using hE0)
        filter_upwards [hω] with ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Z', ite_eq_right hω]
      calc
        _ = μ ((Cutoff.translateCutoffSample z) ⁻¹' {ω | (N : ℕ∞) ≤ Z ω}) :=
          measure_congr hset
        _ = μ {ω | (N : ℕ∞) ≤ Z ω} :=
          htr.measure_preimage (hZm (MeasurableSet.of_discrete :
            MeasurableSet (Set.Ici (N : ℕ∞)))).nullMeasurableSet
        _ ≤ _ := by simpa only [hM.1, hM.2.1] using hZtail N
    · intro i hi t _ht hθeq ω hZi
      have hωE : ω ∉ E := by
        intro hω
        simp only [Z', ite_eq_left hω] at hZi
        exact ENat.natCast_ne_top _ (top_le_iff.mp hZi)
      have hωP : P ω := by
        by_contra hb
        exact hωE (subset_toMeasurable μ {ω | ¬ P ω} hb)
      have hZi' : Z (Cutoff.translateCutoffSample z ω) ≤
          (((K - (i + 1)).toNat : ℕ) : ℕ∞) := by
        simpa only [Z', ite_eq_right hωE, sub_add_eq_sub_sub] using hZi
      have hlen : 0 < (K : ℝ) - i := by
        exact sub_pos.2 (by exact_mod_cast (show i < K by omega))
      refine (hωP i hi hZi').trans_eq ?_
      rw [← ENNReal.ofReal_mul hlen.le, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (mul_nonneg hlen.le hθ.le)]
      congr 1
      rw [hθeq]
      field_simp
  · intro i hi t _ht hθ ω
    have hlen : 0 < (K : ℝ) - i := by
      exact sub_pos.2 (by exact_mod_cast (show i < K by omega))
    refine (truncatedGridSum_le_length M z hi ω).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ ((K : ℝ) - i) *
          (2 * (a * Real.sqrt γ / 2 * (1 + t / ((K : ℝ) - i)))) :=
        le_mul_of_one_le_right hlen.le (by linarith only [hθ])
      _ = _ := by field_simp

end AZCondensed.Maximal
