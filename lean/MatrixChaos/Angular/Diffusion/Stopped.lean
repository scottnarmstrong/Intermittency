module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Optional stopping for continuous bounded martingales

A martingale `M` over `ℝ≥0` with continuous paths and `M_t` bounded on `[0, T]` for each `T`
stays a martingale when stopped at a stopping time `τ`. Dyadic approximation `τ_m ↓ τ` by
countably valued stopping times, Mathlib's optional sampling for countably valued times and
bounded convergence give the set-integral identity.
-/

public section

open MeasureTheory Filter Topology Set
open scoped NNReal Classical

namespace MatrixChaos

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The dyadic grid point of mesh `2⁻ᵐ` above `r`. -/
private noncomputable def stoppedUp (m : ℕ) (r : ℝ≥0) : ℝ≥0 := (⌈2 ^ m * r⌉₊ : ℝ≥0) / 2 ^ m

/-- The dyadic grid point of mesh `2⁻ᵐ` below `u`. -/
private noncomputable def stoppedDown (m : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌊2 ^ m * u⌋₊ : ℝ≥0) / 2 ^ m

private theorem stoppedUp_le_iff (m : ℕ) (r u : ℝ≥0) : stoppedUp m r ≤ u ↔ r ≤ stoppedDown m u := by
  have h : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [stoppedUp, stoppedDown, div_le_iff₀ h, le_div_iff₀ h, mul_comm r, mul_comm u]
  exact (Nat.le_floor_iff zero_le).symm.trans Nat.ceil_le

private theorem stoppedDown_le (m : ℕ) (u : ℝ≥0) : stoppedDown m u ≤ u := by
  have h : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [stoppedDown, div_le_iff₀ h, mul_comm u]
  exact Nat.floor_le zero_le

private theorem le_stoppedUp (m : ℕ) (r : ℝ≥0) : r ≤ stoppedUp m r := by
  have h : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [stoppedUp, le_div_iff₀ h, mul_comm]
  exact Nat.le_ceil _

private theorem stoppedUp_le_add (m : ℕ) (r : ℝ≥0) : stoppedUp m r ≤ r + (1 / 2) ^ m := by
  have h : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [stoppedUp, div_le_iff₀ h, add_mul, one_div, inv_pow, inv_mul_cancel₀ h.ne']
  exact (Nat.ceil_lt_add_one zero_le).le.trans_eq (by rw [mul_comm])

private theorem tendsto_stoppedUp (r : ℝ≥0) : Tendsto (fun m => stoppedUp m r) atTop (𝓝 r) := by
  have h : Tendsto (fun m : ℕ => r + (1 / 2 : ℝ≥0) ^ m) atTop (𝓝 (r + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (le_stoppedUp · r)
    (stoppedUp_le_add · r)

/-- Rounding a stopping time up to the dyadic grid of mesh `2⁻ᵐ` gives a countably valued
stopping time. -/
private theorem isStoppingTime_round {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (m : ℕ) : IsStoppingTime ℱ fun ω => (τ ω).map (stoppedUp m) := by
  intro u
  have : {ω | (τ ω).map (stoppedUp m) ≤ (u : WithTop ℝ≥0)} =
      {ω | τ ω ≤ (stoppedDown m u : WithTop ℝ≥0)} := by
    ext ω
    cases h : τ ω with
    | top =>
      simp only [h, WithTop.map_top, Set.mem_ofPred_eq]
      exact iff_of_false (WithTop.not_top_le_coe _) (WithTop.not_top_le_coe _)
    | coe r =>
      simp only [h, WithTop.map_coe, Set.mem_ofPred_eq]
      exact WithTop.coe_le_coe.trans ((stoppedUp_le_iff m r u).trans WithTop.coe_le_coe.symm)
  rw [this]
  exact ℱ.mono (stoppedDown_le m u) _ (hτ _)

private theorem countable_range_round (τ : Ω → WithTop ℝ≥0) (m : ℕ) :
    (range fun ω => (τ ω).map (stoppedUp m)).Countable := by
  refine ((countable_range fun k : ℕ => (((k : ℝ≥0) / 2 ^ m : ℝ≥0) : WithTop ℝ≥0)).insert ⊤).mono ?_
  rintro _ ⟨ω, rfl⟩
  cases h : τ ω with
  | top => simp [h]
  | coe r => exact Or.inr ⟨⌈2 ^ m * r⌉₊, by beta_reduce; rw [h]; rfl⟩

private theorem integrable_stoppedValue_cont {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hprog : IsStronglyProgressive ℱ M) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ)
    {T : ℝ≥0} (hle : ∀ ω, ρ ω ≤ T) {B : ℝ} (hB : ∀ t ≤ T, ∀ ω, |M t ω| ≤ B) :
    Integrable (stoppedValue M ρ) P :=
  (integrable_const B).mono'
    ((stronglyMeasurable_stoppedValue_of_le hprog hρ hle).mono (ℱ.le T)).aestronglyMeasurable
    (ae_of_all _ fun ω => hB _ (WithTop.untopA_le (hle ω)) ω)

/-- Optional sampling at two countably valued times, in set-integral form. -/
private theorem setIntegral_stoppedValue_min_eq {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hprog : IsStronglyProgressive ℱ M) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hcount : (range τ).Countable) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {B : ℝ} (hB : ∀ u ≤ t, ∀ ω, |M u ω| ≤ B) :
    ∫ ω in A, stoppedValue M (fun ω => min (τ ω) s) ω ∂P =
      ∫ ω in A, stoppedValue M (fun ω => min (τ ω) t) ω ∂P := by
  have hA' : MeasurableSet A := ℱ.le s _ hA
  have hR := isStoppingTime_piecewise_const (𝒢 := ℱ) (hij := hst) hA
  have hρa := hτ.min hR
  have hρb := hτ.min_const t
  have hRle (ω : Ω) : A.piecewise (fun _ => (s : WithTop ℝ≥0)) (fun _ => (t : WithTop ℝ≥0)) ω ≤
      t := by
    by_cases h : ω ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
      exact_mod_cast hst
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]
  have hle : (fun ω => min (τ ω) (A.piecewise (fun _ => (s : WithTop ℝ≥0))
      (fun _ => (t : WithTop ℝ≥0)) ω)) ≤ fun ω => min (τ ω) t := fun ω => min_le_min le_rfl (hRle ω)
  have hca : (range fun ω => min (τ ω) (A.piecewise (fun _ => (s : WithTop ℝ≥0))
      (fun _ => (t : WithTop ℝ≥0)) ω)).Countable := by
    refine (hcount.union (Set.toFinite {(s : WithTop ℝ≥0), (t : WithTop ℝ≥0)}).countable).mono ?_
    rintro _ ⟨ω, rfl⟩
    rcases min_choice (τ ω) (A.piecewise (fun _ => (s : WithTop ℝ≥0))
      (fun _ => (t : WithTop ℝ≥0)) ω) with h | h
    · exact Or.inl ⟨ω, h.symm⟩
    · refine Or.inr ?_
      beta_reduce
      rw [h]
      by_cases hω : ω ∈ A
      · rw [Set.piecewise_eq_of_mem _ _ _ hω]; exact Or.inl rfl
      · rw [Set.piecewise_eq_of_notMem _ _ _ hω]; exact Or.inr rfl
  have hcb : (range fun ω => min (τ ω) (t : WithTop ℝ≥0)).Countable := by
    refine (hcount.union (Set.toFinite {(t : WithTop ℝ≥0)}).countable).mono ?_
    rintro _ ⟨ω, rfl⟩
    rcases min_choice (τ ω) (t : WithTop ℝ≥0) with h | h
    · exact Or.inl ⟨ω, h.symm⟩
    · exact Or.inr (Set.mem_singleton_iff.2 h)
  have hmain := hM.stoppedValue_ae_eq_condExp_of_le_of_countable_range hρb hρa hle
    (fun ω => min_le_right _ _) hcb hca
  have hI : ∫ ω, stoppedValue M (fun ω => min (τ ω) (A.piecewise (fun _ => (s : WithTop ℝ≥0))
      (fun _ => (t : WithTop ℝ≥0)) ω)) ω ∂P = ∫ ω, stoppedValue M (fun ω => min (τ ω) t) ω ∂P :=
    (integral_congr_ae hmain).trans (integral_condExp hρa.measurableSpace_le)
  have ia := integrable_stoppedValue_cont (P := P) hprog hρa
    (fun ω => (min_le_right _ _).trans (hRle ω)) hB
  have ib := integrable_stoppedValue_cont (P := P) hprog hρb (fun ω => min_le_right _ _) hB
  rw [← integral_add_compl hA' ia, ← integral_add_compl hA' ib] at hI
  have e1 : ∫ ω in A, stoppedValue M (fun ω => min (τ ω) (A.piecewise (fun _ => (s : WithTop ℝ≥0))
      (fun _ => (t : WithTop ℝ≥0)) ω)) ω ∂P = ∫ ω in A, stoppedValue M (fun ω => min (τ ω) s) ω ∂P :=
    setIntegral_congr_fun hA' fun ω hω => by simp [stoppedValue, Set.piecewise, hω]
  have e2 : ∫ ω in Aᶜ, stoppedValue M (fun ω => min (τ ω) (A.piecewise (fun _ => (s : WithTop ℝ≥0))
      (fun _ => (t : WithTop ℝ≥0)) ω)) ω ∂P = ∫ ω in Aᶜ, stoppedValue M (fun ω => min (τ ω) t) ω ∂P :=
    setIntegral_congr_fun hA'.compl fun ω hω => by
      simp [stoppedValue, Set.piecewise, show ω ∉ A from hω]
  linarith

/-- Along the dyadic roundings `τ_m ↓ τ`, the stopped values converge pathwise. -/
private theorem tendsto_stoppedValue_round {M : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t => M t ω)
    (τ : Ω → WithTop ℝ≥0) (u : ℝ≥0) (ω : Ω) :
    Tendsto (fun m : ℕ => stoppedValue M (fun ω => min ((τ ω).map (stoppedUp m)) u) ω) atTop
      (𝓝 (stoppedProcess M τ u ω)) := by
  cases h : τ ω with
  | top =>
    simp only [stoppedValue, stoppedProcess, h, WithTop.map_top]
    rw [min_comm]
    exact tendsto_const_nhds
  | coe r =>
    have h1 : Tendsto (fun m : ℕ => min (stoppedUp m r) u) atTop (𝓝 (min r u)) :=
      (tendsto_stoppedUp r).min tendsto_const_nhds
    have h2 := ((hc ω).tendsto (min r u)).comp h1
    have e (m : ℕ) : stoppedValue M (fun ω => min ((τ ω).map (stoppedUp m)) u) ω =
        M (min (stoppedUp m r) u) ω := by
      simp only [stoppedValue, h, WithTop.map_coe]
      rw [← WithTop.coe_min]
      rfl
    have e' : stoppedProcess M τ u ω = M (min r u) ω := by
      simp only [stoppedProcess, h]
      rw [min_comm, ← WithTop.coe_min]
      rfl
    simp only [e, e']
    exact h2

/-- **Optional stopping for continuous bounded martingales**: a martingale over `ℝ≥0` with
continuous paths, bounded on each `[0, T]`, stays a martingale when stopped at a stopping time. -/
theorem martingale_stoppedProcess_of_continuous {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hc : ∀ ω, Continuous fun t => M t ω)
    (hb : ∀ T : ℝ≥0, ∃ B : ℝ, ∀ t ≤ T, ∀ ω, |M t ω| ≤ B) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) : Martingale (stoppedProcess M τ) ℱ P := by
  have hprog : IsStronglyProgressive ℱ M := hM.stronglyAdapted.isStronglyProgressive_of_continuous hc
  refine ⟨hprog.stronglyAdapted_stoppedProcess hτ, fun s t hst => ?_⟩
  obtain ⟨B, hB⟩ := hb t
  have hint (u : ℝ≥0) (hu : u ≤ t) : Integrable (stoppedProcess M τ u) P :=
    (integrable_const B).mono'
      ((hprog.stronglyMeasurable_stoppedProcess hτ u).aestronglyMeasurable)
      (ae_of_all _ fun ω => hB _ (WithTop.untopA_le (min_le_left _ _) |>.trans hu) ω)
  have hlim (u : ℝ≥0) (hu : u ≤ t) {A : Set Ω} (hA : MeasurableSet A) :
      Tendsto (fun m : ℕ => ∫ ω in A, stoppedValue M
        (fun ω => min ((τ ω).map (stoppedUp m)) u) ω ∂P) atTop
        (𝓝 (∫ ω in A, stoppedProcess M τ u ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => B)
      (fun m => ?_) (integrable_const B) (fun m => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => tendsto_stoppedValue_round hc τ u ω)
    · exact (((stronglyMeasurable_stoppedValue_of_le hprog
        ((isStoppingTime_round hτ m).min_const u) (fun ω => min_le_right _ _)).mono
        (ℱ.le u)).aestronglyMeasurable).restrict
    · exact hB _ (WithTop.untopA_le (min_le_right _ _) |>.trans hu) ω
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t le_rfl)
    (fun A _ _ => (hint s hst).integrableOn) (fun A hA _ => ?_)
    ((hprog.stronglyAdapted_stoppedProcess hτ s).aestronglyMeasurable)).symm
  refine tendsto_nhds_unique (hlim s hst ((ℱ.le s) A hA)) ((hlim t le_rfl ((ℱ.le s) A hA)).congr
    fun m => (setIntegral_stoppedValue_min_eq hM hprog (isStoppingTime_round hτ m)
      (countable_range_round τ m) hst hA hB).symm)

end MatrixChaos
