module

public import AnomalousScaling.Root.CountBC.Locality
public import AnomalousScaling.Root.ChainCount.LastBand
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.CountA.Heredity
import AnomalousScaling.Root.CountA.Regions
import AnomalousScaling.Root.CountBC.Exponent
import AnomalousScaling.Root.CountBC.Iteration
import AnomalousScaling.Root.CountBC.Coefficients
import Mathlib.Tactic.Linarith

/-!
# The count bound for a chain

AZ Lemma l.root.count(c), sections/07-root.tex:435–445. The two outside
coefficients are bounded at the output order, with the entire loss from
the canonical-error events in the capped surcharge.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal BigOperators

namespace AnomalousScaling.Root

private theorem chain_sum_gaps (l : ℕ → ℤ) (b : ℕ) :
    ∑ k ∈ Finset.range b, (l k - l (k + 1)) = l 0 - l b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, sub_add_sub_cancel]

/-- The coefficient and domination clauses of AZ Lemma l.root.count(c).
The surcharge is defined using the zero-radius error at each child. -/
theorem exists_count_chain_bound_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar astar : ℕ) (Ccircle : ℝ), 1 ≤ Ccircle →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
        ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
          ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
          ∀ {T : Finset ℤ} {b : ℕ} (V : ℕ → Window d),
          IsWindowChain h Nstar T b (fun k ↦ (V k).scale) (fun k ↦ (V k).centre) →
          (∀ k < b, (V k).rot = (V (k + 1)).rot) →
          ∀ {m : ℤ}, (V 0).scale ≤ m →
          ∀ {a : ℕ}, a ≤ astar → ∀ {q : ℝ}, 1 ≤ q → q ≤ cRange / (γ * (h : ℝ) ^ 2) →
          let σ := sigmaBar M
          let A := (a : ℝ) * CX
          let g := fun k ↦ (V k).scale - (V (k + 1)).scale
          let Υ := fun ω ↦ ENNReal.ofReal
            (Real.exp (A * ∑ k ∈ Finset.range b,
                if ENNReal.ofReal (cε * ε₀) <
                  canonicalError M.nu γ σ (V (k + 1)) (V k).scale .plus (1 / 32) 0 ω
                then (g k : ℝ) else 0) - 1)
          ∃ O ϖ : (ℤ → ShellField d) → ℝ≥0∞,
            Measurable[outsideSigma M (V b)] O ∧ Measurable[outsideSigma M (V b)] ϖ ∧
            eLpNorm O (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 ^ (b + 1) * Real.exp A) ∧
            eLpNorm ϖ (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 ^ b * Real.exp (-A * (δcnt * ((V 0).scale - (V b).scale : ℤ) - b))) ∧
            (∀ ω, Υ ω ≤ ENNReal.ofReal (Real.exp ((Nstar : ℝ) * astar * CX * h))) ∧
            ∀ᵐ ω ∂completedLaw M,
              rootCountExp M.nu σ CX δcnt ε₀ h T (V 0) m ω ^ a ≤
                (1 + Υ ω) * (O ω + ϖ ω *
                  rootCountExp M.nu σ CX δcnt ε₀ h T (V b) (V (b - 1)).scale ω ^ a) := by
  obtain ⟨cε, hcε, hheredity⟩ := exists_count_heredity_of_one_le d hd hc
  refine ⟨cε, hcε, ?_⟩
  intro κ hκ ε₀ δcnt CX hε hδ hCX Nstar astar Ccircle hcircle
  obtain ⟨cH, hcH, hheredity⟩ := hheredity hκ hε hδ hCX Nstar astar Ccircle hcircle
  let cRange := cH / ((Nstar : ℝ) + 1)
  have hcRange : 0 < cRange := div_pos hcH.1 (by positivity)
  have hcRangeH : cRange ≤ cH := div_le_self hcH.1.le (le_add_of_nonneg_left (Nat.cast_nonneg Nstar))
  obtain ⟨γB, hγB, _, hblock⟩ := Range.exists_block_length_threshold hκ.1
    (max (max 8 (rhoC d + 3)) δcnt⁻¹) (a := 1) zero_lt_one 0 zero_lt_one
  refine ⟨cRange, ⟨hcRange, hcRangeH.trans hcH.2⟩, fun c hc' ↦ ?_⟩
  obtain ⟨γH, hγH, hheredity⟩ := hheredity c ⟨hc'.1, hc'.2.trans hcRangeH⟩
  refine ⟨min γH γB, ⟨lt_min hγH.1 hγB, (min_le_left ..).trans hγH.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh T b V hchain hR m hm a ha q hq hq' σ A g Υ
  have hrH : (γ, p) ∈ pressureRange κ c γH := ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩
  have hhL := (hblock γ hr.1 (hr.2.1.trans (min_le_right ..)) h hh).1
  have hh8 : 8 ≤ h := by exact_mod_cast (le_max_left 8 (rhoC d + 3)).trans ((le_max_left ..).trans hhL)
  have hh₀ : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hδh : 1 ≤ δcnt * h := by
    have := (le_max_right (max 8 (rhoC d + 3)) δcnt⁻¹).trans hhL
    rwa [inv_eq_one_div, div_le_iff₀ hδ.1, mul_comm] at this
  obtain ⟨hb, hT, hTV, hgap, hspan, _, hy⟩ := hchain
  have hgap' k (hk : k < b) : (h : ℤ) ≤ g k := hgap ⟨k, hk⟩
  have hsum : ∑ k ∈ Finset.range b, g k = (V 0).scale - (V b).scale :=
    chain_sum_gaps (fun k ↦ (V k).scale) b
  have hnonneg k (hk : k < b) : 0 ≤ g k := (Int.natCast_nonneg h).trans (hgap' k hk)
  have hS k (hk : k < b) : g k ≤ (Nstar : ℤ) * h := by
    refine (Finset.single_le_sum (f := g) (fun j hj ↦ hnonneg j (Finset.mem_range.mp hj))
      (Finset.mem_range.mpr hk)).trans ?_
    rw [hsum]
    exact hspan
  have hbN : b ≤ Nstar := by
    have hsumh : (b : ℤ) * h ≤ ∑ k ∈ Finset.range b, g k := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_range] using
        (Finset.sum_le_sum fun k hk ↦ hgap' k (Finset.mem_range.mp hk) :
          (∑ _k ∈ Finset.range b, (h : ℤ)) ≤ ∑ k ∈ Finset.range b, g k)
    rw [hsum] at hsumh
    have hb' := (mul_le_mul_iff_left₀ (show (0 : ℤ) < h by omega)).mp (hsumh.trans hspan)
    exact_mod_cast hb'
  have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hq₁ : 1 ≤ (b : ℝ) * q := one_le_mul_of_one_le_of_one_le hb₁ hq
  have hden : 0 < γ * (h : ℝ) ^ 2 := mul_pos hr.1 (sq_pos_of_pos hh₀)
  have hq₂ : (b : ℝ) * q ≤ cH / (γ * (h : ℝ) ^ 2) := by
    have hbpos : 0 < (b : ℝ) := zero_lt_one.trans_le hb₁
    rw [mul_comm, ← le_div_iff₀ hbpos, div_right_comm]
    refine hq'.trans (div_le_div_of_nonneg_right ?_ hden.le)
    exact div_le_div_of_nonneg_left hcH.1.le hbpos (by exact_mod_cast
      (show b ≤ Nstar + 1 by omega))
  let C k := if k = 0 then m else (V (k - 1)).scale
  have hcut k (hk : k < b) : (V k).scale ≤ C k := by
    by_cases hz : k = 0
    · simpa [C, hz] using hm
    · have hp := hnonneg (k - 1) (by omega)
      have he : k - 1 + 1 = k := by omega
      change 0 ≤ (V (k - 1)).scale - (V (k - 1 + 1)).scale at hp
      rw [he] at hp
      simpa [C, hz] using sub_nonneg.mp hp
  let B k ω := ENNReal.ofReal (cε * ε₀) <
    canonicalError M.nu γ σ (V (k + 1)) (V k).scale .plus (1 / 32) 0 ω
  let X k ω := windowCount M.nu σ δcnt ε₀ h T (V k) (C k) ω
  have hC k : C (k + 1) = (V k).scale := by simp [C]
  have hpair (k : ℕ) (hk : k < b) :
      ∃ O : (ℤ → ShellField d) → ℝ,
        Measurable[outsideSigma M (V (k + 1))] O ∧ (∀ ω, 0 ≤ O ω) ∧
        eLpNorm (fun ω ↦ Real.exp (A * O ω)) (ENNReal.ofReal ((b : ℝ) * q)) (completedLaw M) ≤
          ENNReal.ofReal (2 * Real.exp A) ∧
        ∀ᵐ ω ∂completedLaw M,
          X k ω ≤ ENNReal.ofReal (O ω + if B k ω then (g k : ℝ) else 0) +
            (X (k + 1) ω - ENNReal.ofReal (δcnt * (g k : ℝ))) := by
    have hmk := hTV (⟨k, by omega⟩ : Fin (b + 1))
    have hmks := hTV (⟨k + 1, by omega⟩ : Fin (b + 1))
    obtain ⟨O, hOm, hO₀, hOn, hOstep⟩ := hheredity hrH M hM hrot hh hT (hR k hk)
      hmk hmks (hy ⟨k, hk⟩) (hgap' k hk) (hS k hk) (hcut k hk) ha hq₁ hq₂
    refine ⟨O, hOm.mono inf_le_left le_rfl, hO₀, hOn, ?_⟩
    change Filter.Eventually _ (ae M.P.toMeasure)
    simpa only [X, hC, B, g, σ] using hOstep
  classical
  have hOutside k (hk : k < b) : outsideSigma M (V k) ≤ outsideSigma M (V (k + 1)) := by
    have hG : rhoC d + 3 ≤ (3 : ℝ) ^ g k := by
      refine ((le_max_right ..).trans ((le_max_left ..).trans hhL)).trans ?_
      have hpow : (h : ℝ) ≤ (3 : ℝ) ^ h := by
        exact_mod_cast (Nat.lt_pow_self (n := h) (by norm_num : 1 < 3)).le
      exact hpow.trans (by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) (hgap' k hk))
    have hgeo := (Window.countA_child_nbhd_subset (hR k hk)
      (by have := hgap' k hk; dsimp only [g] at this; omega) (hy ⟨k, hk⟩) hG).2
    have hrho : 1 ≤ rho2 d := by
      unfold rho2
      have hpow : (0 : ℝ) ≤ 3 ^ cG d := by positivity
      linarith only [hpow]
    exact outsideSigma_le_of_nbhd_subset M (sub_nonneg.mp (hnonneg k hk))
      (((V (k + 1)).nbhd_mono (by unfold rhoC; linarith)).trans
        (hgeo.trans ((V k).nbhd_mono hrho)))
  have hOut : ∀ j ≤ b, ∀ k ≤ j, outsideSigma M (V k) ≤ outsideSigma M (V j) := by
    intro j hj k hk
    induction j with
    | zero =>
      have : k = 0 := by omega
      subst k
      exact le_rfl
    | succ j ih =>
      by_cases hkj : k ≤ j
      · exact (ih (by omega) hkj).trans (hOutside j (by omega))
      · have : k = j + 1 := by omega
        subst k
        exact le_rfl
  let O k := if hk : k < b then Classical.choose (hpair k hk) else fun _ ↦ 0
  have hO k (hk : k < b) := Classical.choose_spec (hpair k hk)
  let u k ω := ENNReal.ofReal (Real.exp (A * O k ω))
  let r k ω := ENNReal.ofReal (Real.exp (-A * (δcnt * (g k : ℝ)))) * u k ω
  let O' ω := ∑ k ∈ Finset.range b, (∏ j ∈ Finset.range k, r j ω) * u k ω
  let ϖ ω := ∏ k ∈ Finset.range b, r k ω
  have hu k (hk : k < b) : Measurable[outsideSigma M (V b)] (u k) := by
    have hm' := (hO k hk).1.mono (hOut b le_rfl (k + 1) (by omega)) le_rfl
    exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (by simpa [O, hk] using hm')).exp)
  have hr' k (hk : k < b) : Measurable[outsideSigma M (V b)] (r k) :=
    measurable_const.mul (hu k hk)
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg a) (zero_le_one.trans hCX)
  have hδg k (hk : k < b) : 1 ≤ δcnt * (g k : ℝ) :=
    hδh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hgap' k hk) hδ.1.le)
  obtain ⟨hOn, hϖn⟩ := @count_chain_coefficient_moments _ (completedSigma M) (completedLaw M) (inferInstance : IsProbabilityMeasure (completedLaw M)) b hb q A δcnt hq hA
    (fun k ↦ (g k : ℝ)) hδg u
    (fun k hk ↦ (hu k hk).mono (outsideSigma_le_completedSigma M (V b)) le_rfl)
    (fun k hk ↦ by
      have hfun : u k = ENNReal.ofReal ∘
          (fun ω ↦ Real.exp (A * Classical.choose (hpair k hk) ω)) := by
        funext ω
        simp only [u, O, dite_eq_left hk, Function.comp_apply]
      rw [hfun, eLpNorm_ofReal _ (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
      exact (hO k hk).2.2.1)
  have hsumR : ∑ k ∈ Finset.range b, (g k : ℝ) = ((V 0).scale - (V b).scale : ℤ) := by
    exact_mod_cast hsum
  rw [hsumR] at hϖn
  refine ⟨O', ϖ, Finset.measurable_fun_sum _ (fun k hk ↦ ?_), Finset.measurable_fun_prod _
    (fun k hk ↦ hr' k (Finset.mem_range.mp hk)), hOn, hϖn, ?_, ?_⟩
  · have hk' := Finset.mem_range.mp hk
    exact (Finset.measurable_fun_prod _ fun j hj ↦ hr' j ((Finset.mem_range.mp hj).trans hk')).mul (hu k hk')
  · intro ω
    refine ENNReal.ofReal_le_ofReal ((sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr ?_))
    have hSum : (∑ k ∈ Finset.range b, if B k ω then (g k : ℝ) else 0) ≤ (Nstar : ℝ) * h := by
      refine (Finset.sum_le_sum (g := fun k ↦ (g k : ℝ)) fun k hk ↦ ?_).trans ?_
      · split
        · exact le_rfl
        · exact_mod_cast hnonneg k (Finset.mem_range.mp hk)
      · rw [hsumR]
        exact_mod_cast hspan
    have hA' : A ≤ (astar : ℝ) * CX :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (zero_le_one.trans hCX)
    calc
      _ ≤ ((astar : ℝ) * CX) * ((Nstar : ℝ) * h) :=
        mul_le_mul hA' hSum (Finset.sum_nonneg fun k hk ↦ by
          split
          · exact_mod_cast hnonneg k (Finset.mem_range.mp hk)
          · exact le_rfl) (mul_nonneg (Nat.cast_nonneg astar) (zero_le_one.trans hCX))
      _ = _ := by ring
  · have hstep : ∀ᵐ ω ∂completedLaw M, ∀ k ∈ Finset.range b,
        X k ω ≤ ENNReal.ofReal (O k ω + if B k ω then (g k : ℝ) else 0) +
          (X (k + 1) ω - ENNReal.ofReal (δcnt * (g k : ℝ))) :=
      ((Finset.eventually_all (Finset.range b)).2 fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        rw [show O k = Classical.choose (hpair k hk') from dite_eq_left hk']
        exact (hO k hk').2.2.2)
    filter_upwards [hstep] with ω hw
    let e k := A * (if B k ω then (g k : ℝ) else 0)
    have he k (hk : k < b) : 0 ≤ e k := by
      apply mul_nonneg hA
      split
      · exact_mod_cast hnonneg k hk
      · exact le_rfl
    have heq k (hk : k < b) : 1 + ENNReal.ofReal (if B k ω then Real.exp (A * (g k : ℝ)) - 1 else 0) =
        ENNReal.ofReal (Real.exp (e k)) := by
      by_cases hw' : B k ω
      · simp only [e, ite_eq_left hw']
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (sub_nonneg.2 (Real.one_le_exp (by simpa only [e, ite_eq_left hw'] using he k hk))), add_sub_cancel]
      · simp [e, hw']
    have hrEq k : ENNReal.ofReal (Real.exp (A * (O k ω - δcnt * (g k : ℝ)))) = r k ω := by
      dsimp only [r, u]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    have H := count_chain_iteration b (fun k ↦ countExponential CX (X k ω) ^ a) (fun k ↦ u k ω)
      (fun k ↦ r k ω) e he (fun k hk ↦ by
        have hO₀ : 0 ≤ O k ω := by
          rw [show O k = Classical.choose (hpair k hk) from dite_eq_left hk]
          exact (hO k hk).2.1 ω
        have hg₀ : (0 : ℝ) ≤ g k := by exact_mod_cast hnonneg k hk
        have hs := countExponential_step (zero_le_one.trans hCX) hO₀ hg₀ hδ.1.le a
          (B k ω) (hw k (Finset.mem_range.mpr hk))
        change _ ≤ (1 + ENNReal.ofReal
          (if B k ω then Real.exp (A * (g k : ℝ)) - 1 else 0)) *
            (u k ω + ENNReal.ofReal (Real.exp (A * (O k ω - δcnt * (g k : ℝ)))) *
              countExponential CX (X (k + 1) ω) ^ a) at hs
        rwa [heq k hk, hrEq k] at hs)
    have hΥ : 1 + Υ ω = ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range b, e k)) := by
      dsimp only [Υ]
      rw [Finset.mul_sum, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (sub_nonneg.2 (Real.one_le_exp (Finset.sum_nonneg fun k hk ↦ he k (Finset.mem_range.mp hk)))),
        add_sub_cancel]
    rw [hΥ]
    have hc₀ : C 0 = m := by simp [C]
    have hcb : C b = (V (b - 1)).scale := by simp [C, show b ≠ 0 by omega]
    simpa only [X, hc₀, hcb, rootCountExp, O', ϖ] using H

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem exists_count_chain_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar astar : ℕ) (Ccircle : ℝ), 1 ≤ Ccircle →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
        ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
          ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
          ∀ {T : Finset ℤ} {b : ℕ} (V : ℕ → Window d),
          IsWindowChain h Nstar T b (fun k ↦ (V k).scale) (fun k ↦ (V k).centre) →
          (∀ k < b, (V k).rot = (V (k + 1)).rot) →
          ∀ {m : ℤ}, (V 0).scale ≤ m →
          ∀ {a : ℕ}, a ≤ astar → ∀ {q : ℝ}, 1 ≤ q → q ≤ cRange / (γ * (h : ℝ) ^ 2) →
          let σ := sigmaBar M
          let A := (a : ℝ) * CX
          let g := fun k ↦ (V k).scale - (V (k + 1)).scale
          let Υ := fun ω ↦ ENNReal.ofReal
            (Real.exp (A * ∑ k ∈ Finset.range b,
                if ENNReal.ofReal (cε * ε₀) <
                  canonicalError M.nu γ σ (V (k + 1)) (V k).scale .plus (1 / 32) 0 ω
                then (g k : ℝ) else 0) - 1)
          ∃ O ϖ : (ℤ → ShellField d) → ℝ≥0∞,
            Measurable[outsideSigma M (V b)] O ∧ Measurable[outsideSigma M (V b)] ϖ ∧
            eLpNorm O (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 ^ (b + 1) * Real.exp A) ∧
            eLpNorm ϖ (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 ^ b * Real.exp (-A * (δcnt * ((V 0).scale - (V b).scale : ℤ) - b))) ∧
            (∀ ω, Υ ω ≤ ENNReal.ofReal (Real.exp ((Nstar : ℝ) * astar * CX * h))) ∧
            ∀ᵐ ω ∂completedLaw M,
              rootCountExp M.nu σ CX δcnt ε₀ h T (V 0) m ω ^ a ≤
                (1 + Υ ω) * (O ω + ϖ ω *
                  rootCountExp M.nu σ CX δcnt ε₀ h T (V b) (V (b - 1)).scale ω ^ a) := by
  have H := exists_count_chain_bound_of_one_le d hd hc
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
