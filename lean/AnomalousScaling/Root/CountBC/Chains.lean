module

import AnomalousScaling.Ext.Roots.Profile
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Root.CountBC.ChainBound
import AnomalousScaling.Root.CountBC.ChainGeometry
import AnomalousScaling.Root.CountBC.AncestorError
import AnomalousScaling.Root.CountBC.SumExpansion
import AnomalousScaling.Root.Threshold.Rare
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.CountBC.Range

/-!
# Counts along chains

AZ Lemma l.root.count(c), sections/07-root.tex:158–161,434–463.
Together with the marked-scale identity rootCountExp_splice, this gives
the bound used in sections/09-two-levels.tex:460–463.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal BigOperators

namespace AnomalousScaling.Root

/-- Counts along a chain, with the rate-zero expansion of the capped surcharge. -/
theorem exists_count_chain_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar astar : ℕ) (Ccircle : ℝ), 1 ≤ Ccircle →
      ∀ {s₀ Estar : ℝ} {N D : ℕ}, s₀ ∈ Set.Ioc 0 (1 / 32) →
        (Nstar : ℝ) * astar * CX ≤ Estar →
        Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
        max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
        3 * N ≤ D →
      ∀ cT ∈ Set.Ioc 0 (1 : ℝ), ∀ Ct : ℝ, 1 ≤ Ct →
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
          let rs := rStar cT cstar γ h
          ∃ O ϖ Υ : (ℤ → ShellField d) → ℝ≥0∞,
            Measurable[outsideSigma M (V b)] O ∧ Measurable[outsideSigma M (V b)] ϖ ∧
            eLpNorm O (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 ^ (b + 1) * Real.exp A) ∧
            eLpNorm ϖ (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 ^ b * Real.exp (-A * (δcnt * ((V 0).scale - (V b).scale : ℤ) - b))) ∧
            (∀ ω, Υ ω ≤ ENNReal.ofReal (Real.exp ((Nstar : ℝ) * astar * CX * h))) ∧
            (∀ᵐ ω ∂completedLaw M,
              rootCountExp M.nu σ CX δcnt ε₀ h T (V 0) m ω ^ a ≤
                (1 + Υ ω) * (O ω + ϖ ω *
                  rootCountExp M.nu σ CX δcnt ε₀ h T (V b) (V (b - 1)).scale ω ^ a)) ∧
            ∃ (ι : Type) (hι : Countable ι),
              let : Countable ι := hι
              ∃ E : RootExpansion M M.nu γ σ CX δcnt ε₀ h T (V b) (V (b - 1)).scale s₀ rs ι Υ,
                (∀ j, (E.index j).Admissible (3 * N) 0) ∧
                ∀ r ∈ Set.Icc 1 (Ccircle * p),
                  E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal r) ≤ ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨cε, hcε, hbound⟩ := exists_count_chain_bound_of_one_le d hd hc
  refine ⟨cε, hcε, ?_⟩
  intro κ hκ ε₀ δcnt CX hε hδ hCX Nstar astar Ccircle hcircle s₀ Estar N D hs₀ hCap hNs hN4 _ cT hcT Ct hCt
  obtain ⟨cB, hcB, hbound⟩ := hbound hκ hε hδ hCX Nstar astar Ccircle hcircle
  obtain ⟨CE, cE, hCE, hcE, hexp⟩ :=
    exists_count_chain_ancestor_expansion_of_one_le d hd hc hκ Nstar hs₀ hcT hCt
  let cRange := min cB cE
  have hcRange : 0 < cRange := lt_min hcB.1 hcE.1
  let t := cε * ε₀
  have ht : 0 < t := mul_pos hcε.1 hε.1
  let Eal := (Nstar : ℝ) * astar * CX
  have hEal : 0 ≤ Eal := by dsimp only [Eal]; positivity
  have hN : 1 ≤ N := by
    have hEs : 0 ≤ Estar := hEal.trans hCap
    have hNR : (0 : ℝ) < N := by
      linarith only [(le_max_right _ _).trans_lt hN4,
        div_nonneg hEs (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]
    have hNn : 0 < N := by exact_mod_cast hNR
    omega
  let U := 2 * (N : ℝ) * Ccircle
  have hU : 1 ≤ U := by
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hNR) hcircle
  let C := max 1 ((Nstar : ℝ) * CE * Real.sqrt U)
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨γR, hγR, _, hrare⟩ := exists_threshold_rare hκ.1 hNs hN4 hC
  obtain ⟨γS, hγS, _, hsmall⟩ := Range.exists_block_length_threshold hκ.1
    (max (max 2 (rhoC d + 3)) t⁻¹) (a := 1 / 2) (by norm_num) 2
    (div_pos hcE.1 (zero_lt_one.trans_le hU))
  refine ⟨cRange, ⟨hcRange, (min_le_left ..).trans hcB.2⟩, fun c hc' ↦ ?_⟩
  obtain ⟨γB, hγB, hbound⟩ := hbound c ⟨hc'.1, hc'.2.trans (min_le_left ..)⟩
  obtain ⟨γE, hγE, hexp⟩ := hexp c ⟨hc'.1, hc'.2.trans (min_le_right ..)⟩
  obtain ⟨γP, hγP, hLift⟩ := exists_orderOne_threshold hκ.1 hc.1 hc'.1
  refine ⟨min γB (min γE (min γR (min γS γP))),
    ⟨lt_min hγB.1 (lt_min hγE.1 (lt_min hγR (lt_min hγS hγP))), (min_le_left ..).trans hγB.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh T b V hchain hR m hm a ha q hq hq' σ A rs
  have hc1 : c ≤ 1 := hc'.2.trans ((min_le_left ..).trans hcB.2)
  have hrB : (γ, p) ∈ pressureRange κ c γB := ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩
  have hrE : (γ, p) ∈ pressureRange κ c γE :=
    ⟨hr.1, hr.2.1.trans ((min_le_right ..).trans (min_le_left ..)), hr.2.2⟩
  have hγP' := hr.2.1.trans ((min_le_right ..).trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_right ..))))
  -- The rare-event estimate uses the lifted order only in its scalar cutoff bound.
  have hrR : (γ, max p 2) ∈ admissibleRange κ c γR :=
    ⟨hr.1, hr.2.1.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))),
      le_max_right .., max_le hr.2.2.2 (hLift γ p hr.1 hγP' hr.2.2.1).1⟩
  have hsmall' := hsmall γ hr.1 (hr.2.1.trans
    ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))) h hh
  have hh₂ : 2 ≤ h := by
    exact_mod_cast (le_max_left 2 (rhoC d + 3)).trans ((le_max_left ..).trans hsmall'.1)
  have hhρ : rhoC d + 3 ≤ (3 : ℝ) ^ h := by
    have hpow : (h : ℝ) ≤ (3 : ℝ) ^ h := by
      exact_mod_cast (Nat.lt_pow_self (n := h) (by norm_num : 1 < 3)).le
    exact ((le_max_right ..).trans ((le_max_left ..).trans hsmall'.1)).trans hpow
  obtain ⟨hbN, hroot, hgeo⟩ := count_chain_geometry M V hh₂ hhρ hchain hR
  have hqB := hq'.trans (div_le_div_of_nonneg_right (min_le_left ..)
    (by have := hr.1; positivity : 0 ≤ γ * (h : ℝ) ^ 2))
  obtain ⟨O, ϖ, hOm, hϖm, hOn, hϖn, hcap, hchain'⟩ :=
    hbound hrB M hM hrot hh V hchain hR hm ha hq hqB
  let g k := (V k).scale - (V (k + 1)).scale
  let Y k := canonicalError M.nu γ σ (V (k + 1)) (V k).scale .plus (1 / 32) 0
  let Υ := fun ω ↦ ENNReal.ofReal (Real.exp (A *
      ∑ k ∈ Finset.range b, if ENNReal.ofReal t < Y k ω then (g k : ℝ) else 0) - 1)
  refine ⟨O, ϖ, Υ, hOm, hϖm, hOn, hϖn, hcap, hchain', ?_⟩
  let cnt := rootCountExp M.nu σ CX δcnt ε₀ h T (V b) (V (b - 1)).scale
  let err := rootError M.nu γ σ (V b) (V (b - 1)).scale s₀ rs
  let out := outsideSigma M (V b)
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let μ := completedLaw M
  let prof := radiusProfile Ct p γ rs
  let Lmax := cE / (γ * (h : ℝ) ^ 2)
  let cost (q : ℝ≥0∞) := if q ≠ ⊤ ∧ q.toReal ∈ Set.Icc 1 Lmax then
    ENNReal.ofReal (CE * Real.sqrt (max p q.toReal * γ)) else ⊤
  obtain ⟨ι, hi, EY, hY, hnY⟩ := Expansion.exists_finset_sum (μ := μ) (outside := out)
    (countExp := cnt) (error := err) (Finset.range b) Y (D := 3) (a := 0)
    CX prof (fun _ ↦ cost) (fun k hk ↦ by
      obtain ⟨hrot', hs, hspan, hL, hout⟩ := hgeo k (Finset.mem_range.mp hk)
      obtain ⟨ι, hi, E, hE, hEn⟩ := hexp hrE M hM hrot hh hroot hrot' hs hspan hL hout CX δcnt ε₀
      refine ⟨ι, hi, E, hE, fun q ↦ ?_⟩
      by_cases hq : q ≠ ⊤ ∧ q.toReal ∈ Set.Icc 1 Lmax
      · change _ ≤ (if q ≠ ⊤ ∧ q.toReal ∈ Set.Icc 1 Lmax then _ else _)
        rw [ite_eq_left hq]
        have H := hEn q.toReal hq.2
        rw [ENNReal.ofReal_toReal hq.1] at H
        exact H
      · change _ ≤ (if q ≠ ⊤ ∧ q.toReal ∈ Set.Icc 1 Lmax then _ else _)
        rw [ite_eq_right hq]
        exact le_top)
  let : Countable ι := hi
  let EΦ : Expansion Unit μ out cnt err (fun _ ↦ 1) := Expansion.ofOutside measurable_const
  obtain ⟨hdom, F, hF, hnF⟩ := hrare c γ (max p 2) hc1 hrR h hh
    (outsideSigma_le_completedSigma M (V b)) (Z := Υ) EY EΦ (dY := 3) (dΦ := 0) (aΦ := 0)
    hY (fun _ ↦ by simp [EΦ, Expansion.ofOutside, PureIndex.Admissible]) Eal t hEal hCap ht hcap
  let E : Expansion (Unit × Expansion.PowerIndex ι (N - 1)) μ out cnt err Υ :=
    ⟨F.coeff, F.measurable_coeff, F.index, by
      filter_upwards [F.dominates] with ω hw
      refine le_trans ?_ hw
      have hI := hdom Set.univ ω
      by_cases hω : ENNReal.ofReal t < ∑ k ∈ Finset.range b, Y k ω
      · simpa [Set.indicator_of_mem, hω] using hI
      · have hnot k (hk : k ∈ Finset.range b) : ¬ ENNReal.ofReal t < Y k ω :=
          fun hb ↦ hω (hb.trans_le (Finset.single_le_sum (f := fun j ↦ Y j ω) (fun _ _ ↦ zero_le) hk))
        have hzero : (∑ k ∈ Finset.range b, if ENNReal.ofReal t < Y k ω then (g k : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ ite_eq_right (hnot k hk)
        change ENNReal.ofReal (Real.exp (A *
          ∑ k ∈ Finset.range b, if ENNReal.ofReal t < Y k ω then (g k : ℝ) else 0) - 1) ≤ _
        rw [hzero, mul_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero]
        exact zero_le⟩
  refine ⟨_, inferInstance, E, (fun j ↦ by simpa [E, Nat.mul_comm] using hF j), ?_⟩
  intro r hr'
  let r' := ENNReal.ofReal r
  let m' := 2 * (N : ℝ) * r
  have hr0 : 0 < r := zero_lt_one.trans_le hr'.1
  have hr1 : 1 ≤ r' := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr'.1
  have hm' : 1 ≤ m' := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hN)) hr'.1
  have hmp : m' ≤ U * p := by
    calc
      m' ≤ (2 * (N : ℝ)) * (Ccircle * p) :=
        mul_le_mul_of_nonneg_left hr'.2 (by positivity)
      _ = U * p := by dsimp only [U]; ring
  have hγhp : p * γ * (h : ℝ) ^ 2 ≤ cE / U := by
    have hsmallR := hsmall'.2
    rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hsmallR
    exact (mul_le_mul_of_nonneg_right (count_gamma_mul_p_le_of_one_le hr hc'.1.le hc1 hh (by omega))
      (sq_nonneg _)).trans hsmallR
  have hmL : m' ≤ Lmax := by
    apply (le_div_iff₀ (show 0 < γ * (h : ℝ) ^ 2 by have := hr.1; positivity)).2
    have H := (le_div_iff₀ (zero_lt_one.trans_le hU)).1 hγhp
    calc
      _ ≤ U * p * (γ * (h : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hmp (by have := hr.1; positivity)
      _ = p * γ * (h : ℝ) ^ 2 * U := by ring
      _ ≤ cE := H
  have htwo : 2 * (N : ℝ≥0∞) * r' = ENNReal.ofReal m' := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
  have hone : EΦ.norm CX prof (2 * r') ≤ ENNReal.ofReal C := by
    rw [Expansion.norm_ofOutside measurable_const,
      eLpNorm_const (1 : ℝ≥0∞) (by have := zero_lt_one.trans_le hr1; positivity) (NeZero.ne (completedLaw M))]
    simpa only [enorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one, ENNReal.ofReal_one]
      using ENNReal.ofReal_le_ofReal hC
  change F.norm CX prof r' ≤ _
  refine hnF CX prof r' hr1 ENNReal.ofReal_ne_top hone (Or.inl ⟨?_, ?_⟩)
  · rw [htwo]
    refine (hnY (ENNReal.ofReal m')).trans ?_
    have hmr := ENNReal.toReal_ofReal (zero_le_one.trans hm')
    have hmI : (ENNReal.ofReal m').toReal ∈ Set.Icc 1 Lmax := by rw [hmr]; exact ⟨hm', hmL⟩
    have hcost : cost (ENNReal.ofReal m') = ENNReal.ofReal (CE * Real.sqrt (max p m' * γ)) := by
      change (if ENNReal.ofReal m' ≠ ⊤ ∧ (ENNReal.ofReal m').toReal ∈ Set.Icc 1 Lmax
        then _ else _) = _
      rw [ite_eq_left ⟨ENNReal.ofReal_ne_top, hmI⟩, hmr]
    simp only [hcost, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : (0 : ℝ) ≤ p := zero_le_one.trans hr.2.2.1
    have hpU : p ≤ U * p := le_mul_of_one_le_left hp hU
    have hbc : (b : ℝ) ≤ Nstar := by exact_mod_cast hbN
    have hsqrt : Real.sqrt (max p m' * γ) ≤ Real.sqrt U * Real.sqrt (p * γ) := by
      rw [← Real.sqrt_mul (zero_le_one.trans hU), ← mul_assoc]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (max_le hpU hmp) hr.1.le)
    calc
      _ ≤ (Nstar : ℝ) * (CE * (Real.sqrt U * Real.sqrt (p * γ))) := by gcongr
      _ = ((Nstar : ℝ) * CE * Real.sqrt U) * Real.sqrt (p * γ) := by ring
      _ ≤ C * Real.sqrt (p * γ) :=
        mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left ..) hr.1.le))
        (zero_le_one.trans hC)
  · have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    calc (h : ℝ) ^ (-C) ≤ (h : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hh₁ (neg_le_neg hC)
      _ = (h : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ t := inv_le_of_inv_le₀ ht ((le_max_right ..).trans hsmall'.1)

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem exists_count_chain (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar astar : ℕ) (Ccircle : ℝ), 1 ≤ Ccircle →
      ∀ {s₀ Estar : ℝ} {N D : ℕ}, s₀ ∈ Set.Ioc 0 (1 / 32) →
        (Nstar : ℝ) * astar * CX ≤ Estar →
        Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
        max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
        3 * N ≤ D →
      ∀ cT ∈ Set.Ioc 0 (1 : ℝ), ∀ Ct : ℝ, 1 ≤ Ct →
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
          let rs := rStar cT cstar γ h
          ∃ O ϖ Υ : (ℤ → ShellField d) → ℝ≥0∞,
            Measurable[outsideSigma M (V b)] O ∧ Measurable[outsideSigma M (V b)] ϖ ∧
            eLpNorm O (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 ^ (b + 1) * Real.exp A) ∧
            eLpNorm ϖ (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 ^ b * Real.exp (-A * (δcnt * ((V 0).scale - (V b).scale : ℤ) - b))) ∧
            (∀ ω, Υ ω ≤ ENNReal.ofReal (Real.exp ((Nstar : ℝ) * astar * CX * h))) ∧
            (∀ᵐ ω ∂completedLaw M,
              rootCountExp M.nu σ CX δcnt ε₀ h T (V 0) m ω ^ a ≤
                (1 + Υ ω) * (O ω + ϖ ω *
                  rootCountExp M.nu σ CX δcnt ε₀ h T (V b) (V (b - 1)).scale ω ^ a)) ∧
            ∃ (ι : Type) (hι : Countable ι),
              let : Countable ι := hι
              ∃ E : RootExpansion M M.nu γ σ CX δcnt ε₀ h T (V b) (V (b - 1)).scale s₀ rs ι Υ,
                (∀ j, (E.index j).Admissible (3 * N) 0) ∧
                ∀ r ∈ Set.Icc 1 (Ccircle * p),
                  E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal r) ≤ ENNReal.ofReal (γ ^ 10) := by
  have H := exists_count_chain_of_one_le d hd hc
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
