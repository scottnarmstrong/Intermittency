module

public import AnomalousScaling.Ext.Tree.PressureRange

public import AnomalousScaling.Weighted.Split.Rare
import AnomalousScaling.Root.CountBC.SumExpansion
import AnomalousScaling.Root.Threshold.Rare

/-!
# The exceptional leaf weight

Sum the rate-zero threshold expansions over the child-to-parent scales,
as in AZ 08:692.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.Root.Algebra

/-- The capped bad-child indicator has a rate-zero expansion of degree
at most (N) and norm at most ((h+1)\gamma^{10}). -/
theorem exists_leaf_bad_expansion_of_rarePower (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ)
    {CX Estar β : ℝ} (hβ : β ∈ Set.Ioc 0 (1 / 4)) (hCX : 0 ≤ CX) (aStar D N : ℕ) (hND : N ≤ D)
    (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hNβ : Estar * κ / Real.log 3 + 20 < β * N)
    (hNcap : Estar / Real.log 3 + 2 < (N : ℝ) / 4) :
    ∃ Cfr ≥ (1 : ℝ), ∀ {Ct cb ε₀ : ℝ}, Cfr ≤ Ct → 0 < cb → 0 < ε₀ →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT : ℝ}, cT ∈ Set.Ioc 0 1 →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ → 1 ≤ h →
      ∀ (w : Window d) (j : Fin d → ℤ), j ∈ cellIndex d 0 h → ∀ (δcnt : ℝ) (T : Finset ℤ),
      let v := childWindow h w j
      let rs := rStar cT cstar γ h
      let σ := sigmaBar M
      let Q := childWeight M.nu γ σ cb (thetaOne cT cstar γ h) h v 2
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T v w.scale s₀ rs ι Q,
          (∀ i, (E.index i).Admissible N 0) ∧
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (4 * p)) ≤
            (h + 1 : ℝ≥0∞) * ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨Cfr, hCfr, hR⟩ :=
    exists_splitRare_expansion_of_rarePower d hd hcstar hκ hβ hCX aStar D N hND hcap hNs hNβ hNcap
  refine ⟨Cfr, hCfr, ?_⟩
  intro Ct cb ε₀ hCt hcb hε
  obtain ⟨γ₀, hγ₀, hR⟩ := hR (cε := 1) hCt hcb one_pos hε
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hγ hp hpow M hM hrot cT hcT h hh hhn w j hj δcnt T v rs σ Q
  let I := Finset.Icc v.scale w.scale
  let Y (i : ℤ) := splitRareMultiplier (splitRareExponent d CX aStar) h
    (fun ω ↦ ENNReal.ofReal (badError M.nu σ h v i ω / (if i = w.scale then 1 else h)))
    (cb / (h : ℝ) ^ (if i = w.scale then 1 else (2 : ℕ)))
  let ρ := radiusProfile Ct p γ rs
  let q₀ := ENNReal.ofReal (16 * p)
  let bound (_ : ℤ) (q : ℝ≥0∞) := if q ≤ q₀ then ENNReal.ofReal (γ ^ 10) else ⊤
  let count := rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale
  let err := rootError M.nu M.gamma σ v w.scale s₀ rs
  have hE (i : ℤ) (hi : i ∈ I) :
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T v w.scale s₀ rs ι (Y i),
          (∀ i, (E.index i).Admissible N 0) ∧ ∀ q, E.norm CX ρ q ≤ bound i q := by
    obtain ⟨F, hF, hnF⟩ := hR hγ hp hpow M hM hrot hcT.1 hcT.2 h hh w (cw := w.scale) le_rfl j hj δcnt T
      (some i) (fun j hj ↦ by simpa only [Option.mem_some_iff.1 hj] using hi)
    let E : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T v w.scale s₀ rs
        (Unit × Expansion.PowerIndex Bool (N - 1)) (Y i) :=
      ⟨F.coeff, fun j ↦ (F.measurable_coeff j).mono inf_le_left le_rfl, F.index, F.dominates⟩
    refine ⟨_, inferInstance, E, hF, fun q ↦ ?_⟩
    by_cases hq : q ≤ q₀
    · rw [show bound i q = ENNReal.ofReal (γ ^ 10) by simp only [bound, ite_eq_left hq]]
      exact (E.norm_mono CX ρ hq).trans hnF
    · simp only [bound, ite_eq_right hq, le_top]
  obtain ⟨ι, hι, E, hE, hnorm⟩ :=
    Expansion.exists_finset_sum (m := completedSigma M) (μ := completedLaw M)
      (outside := outsideSigma M v) (countExp := count) (error := err) I Y CX ρ bound hE
  let : Countable ι := hι
  have hL : v.scale + (h : ℤ) = w.scale := by change w.scale - (h : ℤ) + h = _; omega
  have hQ (ω : ℤ → ShellField d) : Q ω ≤ ∑ i ∈ I, Y i ω := by
    have H := splitBadWeight_le_rare_sum hd M.nu γ σ v rs 0 CX cb
      (thetaOne cT cstar γ h) h aStar 0 hhn hCX hcb ω
    rw [hL] at H
    exact (le_mul_of_one_le_left' (le_add_of_nonneg_right (by positivity))).trans H
  refine ⟨ι, hι, ⟨E.coeff, E.measurable_coeff, E.index,
    E.dominates.mono fun ω hω ↦ (hQ ω).trans hω⟩, hE, ?_⟩
  let q := ENNReal.ofReal (4 * p)
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hq : q ≤ q₀ := ENNReal.ofReal_le_ofReal (by linarith only [hp0])
  have hc : I.card = h + 1 := by
    dsimp only [I]
    rw [Int.card_Icc, ← hL]
    have H : v.scale + (h : ℤ) + 1 - v.scale = ((h + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [H, Int.toNat_natCast]
  change E.norm CX ρ q ≤ _
  refine (hnorm q).trans_eq ?_
  simp only [bound, ite_eq_left hq, Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_add, Nat.cast_one]

/-- The leaf expansion in the original pressure range. -/
theorem exists_leaf_bad_expansion_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ)
    {CX Estar : ℝ} (hCX : 0 ≤ CX) (aStar D N : ℕ) (hND : N ≤ D)
    (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ Cfr ≥ (1 : ℝ), ∀ {Ct cb ε₀ : ℝ}, Cfr ≤ Ct → 0 < cb → 0 < ε₀ →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT : ℝ}, cT ∈ Set.Ioc 0 1 →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ → 1 ≤ h →
      ∀ (w : Window d) (j : Fin d → ℤ), j ∈ cellIndex d 0 h → ∀ (δcnt : ℝ) (T : Finset ℤ),
      let v := childWindow h w j
      let rs := rStar cT cstar γ h
      let σ := sigmaBar M
      let Q := childWeight M.nu γ σ cb (thetaOne cT cstar γ h) h v 2
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T v w.scale s₀ rs ι Q,
          (∀ i, (E.index i).Admissible N 0) ∧
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (4 * p)) ≤
            (h + 1 : ℝ≥0∞) * ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨hNpow, hNcap⟩ := max_lt_iff.mp hN4
  have hNβ : Estar * κ / Real.log 3 + 20 < (1 / 4 : ℝ) * N := by
    simpa only [one_div_mul_eq_div] using hNpow
  obtain ⟨Cfr, hCfr, H⟩ := exists_leaf_bad_expansion_of_rarePower d hd hcstar hκ
    (β := 1 / 4) ⟨by norm_num, le_rfl⟩ hCX aStar D N hND hcap hNs hNβ hNcap
  refine ⟨Cfr, hCfr, fun hCt hcb hε₀ ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H hCt hcb hε₀
  refine ⟨γ₀, hg, ?_⟩
  intro c γ p hc hr M hM hrot cT hcT h hh
  obtain ⟨hγ, hγle, hp, hpc⟩ := hr
  have hpow := sqrt_mul_le_quarter_power_of_range hκ hγ (hγle.trans hg.2)
    (zero_le_one.trans hp) hc hpc hh
  exact H ⟨hγ, hγle⟩ hp hpow M hM hrot hcT h hh

/-- The order-two specialization. -/
theorem exists_leaf_bad_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ)
    {CX Estar : ℝ} (hCX : 0 ≤ CX) (aStar D N : ℕ) (hND : N ≤ D)
    (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ Cfr ≥ (1 : ℝ), ∀ {Ct cb ε₀ : ℝ}, Cfr ≤ Ct → 0 < cb → 0 < ε₀ →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT : ℝ}, cT ∈ Set.Ioc 0 1 →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ → 1 ≤ h →
      ∀ (w : Window d) (j : Fin d → ℤ), j ∈ cellIndex d 0 h → ∀ (δcnt : ℝ) (T : Finset ℤ),
      let v := childWindow h w j
      let rs := rStar cT cstar γ h
      let σ := sigmaBar M
      let Q := childWeight M.nu γ σ cb (thetaOne cT cstar γ h) h v 2
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T v w.scale s₀ rs ι Q,
          (∀ i, (E.index i).Admissible N 0) ∧
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (4 * p)) ≤
            (h + 1 : ℝ≥0∞) * ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨Cfr, hCfr, H⟩ :=
    exists_leaf_bad_expansion_of_one_le d hd hcstar hκ hCX aStar D N hND hcap hNs hN4
  refine ⟨Cfr, hCfr, fun hCt hcb hε ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H hCt hcb hε
  exact ⟨γ₀, hg, fun hc hr ↦ H hc (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
