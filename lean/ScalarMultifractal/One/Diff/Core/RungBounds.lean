module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.One.Diff.Core.StepSplit
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Diff.Core.StepConstants
import ScalarMultifractal.One.Diff.Core.TopMass
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # The rungs `j ≥ 1` contribute little (Section 14.2, Step 6)

Source: `sections/14b-one.tex:516-529`. For `M` large, the events that the rung `j` is the first good one, and the
event that all the rungs are bad, contribute at most `1/8` of the previous weighted trace each. -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

/-- The mean trace on an event is at most the square root of the second moment. -/
private theorem lintegral_indicator_mul_le_sqrt {d : ℕ} [NeZero d] (M : ABKModel d) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (h2 : ∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M ≤ ENNReal.ofReal C₂)
    (E : Set (ℤ → ShellField d)) :
    ∫⁻ ω, E.indicator 1 ω * viscousMeasure M ω none (cube 0 0) ∂completedLaw M ≤ ENNReal.ofReal (Real.sqrt C₂) := by
  refine (lintegral_mono fun ω ↦ mul_le_mul_left (Set.indicator_le_indicator_of_subset (Set.subset_univ E)
    (fun _ ↦ zero_le) ω) _).trans ((lintegral_indicator_mul_le (@MeasurableSet.univ _ (completedSigma M))
      (measurable_viscousMeasure M (measurableSet_cube _ _) subset_rfl).aemeasurable).trans ?_)
  rw [measure_univ, ENNReal.one_rpow, one_mul, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg hC₂ (by norm_num)]
  exact ENNReal.rpow_le_rpow h2 (by norm_num)

/-- The bound for the rungs `1 ≤ j < J`. -/
private theorem rung_constants {lam C B Q e : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (he : 0 ≤ e)
    (hq : Real.exp lam * Q * e ≤ 1 / 2) (J : ℕ) :
    ∑ j ∈ Finset.Ico 1 J, Real.exp lam ^ (1 + j) * (C * e ^ j) * (Q ^ (1 + j)) * B ≤
      2 * Real.exp lam ^ 2 * Q ^ 2 * B * C * e := by
  have h1 := sum_geometric_le (q := Real.exp lam * Q * e) (by positivity) hq J
  calc _ = Real.exp lam * Q * B * C * ∑ j ∈ Finset.Ico 1 J, (Real.exp lam * Q * e) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    _ ≤ Real.exp lam * Q * B * C * (2 * (Real.exp lam * Q * e)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- The bound for the last event. -/
private theorem last_constant {a R cA lam c m J : ℝ} {d K n : ℕ} (haR : 0 ≤ a * R) (hcA : 0 < cA)
    (h : d * Real.log 3 * K + lam * n - c * m * J / 2 ≤ -m) (hm : a * (R / cA) * Real.exp (-m) ≤ 1 / 8) :
    a * ((3 : ℝ) ^ (d * K) * (Real.exp lam ^ n * (Real.exp (-(c * m * J / 2)) * R))) ≤ 1 / 8 * cA := by
  have h1 : (3 : ℝ) ^ (d * K) * Real.exp lam ^ n * Real.exp (-(c * m * J / 2)) ≤ Real.exp (-m) := by
    have h2 : (3 : ℝ) ^ (d * K) = Real.exp (d * Real.log 3 * K) := by
      rw [show d * Real.log 3 * K = ((d * K : ℕ) : ℝ) * Real.log 3 by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log three_pos]
    rw [h2, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : a * R * Real.exp (-m) ≤ 1 / 8 * cA := by
    have h4 := mul_le_mul_of_nonneg_right hm hcA.le
    refine le_trans (le_of_eq ?_) h4
    field_simp
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1 haR).trans h3)
  ring

/-- The rate `c min {1, 1/(40 c₂)} M` is admissible for the ladder with `K_e = M²` and `K_h`. -/
private theorem rate_le {c c₂ : ℝ} (hc : 0 < c) (hc₂ : 0 < c₂) (m : ℕ) :
    c * min 1 (1 / (40 * c₂)) * m ≤ c * Real.sqrt ((m : ℝ) ^ 2) ∧
      c * min 1 (1 / (40 * c₂)) * m ≤ c * shellThreshold c₂ m ^ 2 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  constructor
  · rw [Real.sqrt_sq hm0]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le (min_le_left _ _)) hm0
  · rw [shellThreshold, Real.sq_sqrt (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_right _ _) hm0).trans_eq ?_) hc.le
    ring

/-- The weighted trace on `G_top` is at least `c_A`, and absorbs the mean trace of `D`. -/
theorem top_absorb {d : ℕ} [NeZero d] (M : ABKModel d) {G : BlockGrid} {d₁ : ℕ}
    {F : ℕ → Vec d → Set (ℤ → ShellField d)} {a : ℝ≥0∞} {cA C₂ : ℝ} (hcA : 0 < cA) (hC₂ : 0 ≤ C₂) (n : ℕ)
    {E : Set (ℤ → ShellField d)} (hE : MeasurableSet[completedSigma M] E)
    (h2 : ∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M ≤ ENNReal.ofReal C₂)
    (h1 : ENNReal.ofReal cA ≤ ∫⁻ ω, E.indicator 1 ω * viscousMeasure M ω none (cube 0 (-2)) ∂completedLaw M) :
    ENNReal.ofReal cA ≤ ∫⁻ ω, E.indicator 1 ω * coreTrace M a G d₁ F n ω ∂completedLaw M ∧
      ∫⁻ ω, E.indicator 1 ω * (coreTrace M a G d₁ F n ω + viscousMeasure M ω none (cube 0 0)) ∂completedLaw M ≤
        ENNReal.ofReal (1 + Real.sqrt C₂ / cA) *
          ∫⁻ ω, E.indicator 1 ω * coreTrace M a G d₁ F n ω ∂completedLaw M := by
  have hA : ENNReal.ofReal cA ≤ ∫⁻ ω, E.indicator 1 ω * coreTrace M a G d₁ F n ω ∂completedLaw M := by
    refine h1.trans (lintegral_mono fun ω ↦ mul_le_mul_right ?_ _)
    rw [coreTrace, ← setLIntegral_one]
    exact lintegral_mono fun x ↦ one_le_coreWeight n x ω
  refine ⟨hA, ?_⟩
  have hm : Measurable[completedSigma M] fun ω ↦ E.indicator 1 ω * viscousMeasure M ω none (cube 0 0) := by
    refine Measurable.mul ?_ (measurable_viscousMeasure M (measurableSet_cube _ _) subset_rfl)
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    exact (measurable_one (α := ℝ≥0∞)).indicator hE
  simp only [mul_add]
  rw [lintegral_add_right _ hm, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  refine add_le_add_right ((lintegral_indicator_mul_le_sqrt M hC₂ h2 E).trans ?_) _
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hA _)
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hcA.ne']

/-- The factors of one rung. -/
private theorem rung_term_eq (lam C g B : ℝ) (hC : 0 ≤ C) (d d₁ j : ℕ) (Φ : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp lam) ^ (1 + j) * ENNReal.ofReal (C * Real.exp (-(g * j))) *
        ENNReal.ofReal ((3 : ℝ) ^ (d * (d₁ + (d₁ + 4) * j + 4))) * (ENNReal.ofReal B * Φ) =
      ENNReal.ofReal (Real.exp lam ^ (1 + j) * (C * Real.exp (-g) ^ j) * ((3 : ℝ) ^ (d * (d₁ + 4))) ^ (1 + j) * B) *
        Φ := by
  have h1 : (3 : ℝ) ^ (d * (d₁ + (d₁ + 4) * j + 4)) = ((3 : ℝ) ^ (d * (d₁ + 4))) ^ (1 + j) := by
    rw [← pow_mul]; congr 1; ring
  have h2 : Real.exp (-(g * j)) = Real.exp (-g) ^ j := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- **The events with `1 ≤ j < J`**, and **the event that all the rungs are bad.** -/
theorem exists_rungs_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → ∀ c₂ : ℝ, 0 < c₂ → ∀ lam : ℝ, 0 ≤ lam →
    ∃ M₀ : ℕ, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (G : BlockGrid) (F : ℕ → Vec d → Set (ℤ → ShellField d)), M₀ ≤ G.M → G.s₁ ≤ G.M → 1 ≤ G.s₁ →
    (∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) →
    (∀ t x, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (F t x)) →
    ∀ (n J : ℕ) (L : ℤ), 1 ≤ n → L = G.top n - 2 → rung (G.top n) d₁ J = topScale d₁ (d₁ + 4) G.r →
    G.r + n * G.M * G.H ≤ 4 * (d₁ + 4) * J →
    (∀ j < J, rung (G.top n) d₁ j ≤ topScale d₁ (d₁ + 4) G.r) →
    (ENNReal.ofReal (Real.exp lam - 1) * ∑ j ∈ Finset.Ico 1 J, ∑ z ∈ (finite_cellIndex d L (-2)).toFinset,
        ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
          coreWeight (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F n (latticePt L z) ω *
            (firstGood M γ d₁ (latticePt L z) (G.top n) ((G.M : ℝ) ^ 2) (shellThreshold c₂ G.M) j).indicator 1 ω *
              viscousMeasure M ω none (cube (latticePt L z) (rung (G.top n) d₁ j)) ∂completedLaw M ≤
      ENNReal.ofReal (1 / 8) * ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F n ω ∂completedLaw M) ∧
    ENNReal.ofReal (Real.exp lam - 1) * ∑ z ∈ (finite_cellIndex d L (-2)).toFinset,
        ∫⁻ ω, coreWeight (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F n (latticePt L z) ω *
          ((allBad M γ d₁ (latticePt L z) (G.top n) ((G.M : ℝ) ^ 2) (shellThreshold c₂ G.M)
            (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M) J).indicator 1 ω *
              viscousMeasure M ω none (cube 0 0)) ∂completedLaw M ≤
      ENNReal.ofReal (1 / 8) * ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F n ω ∂completedLaw M := by
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_ladder_step d hd hcstar.1
  obtain ⟨cA, C₂, γ₃, hcA, hC₂, hγ₃, H₃⟩ := exists_top_mass d hd cstar hcstar
  refine ⟨min γ₂ γ₃, lt_min hγ₂ hγ₃, fun d₁ hd₁ c₂ hc₂ lam hlam ↦ ?_⟩
  obtain ⟨c, G₀, Cl, hc, hG₀, hCl, H₂⟩ := H₂ d₁ hd₁
  obtain ⟨M₁, H₃⟩ := H₃ d₁ (d₁ + 4) (by lia) c₂ hc₂
  have ha0 : 0 ≤ Real.exp lam - 1 := by linarith [Real.add_one_le_exp lam]
  set c' : ℝ := c * min 1 (1 / (40 * c₂)) with hc'
  have hc'0 : 0 < c' := by positivity
  set Q : ℝ := (3 : ℝ) ^ (d * (d₁ + 4)) with hQ
  set B : ℝ := 1 + Real.sqrt C₂ / cA with hB
  set D : ℝ := 4 * (d₁ + 4) with hD
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 ((((eventually_mul_ladderSize_le hc₂ hc'0 (ε := 1 / 8) (by norm_num)
    ((Real.exp lam - 1) * (2 * Real.exp lam ^ 2 * Q ^ 2 * B * Cl)) 12).and
      (eventually_mul_ladderSize_le hc₂ hc'0 (ε := 1 / 2) (by norm_num) (Real.exp lam * Q) 0)).and
        (eventually_mul_ladderSize_le hc₂ one_pos (ε := 1 / 8) (by norm_num)
          ((Real.exp lam - 1) * (Real.sqrt C₂ / cA)) 0)).and
        ((tendsto_natCast_atTop_atTop.const_mul_atTop hc'0).eventually_ge_atTop
          (max G₀ (2 * D * (d * Real.log 3 + lam + 1)))))
  refine ⟨max (max M₁ M₂) (d₁ + 4), fun γ hγ hle M hM hrot G F hMG hs hs1 hF hFe n J L hn hL hJtop hJN hrung ↦ ?_⟩
  simp only [max_le_iff, le_min_iff] at hMG hle
  obtain ⟨⟨⟨hE1, hE2⟩, hE4⟩, hE5⟩ := hM₂ G.M hMG.1.2
  obtain ⟨hE3, hG2⟩ := max_le_iff.1 hE5
  obtain ⟨h2m, hmass⟩ := H₃ γ hγ hle.2 M hM hrot
  have hE : MeasurableSet[completedSigma M] (topEvent (d := d) γ c₂ d₁ (d₁ + 4) G.r G.M) :=
    ladderSigma_le M d₁ 0 _ _ (measurableSet_topEvent M γ c₂ (d₁ + 4) G.r G.M 0 le_rfl)
  have htop3 := ((eq_topScale_iff (d₁ := d₁) (C₀ := d₁ + 4) (r := G.r) (by lia) _).1 rfl).2.1
  obtain ⟨hΦ, habs⟩ := top_absorb M (a := ENNReal.ofReal (Real.exp lam - 1)) (G := G) (d₁ := d₁) (F := F) hcA hC₂ n
    hE h2m (hmass G.r G.M hMG.1.1)
  have hMN : G.M ≤ G.M * G.H := Nat.le_mul_of_pos_right _ (by simp [BlockGrid.H])
  have hKh : 0 ≤ shellThreshold c₂ G.M := Real.sqrt_nonneg _
  constructor
  · have hS0 := (ladderSize_pos c₂ G.M).le
    have hTj (j : ℕ) (hj : j ∈ Finset.Ico 1 J) := (sum_firstGood_le (κ := ENNReal.ofReal
        (Cl * ladderSize c₂ G.M ^ 12 * Real.exp (-(c' * G.M * j)))) (γ := γ) (c₂ := c₂)
      (Ke := (G.M : ℝ) ^ 2) (Kh := shellThreshold c₂ G.M) M (a := ENNReal.ofReal (Real.exp lam - 1))
      ENNReal.ofReal_ne_top hs hs1 (hMG.2.trans hMN) hF hFe n hL
      (hrung j (Finset.mem_Ico.1 hj).2) fun x hx W hW ↦
        (H₂ γ M hM hrot hle.1 x (G.top n) j ((hrung j (Finset.mem_Ico.1 hj).2).trans (by lia))
          _ _ (c' * G.M) hKh hE3 (rate_le hc hc₂ G.M).1 (rate_le hc hc₂ G.M).2).1
          (cube_subset_unit hx ((hrung j (Finset.mem_Ico.1 hj).2).trans htop3)) W hW).trans
            (mul_le_mul_right habs _)
    simp only [one_add_exp_sub hlam,
      rung_term_eq _ _ _ _ (mul_nonneg (zero_le_one.trans hCl) (pow_nonneg hS0 12))] at hTj
    refine (mul_le_mul_right (Finset.sum_le_sum hTj) _).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity, ← mul_assoc, ← ENNReal.ofReal_mul ha0]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [pow_zero, mul_one] at hE2
    refine (mul_le_mul_of_nonneg_left (rung_constants (by positivity) (by positivity) (by positivity)
      (Real.exp_pos _).le hE2 J) ha0).trans (le_trans (le_of_eq ?_) hE1)
    ring
  · have hTl := sum_allBad_le (a := ENNReal.ofReal (Real.exp lam - 1)) (F := F) (j := J) (d₁ := d₁) (γ := γ) (c₂ := c₂)
      (Ke := (G.M : ℝ) ^ 2) (Kh := shellThreshold c₂ G.M) M n (L := L) (K := G.r + n * G.M * G.H)
      (κ := ENNReal.ofReal (Real.exp (-(c' * G.M * J / 2)) * Real.sqrt C₂))
      (by rw [hL, BlockGrid.top]; push_cast; ring) (fun x hx ↦ by
        refine ((H₂ γ M hM hrot hle.1 x (G.top n) J (by lia) _ _ (c' * G.M) hKh hE3
          (rate_le hc hc₂ G.M).1 (rate_le hc hc₂ G.M).2).2 (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M) fun ω hω ↦ by
            rw [hJtop]; exact ladderShell_le_of_topEvent (cube_subset_unit hx htop3) hω).trans ?_
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg hC₂ (by norm_num)]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow h2m (by norm_num)) _) ENNReal.ofReal_ne_top
    have hnat : n ≤ G.r + n * G.M * G.H ∨ G.M = 0 := by
      rcases Nat.eq_zero_or_pos G.M with h | h
      · exact .inr h
      · refine .inl (le_trans ?_ (Nat.le_add_left _ _))
        rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h (by simp [BlockGrid.H]))
    have hM0 : G.M ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero, mul_zero] at hE3
      linarith
    have hmK : G.M ≤ G.r + n * G.M * G.H := by
      refine le_trans ?_ (Nat.le_add_left _ _)
      rw [mul_right_comm]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hn (by simp [BlockGrid.H]))
    rw [pow_zero, mul_one, one_mul] at hE4
    have hreal := last_constant (d := d) (mul_nonneg ha0 (Real.sqrt_nonneg C₂)) hcA
      (last_exponent_le (D := D) (c := c') (J := J) (K := (G.r + n * G.M * G.H : ℕ)) (n := n) (m := G.M)
        hlam (Nat.cast_nonneg _) (by rw [hD]; exact_mod_cast hJN) (e := d * Real.log 3) (by positivity)
        (by exact_mod_cast hnat.resolve_right hM0) (by exact_mod_cast hmK) hG2) hE4
    refine (mul_le_mul_right hTl _).trans (le_trans ?_ (mul_le_mul_right hΦ _))
    rw [one_add_exp_sub hlam, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8),
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ha0]
    exact ENNReal.ofReal_le_ofReal hreal

end ScalarMultifractal.One.Diff.Core
