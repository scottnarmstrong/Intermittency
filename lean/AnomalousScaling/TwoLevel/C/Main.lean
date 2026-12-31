module

public import AnomalousScaling.Interfaces.TwoLevel
import AnomalousScaling.TwoLevel.C.RateOne

/-!
# Theorem 9.2(c) from Theorem 9.2(a)

AZ `09-two-levels.tex:76-79,577-593`. Part (a) is used for the configuration with `h₃ = 0` and
`V = W'`, whose cutoff `L` is specified, at the smaller powers `N / 8`, `D / 8`; its constant for
`𝔇'` grows with the order, which is taken at `8 q_* p`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- Admissibility at a root is monotone in the degree bound, and only the asserted norms matter. -/
private theorem two_c_admissible_mono {d : ℕ} [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ}
    {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ} {D D' a : ℕ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B B' : ℝ≥0∞ → ℝ≥0∞} (hD : D ≤ D') (hB : ∀ q, B q ≤ B' q)
    (H : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D' a Y B' := by
  obtain ⟨hY, ι, hι, E, hE, hP, hn⟩ := H
  exact ⟨hY, ι, hι, E, fun α ↦ ⟨(hE α).1.trans hD, (hE α).2⟩,
    fun α ↦ ⟨(hP α).1.trans hD, (hP α).2⟩, fun q ↦ (hn q).trans (hB q)⟩

/-- **Theorem 9.2(c)** (`t.two.level(c)`), from part (a). -/
theorem two_level_c_of_if (hA : AnomalousScaling.Interfaces.TwoLevelAStmt) : AnomalousScaling.Interfaces.TwoLevelCStmt := by
  intro d _ hd cstar κ hcstar hκ Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX hreg J0 Nstar aStar sf s₀
    haStar hsf hsf' hs₀ hs₀'
  have hs32 : s₀ ≤ 1 / 32 := (hs₀'.trans_le (min_le_left _ _)).le
  obtain ⟨E₀A, HA⟩ := hA d hd cstar κ hcstar hκ Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX hreg J0
    Nstar 32 sf s₀ le_rfl hsf hsf' hs₀ hs₀'
  obtain ⟨E₀c, Hc⟩ := exists_two_level_c_of_rate_one d hd cstar κ hcstar hκ Cδ hCδ cT hcT ε₀ δcnt
    CX hε₀ hδcnt hCX J0 Nstar aStar s₀ haStar hs₀ hs32
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsl : 0 < s₀ * Real.log 3 := mul_pos hs₀ hlog
  -- part (a) is used at `N / 8`, `D / 8`
  set K := max ((E₀A + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))
    (4 * max (E₀A * κ / Real.log 3 + 20) (E₀A / Real.log 3 + 2)) with hK
  refine ⟨max E₀c (8 * (max K 0 + 1) * (s₀ * Real.log 3)), fun Estar N D hE hN1 hN2 hD ↦ ?_⟩
  have hNbig : 8 * (max K 0 + 1) < (N : ℝ) := by
    refine lt_of_mul_lt_mul_right ?_ hsl.le
    rw [← mul_assoc (N : ℝ)]
    have : (0 : ℝ) < max 1 (20 * Real.log 3 / κ) := lt_max_of_lt_left one_pos
    linarith only [(le_max_right _ _).trans hE, hN1, this]
  have hN8 : K < ((N / 8 : ℕ) : ℝ) := by
    have h : (N : ℝ) ≤ 8 * ((N / 8 : ℕ) : ℝ) + 7 := by
      exact_mod_cast (show N ≤ 8 * (N / 8) + 7 by omega)
    linarith only [h, hNbig, le_max_left K 0]
  have hNpos : 8 < N := by
    exact_mod_cast (show (8 : ℝ) < N by linarith only [hNbig, le_max_right K 0])
  obtain ⟨CtA, hCtA, HA⟩ := HA E₀A (N / 8) (D / 8) le_rfl
    (by
      have h := (le_max_left _ _).trans_lt hN8
      rw [div_lt_iff₀ hsl, ← mul_assoc] at h
      exact h)
    (by
      have h := (le_max_right _ _).trans_lt hN8
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
      exact h)
    (by omega)
  obtain ⟨Ctc, -, Hc⟩ := Hc Estar N D ((le_max_left _ _).trans hE) hN1 hN2 hD
  refine ⟨max CtA Ctc, hCtA.trans (le_max_left _ _), fun Ct hCt ↦ ?_⟩
  obtain ⟨CA, cA, hCA, hcA, HA⟩ := HA Ct ((le_max_left _ _).trans hCt)
  set Q : ℝ := 8 * (16 * ((D : ℝ) + 3)) with hQ
  set CA' := CA * max 1 (Real.sqrt Q) with hCA'
  have hCA0 : 0 ≤ CA := zero_le_one.trans hCA
  obtain ⟨C, cc, hC, hcc, Hc⟩ := Hc Ct ((le_max_right _ _).trans hCt) CA'
    (mul_nonneg hCA0 (zero_le_one.trans (le_max_left _ _)))
  refine ⟨C, min cA cc, hC, ⟨lt_min hcA.1 hcc.1, (min_le_left _ _).trans hcA.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨γA, hγA, HA⟩ := HA c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨γc, hγc, Hc⟩ := Hc c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min γA γc, ⟨lt_min hγA.1 hγc.1, (min_le_left _ _).trans hγA.2⟩, ?_⟩
  intro γ p hr M hM hrot h rs qs n h3 L' L m hs i Wz W'
  refine Hc γ p ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩ M hM hrot n h3 L' L m hs i ?_
  -- the configuration with `h₃ = 0` and `V = W'`
  have hs₃ : IsTwoScales n h J0 Nstar 0 L' L m := by
    obtain ⟨h1, h2, h3', h4, h5, h6, -, h8, h9⟩ := hs
    exact ⟨h1, h2, h3', h4, h5, h6, Or.inl rfl, by omega, by omega⟩
  have hv : i.1.2 - i.1.2 ∈ subcubeIndex d n (L' - ((0 : ℕ) : ℤ) - 2) (L' - 2) := by
    rw [sub_self]
    refine ⟨fun _ ↦ dvd_zero _, mem_openCubeSet_originCube_iff.2 fun _ ↦ ?_⟩
    have := zpow_pos (three_pos (α := ℝ)) (L' - 2)
    simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_zero]
    constructor <;> linarith only [this]
  obtain ⟨⟨Y₁, DD, _, _, h₁, hD₁, -, -, hae⟩, DD', h', hae'⟩ :=
    HA γ p ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩ M hM hrot n 0 L' L m hs₃ i i.1.2 hv
  -- the order `8 q_* p` is among those of part (a)
  set r : ℝ≥0∞ := ENNReal.ofReal (8 * (16 * ((D : ℝ) + 3)) * p) with hrdef
  have hp0 : 0 ≤ p := zero_le_two.trans hr.2.2.1
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hD8 : ((D / 8 : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.div_le_self D 8
  have hr1 : ENNReal.ofReal (16 * (((D / 8 : ℕ) : ℝ) + 3) * p) ≤ r :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hD8, hD0]) hp0)
  have hr2 : r ≤ ENNReal.ofReal (2 ^ 14 * ((N / 8 : ℕ) : ℝ) *
      (16 * (((D / 8 : ℕ) : ℝ) + 3)) * p) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp0)
    have hN1' : (1 : ℝ) ≤ ((N / 8 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N / 8 by omega)
    have h8 : (D : ℝ) ≤ 8 * ((D / 8 : ℕ) : ℝ) + 7 := by
      exact_mod_cast (show D ≤ 8 * (D / 8) + 7 by omega)
    have := mul_le_mul_of_nonneg_right hN1'
      (show (0 : ℝ) ≤ ((D / 8 : ℕ) : ℝ) + 3 by positivity)
    linarith only [this, h8, Nat.cast_nonneg (α := ℝ) (D / 8)]
  -- an asserted bound at the order `r` gives the one used by part (c)
  have hB : ∀ (P : Prop) [Decidable P] (q x : ℝ≥0∞),
      (q = r → P ∧ x ≤ ENNReal.ofReal (CA' * Real.sqrt (p * γ))) →
      (if P then x else ⊤) ≤ if q = r then ENNReal.ofReal (CA' * Real.sqrt (p * γ)) else ⊤ := by
    intro P _ q x H
    split_ifs with h1 h2 h2
    · exact (H h2).2
    · exact le_top
    · exact absurd (H h2).1 h1
    · exact le_rfl
  have hCAle : CA * Real.sqrt (p * γ) ≤ CA' * Real.sqrt (p * γ) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCA0 (le_max_left _ _)) (Real.sqrt_nonneg _)
  refine ⟨Y₁, DD, DD', fun Wr T hR hcentre hscale hroot ↦ ?_, ?_⟩
  · have hW : configWindow hs₃ i i.1.2 hv = Wr := by
      obtain ⟨⟨R, hR'⟩, y, l, hy⟩ := Wr
      change R = 1 at hR
      change y = latticePt n i.1.2 at hcentre
      change l = L' at hscale
      subst hR hcentre hscale
      simp only [configWindow, rootWindow, Nat.cast_zero, sub_zero]
      rfl
    have hspec := isSpecifiedCutoff_child hs₃ i.2 hv
    have key : ∀ Y : (ℤ → ShellField d) → ℝ≥0∞,
        IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p (D / 8) 16 hs₃ i i.1.2 hv Y
          (fun q ↦ if ENNReal.ofReal (16 * (((D / 8 : ℕ) : ℝ) + 3) * p) ≤ q ∧
              q ≤ ENNReal.ofReal (2 ^ 14 * ((N / 8 : ℕ) : ℝ) *
                (16 * (((D / 8 : ℕ) : ℝ) + 3)) * p)
            then ENNReal.ofReal (CA * Real.sqrt (p * γ)) else ⊤) →
        IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p (D / 4) 16 Y
          (fun q ↦ if q = r then ENNReal.ofReal (CA' * Real.sqrt (p * γ)) else ⊤) := by
      intro Y hY
      have H := hY.1 L T (hW ▸ hroot) (Or.inl hspec)
      rw [hW] at H
      refine two_c_admissible_mono (by omega) (fun q ↦ ?_) H
      exact hB _ q _ fun hq ↦ ⟨hq ▸ ⟨hr1, hr2⟩, ENNReal.ofReal_le_ofReal hCAle⟩
    refine ⟨key Y₁ h₁, key DD hD₁, two_c_admissible_mono (by omega) (fun q ↦ ?_)
      (h' Wr T hR hcentre hscale hroot)⟩
    refine hB _ q _ fun hq ↦ ⟨hq ▸ ⟨hr1, hr2⟩, hq ▸ ENNReal.ofReal_le_ofReal ?_⟩
    have hQ0 : 0 ≤ Q := by positivity
    rw [hrdef, ENNReal.toReal_ofReal (mul_nonneg hQ0 hp0), mul_assoc Q, Real.sqrt_mul hQ0,
      ← mul_assoc, hCA']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hCA0)
      (Real.sqrt_nonneg _)
  · filter_upwards [hae, hae'] with ω hω hω'
    exact ⟨fun ξ ↦ ⟨(hω ξ).1, (hω ξ).2.1⟩, hω'⟩

end AnomalousScaling.TwoLevel
