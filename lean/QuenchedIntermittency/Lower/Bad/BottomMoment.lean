module

public import QuenchedIntermittency.Lower.Cells.Good
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
import QuenchedIntermittency.Ext.Window.Growth
import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.Tree.PressureRange
import IntermittentField.Exponents.Second.Step
import QuenchedIntermittency.Moments.Scales.Near.Main
import QuenchedIntermittency.Window.Lower.Main.Maximal

/-! # The failure tail for the bottom moment test

Step 3 of Theorem 3.1 bounds the failure probability of (B2) by
`1/1000` using Proposition 5.4(a), Lemma 5.5(b), and Markov's inequality (`05-lower.tex:32`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency

private theorem qilowB_bottom_moment_from_tail {d : ℕ} [NeZero d] (M : ABKModel d)
    {p A B Cδ K₂ : ℝ} {e' : Vec d} {n l : ℤ} (hl : n + 5 ≤ l) (zQ uJ : Fin d → ℤ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : structureFn M e' p (l - 3) n (by omega) ≤
      ENNReal.ofReal (B ^ p) * structureFn M e' p (l + 2) n (by omega))
    (hK₂ : ((1000 : ℝ) * d) * (A * B) ^ p ≤ K₂ ^ p)
    (htail : ∀ (I : Type) [Fintype I] [Nonempty I] (v : I → Window d), (∀ j, (v j).scale = l - 3) →
      M.P.toMeasure {ω | (d : ℝ≥0∞) * ENNReal.ofReal (A ^ p) *
        structureFn M e' p (l - 3) n (by omega) / (1 / 1000) <
        (∑ j, ∑ i : Fin d, AnomalousScaling.Weighted.flatObservable (sigmaBar M) Cδ M.nu n
          (Pi.single i 1) p (l + 2) (v j) ω) / Fintype.card I} ≤ 1 / 1000) :
    M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K₂ l (by omega) zQ uJ} ≤ 1 / 1000 := by
  let S := lowFarIndex l zQ uJ
  have hS : S.Finite := (lowCellsOf_finite (by omega : l - 5 ≤ l) zQ).subset fun _ hu ↦ hu.1
  by_cases hn : S.Nonempty
  · let : Fintype S := hS.fintype
    let : Nonempty S := Set.nonempty_coe_sort.2 hn
    have H := htail S (fun u ↦ lowWindow l u) (fun _ ↦ rfl)
    refine (measure_mono ?_).trans H
    intro ω hω
    change ¬ LowBottomTwo M ω e' p n Cδ K₂ l _ zQ uJ at hω
    change _ < (∑ u : S, lowFlatSum M ω Cδ n p l u) / (Fintype.card S : ℝ≥0∞)
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← finsum_eq_sum_of_fintype,
      finsum_set_coe_eq_finsum_mem]
    refine lt_of_le_of_lt ?_ (not_le.1 hω)
    rw [show (1 / 1000 : ℝ≥0∞) = 1000⁻¹ by simp, div_eq_mul_inv, inv_inv]
    calc
      _ ≤ ((d : ℝ≥0∞) * ENNReal.ofReal (A ^ p) *
          (ENNReal.ofReal (B ^ p) * structureFn M e' p (l + 2) n (by omega))) * 1000 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs bot_le) bot_le
      _ ≤ _ := by
        rw [show ((d : ℝ≥0∞) * ENNReal.ofReal (A ^ p) *
            (ENNReal.ofReal (B ^ p) * structureFn M e' p (l + 2) n (by omega))) * 1000 =
            (1000 * d) * (ENNReal.ofReal (A ^ p) * ENNReal.ofReal (B ^ p)) *
              structureFn M e' p (l + 2) n (by omega) by ac_rfl,
          ← ENNReal.ofReal_ofNat (n := 1000), ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK₂) le_rfl
  · have he : lowFarIndex l zQ uJ = ∅ := Set.not_nonempty_iff_eq_empty.1 hn
    simp [LowBottomTwo, he]

private theorem qilowB_bottom_moment_with_window_bounds {d : ℕ} [NeZero d]
    {cstar κ Cδ ca cb A B D : ℝ} (hCδ : 1 ≤ Cδ)
    (hca : 0 < ca) (hca₁ : ca ≤ 1) (hcb : 0 < cb) (hA : 1 ≤ A) (hB : 1 ≤ B) (hD : 1 ≤ D)
    {P : ℝ → Prop} {G : ABKModel d → ℤ → ℝ → Prop}
    (hDpow : ∀ p, P p → (1000 : ℝ) * d ≤ D ^ p)
    (HA : ∀ R ≥ (0 : ℝ), ∃ γa > (0 : ℝ),
      ∀ {γ p : ℝ}, 0 < γ → γ ≤ γa → P p → p ≤ ca * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R / blockLength κ γ → G M n p →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ l : ℤ, ∀ hl : n + 5 ≤ l,
      ∀ (I : Type) [Fintype I] [Nonempty I] (v : I → Window d), (∀ j, (v j).scale = l - 3) →
        M.P.toMeasure {ω | (d : ℝ≥0∞) * ENNReal.ofReal (A ^ p) *
          structureFn M e' p (l - 3) n (by omega) / (1 / 1000) <
          (∑ j, ∑ i : Fin d, AnomalousScaling.Weighted.flatObservable (sigmaBar M) Cδ M.nu n
            (Pi.single i 1) p (l + 2) (v j) ω) / Fintype.card I} ≤ 1 / 1000)
    (HB : ∀ R ≥ (0 : ℝ), ∃ γb > (0 : ℝ),
      ∀ {γ p : ℝ}, 0 < γ → γ ≤ γb → P p → p ≤ cb * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      5 ≤ blockLength κ γ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R / blockLength κ γ → G M n p →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ l : ℤ, ∀ hl : n + 5 ≤ l,
        structureFn M e' p (l - 3) n (by omega) ≤
          ENNReal.ofReal (B ^ p) * structureFn M e' p (l + 2) n (by omega)) :
    ∃ Cδ c K₂ : ℝ, 1 ≤ Cδ ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ K₂ ∧
      ∀ R ≥ (0 : ℝ), ∃ γ₀ > (0 : ℝ),
        ∀ {γ p : ℝ}, 0 < γ → γ ≤ γ₀ → P p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        5 ≤ blockLength κ γ → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R / blockLength κ γ → G M n p →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ (l : ℤ) (hl : n + 5 ≤ l) (zQ uJ : Fin d → ℤ),
          M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K₂ l (by omega) zQ uJ} ≤ 1 / 1000 := by
  refine ⟨Cδ, min ca cb, D * (A * B), hCδ, lt_min hca hcb, (min_le_left ..).trans hca₁,
    one_le_mul_of_one_le_of_one_le hD (one_le_mul_of_one_le_of_one_le hA hB), fun R hR ↦ ?_⟩
  obtain ⟨γa, hγa, HA⟩ := HA R hR
  obtain ⟨γb, hγb, HB⟩ := HB R hR
  refine ⟨min γa γb, lt_min hγa hγb, ?_⟩
  intro γ p hγ hγmax hp hpc hh M hM hrot hrd n hρ hG e' he' l hl zQ uJ
  have ha := HA hγ (hγmax.trans (min_le_left ..)) hp
    (hpc.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))) M hM hrot n hρ hG e' he' l hl
  have hb := HB hγ (hγmax.trans (min_le_right ..)) hp
    (hpc.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))) hh M hM hrot hrd n hρ hG e' he' l hl
  refine qilowB_bottom_moment_from_tail M hl zQ uJ (zero_le_one.trans hA) (zero_le_one.trans hB) hb ?_ ha
  rw [Real.mul_rpow (zero_le_one.trans hD) (by positivity)]
  exact mul_le_mul_of_nonneg_right (hDpow p hp) (Real.rpow_nonneg (by positivity) _)

private theorem qilowB_five_scale_gap (l : ℤ) : |l - 3 - (l + 2)| = 5 := by
  rw [show l - 3 - (l + 2) = -5 by omega, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 5)]

/-- The probability that (B2) fails for a fixed choice of the deterministic
cell `J` is at most `1/1000`. The two structure-function scales differ by five,
and the near-scale estimate applies when the block length is at least five. -/
theorem qilowB_bottom_moment (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Cδ c K₂ : ℝ, 1 ≤ Cδ ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ K₂ ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₀ > (0 : ℝ),
        ∀ {γ p : ℝ}, 0 < γ → γ ≤ γ₀ → 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        5 ≤ blockLength κ γ → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ (l : ℤ) (hl : n + 5 ≤ l) (zQ uJ : Fin d → ℤ),
          M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K₂ l (by omega) zQ uJ} ≤ 1 / 1000 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cδ, ca, A, hCδ, hca, hca₁, hA, HA⟩ := Window.qiwinlowB_maximal_sum d hd cstar hcstar κ hκ
  obtain ⟨cb, B, hcb, _, hB, HB⟩ := Moments.qiscaleB_near d hd hcstar hκ
  let D := Real.sqrt (1000 * (d : ℝ))
  have hD : 1 ≤ D := Real.one_le_sqrt.2 (by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith)
  have hDpow (p : ℝ) (hp : 2 ≤ p) : 1000 * (d : ℝ) ≤ D ^ p := by
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 1000 * d by positivity)]
    exact (Real.rpow_natCast D 2).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hD hp)
  have H := qilowB_bottom_moment_with_window_bounds (G := fun _ _ _ ↦ True)
    hCδ hca hca₁ hcb hA hB hD hDpow
    (fun R hR ↦ by
      obtain ⟨γa, hγa, _, HA⟩ := HA R hR
      refine ⟨γa, hγa, ?_⟩
      intro γ p hγ hγa hp hpc M hM hrot n hρ _ e' he' l hl I _ _ v hv
      exact (HA γ hγ hγa M hM hrot p hp hpc n hρ e' he' (l - 3) (by omega) (l + 2) (by omega)).2
        I v hv (η := 1 / 1000) (by norm_num) (by norm_num))
    (fun R hR ↦ by
      obtain ⟨γb, hγb, HB⟩ := HB R hR
      refine ⟨γb, hγb.1, ?_⟩
      intro γ p hγ hγb hp hpc hh M hM hrot hrd n hρ _ e' he' l hl
      exact (HB ⟨hγ, hγb, hp, hpc⟩ M hM hrot hrd n hρ e' he' (l - 3) (l + 2)
        (by omega) (by omega) ((qilowB_five_scale_gap l).symm ▸ hh)).2)
  simpa only [true_implies] using H

/-- The bottom moment test below order two, with the factor `1000d` from *The multifractal structure*. -/
theorem qilowB_bottom_moment_of_growth (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Cδ c K₂ : ℝ, 1 ≤ Cδ ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ K₂ ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₀ > (0 : ℝ),
        ∀ {γ p : ℝ}, 0 < γ → γ ≤ γ₀ → 1 ≤ p → p < 2 → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        5 ≤ blockLength κ γ → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
        (∀ (u : Vec d), Book.Ch02.vecNorm u = 1 →
          ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r (3 / 2) b) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ (l : ℤ) (hl : n + 5 ≤ l) (zQ uJ : Fin d → ℤ),
          M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K₂ l (by omega) zQ uJ} ≤ 1 / 1000 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cδ, ca, A, hCδ, hca, hca₁, hA, HA⟩ := Window.qiwinlowB_maximal_sum_of_growth d hd cstar hcstar κ hκ
  obtain ⟨cb, B, hcb, _, hB, HB⟩ := Moments.qiscaleB_near_of_growth d hd hcstar hκ
  let D := 1000 * (d : ℝ)
  let G (M : ABKModel d) (n : ℤ) (p : ℝ) :=
    ∀ (u : Vec d), Book.Ch02.vecNorm u = 1 →
      ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r (3 / 2) b
  have hD : 1 ≤ D := by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    dsimp [D]
    linarith
  have H := qilowB_bottom_moment_with_window_bounds (G := G) (P := fun p ↦ 1 ≤ p ∧ p < 2)
    hCδ hca hca₁ hcb hA hB hD
    (fun p hp ↦ (Real.rpow_one D).ge.trans (Real.rpow_le_rpow_of_exponent_le hD hp.1))
    (fun R hR ↦ by
      obtain ⟨γa, hγa, _, HA⟩ := HA R hR
      refine ⟨γa, hγa, ?_⟩
      intro γ p hγ hγa hp hpc M hM hrot n hρ hG e' he' l hl I _ _ v hv
      exact (HA γ hγ hγa M hM hrot p hp.1 hpc n hρ
        (fun i ↦ hG _ (extwo_vecNorm_single i)) e' he' (l - 3) (by omega) (l + 2) (by omega)).2
        I v hv (η := 1 / 1000) (by norm_num) (by norm_num))
    (fun R hR ↦ by
      obtain ⟨γb, hγb, HB⟩ := HB R hR
      refine ⟨γb, hγb.1, ?_⟩
      intro γ p hγ hγb hp hpc hh M hM hrot hrd n hρ hG e' he' l hl
      exact (HB ⟨hγ, hγb, hp.1, hpc⟩ M hM hrot hrd n hρ
        (fun _ u hu r b ↦ qwindow_almostMonotone_mono (by norm_num) (hG u hu r b)) e' he' (l - 3) (l + 2)
        (by omega) (by omega) ((qilowB_five_scale_gap l).symm ▸ hh)).2)
  simpa only [and_imp, G] using H

/-- The bottom moment test below the order two, with AZ's growth law in place of the growth premise. -/
theorem qilowB_bottom_moment_lt_two (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Cδ K₂ : ℝ, 1 ≤ Cδ ∧ 1 ≤ K₂ ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₀ > (0 : ℝ),
        ∀ {γ p : ℝ}, 0 < γ → γ ≤ γ₀ → 1 ≤ p → p < 2 → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ (l : ℤ) (hl : n + 5 ≤ l) (zQ uJ : Fin d → ℤ),
          M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K₂ l (by omega) zQ uJ} ≤ 1 / 1000 := by
  obtain ⟨Cδ, c, K₂, hCδ, hc, -, hK₂, H⟩ := qilowB_bottom_moment_of_growth d hd hcstar hκ
  obtain ⟨ca, hca, -, HA⟩ := qwindow_almostMonotone d hd hcstar hκ
  refine ⟨Cδ, K₂, hCδ, hK₂, fun R hR ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, H⟩ := H R hR
  obtain ⟨γ₂, hγ₂, HA⟩ := HA R
  obtain ⟨γ₃, hγ₃, H₃⟩ := qwindow_order_le_two hκ.1 (lt_min hc hca)
  obtain ⟨γ₄, hγ₄, -, H₄⟩ := Range.exists_block_length_threshold hκ.1 5 one_pos 0 one_pos
  refine ⟨min γ₁ (min γ₂ (min γ₃ γ₄)), lt_min hγ₁ (lt_min hγ₂.1 (lt_min hγ₃.1 hγ₄)), ?_⟩
  intro γ p hγ hle hp hp₂ M hM hrot n hmol
  simp only [le_min_iff] at hle
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hle
  have hhcast : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hh : 5 ≤ blockLength κ γ := by
    rw [← hhcast]
    exact_mod_cast (H₄ γ hγ h₄ _ hhcast).1
  have hh₀ : (0 : ℝ) ≤ blockLength κ γ := by exact_mod_cast (show 0 ≤ blockLength κ γ by omega)
  have hpc := H₃ γ hγ h₃ p hp₂.le
  exact H hγ h₁ hp hp₂ (hpc.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))) hh M hM hrot hM.2.2
    n hmol (HA ⟨hγ, h₂, hp, hpc.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))⟩ M hM hrot n hmol)

end QuenchedIntermittency
