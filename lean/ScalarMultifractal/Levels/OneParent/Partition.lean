module

public import ScalarMultifractal.Levels.OneParent.Direction
public import ScalarMultifractal.Levels.OneParent.Masses
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Levels.OneParent.UpperNorm

/-!
# The partition sums of a relaxed eligible cell

Source: `sections/07-levels.tex:96-99, 109-127` (proof of Proposition 7.5). For a relaxed eligible cell `I` with a
good surface, the sums of the powers `μ(Q)/μ(I)` over the cells of `U` and of the good cell are `3^{-(d(q-1)+γq-x)L}`
up to a power of the loss `V`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.Surfaces
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

/-- **The energies of a relaxed eligible cell.** -/
theorem eligible_energy {M : ABKModel d} {ω : ℤ → ShellField d} {e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}} {Ξ : Finset (Vec d)}
    (hΞ : ∀ S : Set (Vec d), viscousMeasure M ω e S = ∑ ξ ∈ Ξ, slopeViscousMeasure M ω ξ S) (hne : Ξ.Nonempty) (hcard : Ξ.card ≤ d)
    {H : ℝ} {c : Vec d} {m : ℕ} (hc : cube c (4 - (m : ℤ)) ⊆ cube 0 0) (h : RelaxedEligible H (viscousMeasure M ω e) c m)
    {E : ℝ} (hE : E = ∑ ξ ∈ Ξ, meanEnergy M ω ξ c (-(m : ℤ))) :
    1 / 2 * (3 : ℝ) ^ (-(H * m)) * sigmaBar M 0 ≤ E ∧ (∀ ξ ∈ Ξ, meanEnergy M ω ξ c (4 - (m : ℤ)) ≤ 8 * E) ∧
      ∃ ξ ∈ Ξ, E ≤ d * meanEnergy M ω ξ c (-(m : ℤ)) := by
  have hσ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hc0 : cube c (-(m : ℤ)) ⊆ cube 0 0 := (chainA_cube_subset c (by omega)).trans hc
  have h1 := viscousMeasure_cube_eq hΞ hc0
  have h2 := viscousMeasure_cube_eq hΞ hc
  rw [← hE] at h1
  have hE0 : 0 ≤ E := by rw [hE]; exact Finset.sum_nonneg fun ξ _ ↦ meanEnergy_nonneg _ _ _ _ _
  have h3 : (0 : ℝ) < ((3 : ℝ) ^ (-(m : ℤ))) ^ d := by positivity
  refine ⟨?_, fun ξ hξ ↦ ?_, ?_⟩
  · have h4 := ENNReal.toReal_mono (measure_ne_top _ _) h.1
    rw [ENNReal.toReal_ofReal (by positivity), h1] at h4
    have h5 : ((3 : ℝ) ^ (-(m : ℤ))) ^ d ≤ 1 := pow_le_one₀ (by positivity) (zpow_le_one_of_nonpos₀ (by norm_num) (by lia))
    calc _ ≤ (sigmaBar M 0)⁻¹ * ((3 : ℝ) ^ (-(m : ℤ))) ^ d * E * sigmaBar M 0 := by gcongr
      _ = ((3 : ℝ) ^ (-(m : ℤ))) ^ d * E := by field_simp
      _ ≤ E := mul_le_of_le_one_left hE0 h5
  · have hK : (0 : ℝ) ≤ 2 * doublingConst d := by unfold doublingConst; positivity
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h.2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, h1, h2] at h4
    have e4 : ((3 : ℝ) ^ (4 - (m : ℤ))) ^ d = 81 ^ d * ((3 : ℝ) ^ (-(m : ℤ))) ^ d := by
      rw [← mul_pow, show (4 : ℤ) - m = 4 + -(m : ℤ) by ring, zpow_add₀ three_ne_zero]
      norm_num
    have h5 : ∑ ξ ∈ Ξ, meanEnergy M ω ξ c (4 - (m : ℤ)) ≤ 8 * E := by
      rw [e4, doublingConst] at h4
      have h6 : (0 : ℝ) < (sigmaBar M 0)⁻¹ * (81 ^ d * ((3 : ℝ) ^ (-(m : ℤ))) ^ d) := by positivity
      refine le_of_mul_le_mul_left (h4.trans_eq ?_) h6
      ring
    exact (Finset.single_le_sum (f := fun ξ ↦ meanEnergy M ω ξ c (4 - (m : ℤ))) (fun ξ _ ↦ meanEnergy_nonneg _ _ _ _ _) hξ).trans h5
  · obtain ⟨ξ, hξ, hmax⟩ := Ξ.exists_max_image (fun ξ ↦ meanEnergy M ω ξ c (-(m : ℤ))) hne
    refine ⟨ξ, hξ, ?_⟩
    rw [hE]
    refine (Finset.sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (meanEnergy_nonneg _ _ _ _ _)

/-! ### The exponents -/

omit [NeZero d] in
/-- The energy density cancels in the power of order `q`. -/
private theorem density_rpow_mul {E s q : ℝ} {L : ℕ} {a : ℤ} (hE : 0 < E) (hs : 0 ≤ s) (ha : a = -(L : ℤ)) :
    (((3 : ℝ) ^ a) ^ d / E) ^ q * (s * E) ^ q = (3 : ℝ) ^ (-(d * q * L)) * s ^ q := by
  rw [← Real.mul_rpow (by positivity) (by positivity), show ((3 : ℝ) ^ a) ^ d / E * (s * E) = ((3 : ℝ) ^ a) ^ d * s by field_simp,
    Real.mul_rpow (by positivity) hs, ha, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  congr 2
  push_cast
  ring

omit [NeZero d] in
/-- The upper sums: the powers of `3^L` and the losses. -/
private theorem upper_numbers {W V E s γ x q : ℝ} {K P L : ℕ} {a g : ℤ} (hW : 1 ≤ W) (hWV : W ≤ V) (hE : 0 < E) (hs : 0 ≤ s) (hx : 0 ≤ x) (hq : 0 < q)
    (hP : q ≤ P) (hdV : (d : ℝ) ≤ V) (ha : a = -(L : ℤ)) (hg : g ≤ L) (hsV : s ≤ V * (3 : ℝ) ^ (-(γ * L))) :
    (((3 : ℝ) ^ a) ^ d / E) ^ q * ((d : ℝ) ^ q * d * (((3 : ℝ) ^ g) ^ d * (W ^ K * (s * E) ^ q * (3 : ℝ) ^ (x * g)))) ≤
      V ^ (K + 2 * P + 1) * (3 : ℝ) ^ (-((d * (q - 1) + γ * q - x) * L)) := by
  have hV1 : 1 ≤ V := hW.trans hWV
  have hV0 : 0 < V := by linarith
  have h3 (t : ℝ) : 0 < (3 : ℝ) ^ t := by positivity
  have hg' : (g : ℝ) ≤ L := by exact_mod_cast hg
  have e1 := density_rpow_mul (d := d) (q := q) hE hs ha
  have h1 : s ^ q ≤ V ^ P * (3 : ℝ) ^ (-(γ * q * L)) := by
    refine (Real.rpow_le_rpow hs hsV hq.le).trans ?_
    rw [Real.mul_rpow hV0.le (h3 _).le, ← Real.rpow_mul (by norm_num), show -(γ * L) * q = -(γ * q * L) by ring]
    exact mul_le_mul_of_nonneg_right (rpow_le_pow_of_le hV1 hP) (h3 _).le
  have h2 : ((3 : ℝ) ^ g) ^ d ≤ (3 : ℝ) ^ ((d : ℝ) * L) := by
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have h4 : (3 : ℝ) ^ (x * g) ≤ (3 : ℝ) ^ (x * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have h5 : (d : ℝ) ^ q ≤ V ^ P := (Real.rpow_le_rpow (Nat.cast_nonneg _) hdV hq.le).trans (rpow_le_pow_of_le hV1 hP)
  have hsq : 0 ≤ s ^ q := Real.rpow_nonneg hs q
  calc _ = ((((3 : ℝ) ^ a) ^ d / E) ^ q * (s * E) ^ q) * ((d : ℝ) ^ q * d * (((3 : ℝ) ^ g) ^ d * (W ^ K * (3 : ℝ) ^ (x * g)))) := by ring
    _ = (3 : ℝ) ^ (-(d * q * L)) * s ^ q * ((d : ℝ) ^ q * d * (((3 : ℝ) ^ g) ^ d * (W ^ K * (3 : ℝ) ^ (x * g)))) := by rw [e1]
    _ ≤ (3 : ℝ) ^ (-(d * q * L)) * (V ^ P * (3 : ℝ) ^ (-(γ * q * L))) * (V ^ P * V * ((3 : ℝ) ^ ((d : ℝ) * L) * (V ^ K * (3 : ℝ) ^ (x * L)))) := by
        gcongr
    _ = V ^ (K + 2 * P + 1) * ((3 : ℝ) ^ (-(d * q * L)) * (3 : ℝ) ^ (-(γ * q * L)) * (3 : ℝ) ^ ((d : ℝ) * L) * (3 : ℝ) ^ (x * L)) := by ring
    _ = _ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2
        ring

omit [NeZero d] in
/-- The lower sum: the powers of `3^L` and the losses. -/
private theorem lower_numbers {W V E s γ y q X : ℝ} {K P L : ℕ} {a g g' : ℤ} (hW : 1 ≤ W) (hWV : W ≤ V) (hE : 0 < E) (hs : 0 < s) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hq : 0 < q) (hP : q ≤ P) (ha : a = -(L : ℤ)) (hg : (3 : ℝ) ^ ((L : ℤ) - g) ≤ V) (hgg : g ≤ g') (hsV : (3 : ℝ) ^ (-(γ * L)) ≤ V * s)
    (hX : (s * E) ^ q * (3 : ℝ) ^ (y * g) ≤ W ^ K * X) :
    (3 : ℝ) ^ (-((d * (q - 1) + γ * q - y) * L)) ≤ V ^ (K + P + d + 1) * ((((3 : ℝ) ^ a) ^ d / E) ^ q * (((3 : ℝ) ^ g') ^ d * X)) := by
  have hV1 : 1 ≤ V := hW.trans hWV
  have hV0 : 0 < V := by linarith
  have h3 (t : ℝ) : 0 < (3 : ℝ) ^ t := by positivity
  have hX0 : 0 ≤ X := by
    have h : 0 ≤ W ^ K * X := le_trans (by positivity) hX
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h
  have hgap : (3 : ℝ) ^ ((L : ℝ) - g) ≤ V := by
    rw [← Real.rpow_intCast] at hg
    push_cast at hg
    exact hg
  have e1 := density_rpow_mul (d := d) (q := q) hE hs.le ha
  have h1 : (3 : ℝ) ^ (-(γ * q * L)) ≤ V ^ P * s ^ q := by
    have h := Real.rpow_le_rpow (h3 _).le hsV hq.le
    rw [Real.mul_rpow hV0.le hs.le, ← Real.rpow_mul (by norm_num), show -(γ * L) * q = -(γ * q * L) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (rpow_le_pow_of_le hV1 hP) (by positivity))
  have hL : (3 : ℝ) ^ (L : ℝ) ≤ V * (3 : ℝ) ^ (g : ℝ) := by
    calc _ = (3 : ℝ) ^ ((L : ℝ) - g) * (3 : ℝ) ^ (g : ℝ) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ _ := by gcongr
  have h2 : (3 : ℝ) ^ ((d : ℝ) * L) ≤ V ^ d * ((3 : ℝ) ^ g') ^ d := by
    calc _ = ((3 : ℝ) ^ (L : ℝ)) ^ d := by rw [← Real.rpow_mul_natCast (by norm_num), mul_comm]
      _ ≤ (V * (3 : ℝ) ^ (g : ℝ)) ^ d := by gcongr
      _ ≤ (V * (3 : ℝ) ^ g') ^ d := by
          rw [Real.rpow_intCast]
          have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hgg
          gcongr
      _ = _ := mul_pow _ _ _
  have h4 : (3 : ℝ) ^ (y * L) ≤ V * (3 : ℝ) ^ (y * g) := by
    have h := Real.rpow_le_rpow (h3 _).le hL hy
    rw [Real.mul_rpow hV0.le (h3 _).le, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (L : ℝ), mul_comm (g : ℝ)] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (h3 _).le)
    exact (Real.rpow_le_rpow_of_exponent_le hV1 hy1).trans_eq (Real.rpow_one _)
  calc _ = (3 : ℝ) ^ (-(d * q * L)) * (3 : ℝ) ^ (-(γ * q * L)) * (3 : ℝ) ^ ((d : ℝ) * L) * (3 : ℝ) ^ (y * L) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        ring
    _ ≤ (3 : ℝ) ^ (-(d * q * L)) * (V ^ P * s ^ q) * (V ^ d * ((3 : ℝ) ^ g') ^ d) * (V * (3 : ℝ) ^ (y * g)) := by gcongr
    _ = V ^ (P + d + 1) * ((3 : ℝ) ^ g') ^ d * ((3 : ℝ) ^ (-(d * q * L)) * s ^ q) * (3 : ℝ) ^ (y * g) := by ring
    _ = V ^ (P + d + 1) * ((3 : ℝ) ^ g') ^ d * (((3 : ℝ) ^ a) ^ d / E) ^ q * ((s * E) ^ q * (3 : ℝ) ^ (y * g)) := by rw [← e1]; ring
    _ ≤ V ^ (P + d + 1) * ((3 : ℝ) ^ g') ^ d * (((3 : ℝ) ^ a) ^ d / E) ^ q * (V ^ K * X) := by
        refine mul_le_mul_of_nonneg_left (hX.trans ?_) (by positivity)
        gcongr
    _ = _ := by ring

omit [NeZero d] in
/-- The energy density of `I` compared with the numerical remainder. -/
private theorem tail_le_energy {M : ABKModel d} (hσ : ∀ i i' : ℤ, i ≤ i' → sigmaBar M i ≤ 2 * sigmaBar M i') {v : ℤ} (hv : v + 2 ≤ 0) {E T R : ℝ}
    (hE : 1 / 2 * R * sigmaBar M 0 ≤ E) (hR : 0 ≤ R) (hT : T ≤ 1 / 4 * R) : T ≤ E / sigmaBar M (v + 2) := by
  have h1 : 0 < sigmaBar M (v + 2) := (Annealed.sigmaBar M _).2
  rw [le_div_iff₀ h1]
  calc _ ≤ 1 / 4 * R * (2 * sigmaBar M 0) := mul_le_mul hT (hσ _ _ hv) h1.le (by positivity)
    _ ≤ E := by linarith

/-- **The upper partition sums.** -/
theorem exists_upper_partition (d : ℕ) [NeZero d] (hd : 2 ≤ d) {q : ℝ} (hq : 1 / 2 ≤ q) : ∃ K : ℕ, ∀ (M : ABKModel d) (ω : ℤ → ShellField d)
    (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (H : ℝ) (c : Vec d) (m j : ℕ), j ≤ m → cube c (4 - (m : ℤ)) ⊆ cube 0 0 →
    RelaxedEligible H (viscousMeasure M ω e) c m → childScale m + 2 ≤ boxScale d m → ∀ (Cδ W V β₂ x γ : ℝ) (N : ℕ), 3 ≤ W → W ≤ V → (d : ℝ) ≤ W →
    0 ≤ x → x ≤ 1 / 3 → (N : ℝ) + 1 ≤ W → 8 * ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d ≤ W →
    (∀ (k₀ i : ℤ) (w : Fin d → ℤ), childScale m ≤ k₀ → childScale m ≤ i → i ≤ 0 → latticePt k₀ w ∈ cube 0 0 →
      1 + homogErrorS (1 / 32) 1 (latticePt k₀ w) i (fun y ↦ coeffField M.nu 0 ω y -
        volumeAverageMat (cube (latticePt k₀ w) i) (shellBand ω i 0)) (sigmaBar M i) ≤ W) →
    HolderTest M β₂ m ω →
    ((5 / 6 : ℝ) ^ N * ((3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(childScale m : ℝ) / 2))) ^ 2 ≤ 1 / 4 * (3 : ℝ) ^ (-(H * m)) →
    (∀ i i' : ℤ, i ≤ i' → sigmaBar M i ≤ 2 * sigmaBar M i') →
    sigmaBar M (childScale m + 2) ≤ V * (3 : ℝ) ^ (-(γ * parentDepth m)) * sigmaBar M (boxScale d m + 2) →
    (∀ z ∈ nearCells c m j, ∀ r < N, ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (childScale m - r) (Pi.single a 1) (2 * q) 0
      (boxWindow (boxScale d m) z) ω ≤ ENNReal.ofReal (W * (3 : ℝ) ^ (x * ((boxScale d m + 2 - childScale m : ℤ) + r)))) →
    ∀ (hnv : childScale m ≤ boxScale d m) (z : Fin d → ℤ), |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 5 * (3 : ℝ) ^ boxScale d m →
      ∑ i ∈ (lowCellsOf_finite hnv z).toFinset, ((viscousMeasure M ω e (cube (latticePt (childScale m) i) (childScale m))).toReal /
        (viscousMeasure M ω e (cube c (-(m : ℤ)))).toReal) ^ q ≤ V ^ K * (3 : ℝ) ^ (-((d * (q - 1) + γ * q - x) * parentDepth m)) := by
  obtain ⟨K, HU⟩ := exists_upper_near d hd (p := 2 * q) (by linarith)
  obtain ⟨P, hP⟩ := exists_nat_ge q
  refine ⟨K + 2 * P + 1, fun M ω e H c m j hj hc hel hnv2 Cδ W V β₂ x γ N hW hWV hdW hx0 hx hN hvol hvar hH ht hσ hσV hfl hnv z hz ↦ ?_⟩
  obtain ⟨Ξ, hne, hcard, hunit, hΞ⟩ := exists_slopes e
  have hΞ := hΞ M ω
  obtain ⟨hE1, hE2, -⟩ := eligible_energy hΞ hne hcard hc hel rfl
  set E := ∑ ξ ∈ Ξ, meanEnergy M ω ξ c (-(m : ℤ)) with hE
  have hσ0 : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hσv : 0 < sigmaBar M (boxScale d m + 2) := (Annealed.sigmaBar M _).2
  have hσn : 0 < sigmaBar M (childScale m + 2) := (Annealed.sigmaBar M _).2
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE1
  have hv : boxScale d m + 4 ≤ -(m : ℤ) + 2 := by have := boxScale_le d m; have := testCutoff_add_two_le (show 1 ≤ d by omega) m; omega
  have hzn : z ∈ nearCells c m j := mem_nearCells_iff.2 (hz.trans (by gcongr; norm_num))
  have hzD : cube (latticePt (boxScale d m) z) (boxScale d m) ⊆ cube 0 0 := (cube_subset_of_mem_nearCells (by omega) hj hzn (by omega)).trans hc
  have hc0 : cube c (-(m : ℤ)) ⊆ cube 0 0 := (chainA_cube_subset c (by omega)).trans hc
  have hq0 : 0 < q := by linarith
  refine (sum_mass_le hΞ hcard hc0 hE0 hE hnv z hzD hq0 (B := W ^ K * (sigmaBar M (childScale m + 2) / sigmaBar M (boxScale d m + 2) * E) ^ q *
    (3 : ℝ) ^ (x * (boxScale d m - childScale m : ℤ))) (by positivity) fun ξ hξ ↦ ?_).trans ?_
  · have h := HU M ω ξ c m j (hunit ξ hξ) hj hc (childScale m) (childScale m) le_rfl hnv2 Cδ W E β₂ x N hW hE0 hx0 hx hN hvar ?_ hH
      (tail_le_energy hσ (by omega) hE1 (by positivity) ht) hfl z hz
    · rwa [mul_div_cancel_left₀ q two_ne_zero] at h
    · calc _ ≤ ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d * (8 * E) := by gcongr; exact hE2 ξ hξ
        _ = 8 * ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d * E := by ring
        _ ≤ _ := by gcongr
  · refine upper_numbers (by linarith) hWV hE0 (div_nonneg hσn.le hσv.le) hx0 hq0 hP (hdW.trans hWV) (by unfold childScale; ring)
      (by unfold childScale; omega) ((div_le_iff₀ hσv).2 hσV)

/-- **The lower partition sum.** -/
theorem exists_lower_partition (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ∃ K₃ : ℕ, ∀ {q cp : ℝ}, 1 / 2 ≤ q → 0 < cp → ∃ K : ℕ,
    ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (e' : Vec d) (H : ℝ) (c : Vec d) (m j : ℕ), j ≤ m →
    cube c (4 - (m : ℤ)) ⊆ cube 0 0 → RelaxedEligible H (viscousMeasure M ω e) c m → ∀ (k : ℤ) (y₀ : Fin d → ℤ),
    c = latticePt (-(m : ℤ)) y₀ → 2 ≤ m → ∀ (Δ b : ℕ) (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d)),
    0 < Δ → 2 * (b : ℤ) + 20 ≤ k → 0 < lowT Δ k → childScale m + 5 ≤ boxScale d m - k → ∀ (Cδ W V β₂ x y γ : ℝ) (N : ℕ),
    3 ≤ W → W ≤ V → (d : ℝ) ≤ W → 0 ≤ x → x ≤ 1 / 3 → 0 ≤ y → y ≤ 1 → (N : ℝ) + 1 ≤ W →
    8 * ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d ≤ W →
    (∀ (k₀ i : ℤ) (w : Fin d → ℤ), childScale m ≤ k₀ → childScale m ≤ i → i ≤ 0 → latticePt k₀ w ∈ cube 0 0 →
      1 + homogErrorS (1 / 32) 1 (latticePt k₀ w) i (fun y ↦ coeffField M.nu 0 ω y -
        volumeAverageMat (cube (latticePt k₀ w) i) (shellBand ω i 0)) (sigmaBar M i) ≤ W) →
    HolderTest M β₂ m ω →
    ((5 / 6 : ℝ) ^ N * ((3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(childScale m : ℝ) / 2))) ^ 2 ≤ 1 / 4 * (3 : ℝ) ^ (-(H * m)) →
    (∀ z ∈ nearCells c m j, ∀ r < N, ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (boxScale d m - k - r) (Pi.single a 1) 4 0
      (boxWindow (boxScale d m) z) ω ≤ ENNReal.ofReal (W * (3 : ℝ) ^ (x * ((boxScale d m + 2 - (boxScale d m - k) : ℤ) + r)))) →
    (∀ z ∈ nearCells c m j, ∀ u : H1Function (cube (latticePt (boxScale d m) z) (boxScale d m + 1)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u 0 →
      ∀ᵐ x ∂volume.restrict (cube (latticePt (boxScale d m) z) (boxScale d m)),
        |u.toFun x - volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun| ≤
          W * normalizedL2On (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (fun x ↦ u.toFun x -
            volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun)) →
    (∀ i i' : ℤ, i ≤ i' → sigmaBar M i ≤ 2 * sigmaBar M i') → sigmaBar M (2 - (m : ℤ)) ≤ W * sigmaBar M (boxScale d m + 1) →
    (3 : ℝ) ^ (-(γ * parentDepth m)) * sigmaBar M (boxScale d m + 2) ≤ V * sigmaBar M (childScale m) →
    (3 : ℝ) ^ ((parentDepth m : ℤ) - (boxScale d m - k - childScale m)) ≤ V →
    (∀ z ∈ nearCells c m j, volume (cellBadRegion (boxScale d m) k Δ good z ω) ≤
      (1 / 3) ^ lowT Δ k * volume (cube (latticePt (boxScale d m) z) (boxScale d m))) →
    W ^ K₃ * (3 : ℝ) ^ (x * k) * (2 * d * (3 : ℝ) ^ (-lowS k) + (1 / 3) ^ lowT Δ k) ≤ 1 / 25 →
    (∀ l : ℤ, boxScale d m - k ≤ l → ∀ hnl : childScale m + 2 ≤ l + 2, l + 2 ≤ boxScale d m →
      ENNReal.ofReal (W⁻¹ * (3 : ℝ) ^ (y * (l + 2 - childScale m : ℤ))) ≤ structureFn M e' (2 * q) (l + 2) (childScale m) hnl) →
    (∀ z ∈ nearCells c m j, ∀ ξ (l : ℤ) (hnl : childScale m ≤ l) (j : Fin d → ℤ), boxScale d m - k ≤ l → l + 2 + b ≤ boxScale d m →
      cube (latticePt l j) (l + 2 + b) ⊆ cube (latticePt (boxScale d m) z) (boxScale d m) → ω ∈ good l j →
        CellAlternative M ω e' ξ (2 * q) cp b hnl j) →
    ∃ z : Fin d → ℤ, |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 5 * (3 : ℝ) ^ boxScale d m ∧
      ∃ (l : ℤ) (i : Fin d → ℤ) (hnl : childScale m ≤ l), boxScale d m - k ≤ l ∧ l + 2 + b ≤ boxScale d m ∧
        cube (latticePt l i) (l + 2 + b) ⊆ cube (latticePt (boxScale d m) z) (boxScale d m) ∧
        (3 : ℝ) ^ (-((d * (q - 1) + γ * q - y) * parentDepth m)) ≤ V ^ K * ∑ i ∈ (lowCellsOf_finite hnl i).toFinset,
          ((viscousMeasure M ω e (cube (latticePt (childScale m) i) (childScale m))).toReal /
            (viscousMeasure M ω e (cube c (-(m : ℤ)))).toReal) ^ q := by
  obtain ⟨K₃, HL⟩ := exists_lower_near d hd
  refine ⟨K₃, fun {q cp} hq hcp ↦ ?_⟩
  obtain ⟨K, HL⟩ := HL (p := 2 * q) (by linarith) hcp
  obtain ⟨P, hP⟩ := exists_nat_ge q
  refine ⟨K + P + d + 1, fun M ω e e' H c m j hj hc hel k y₀ hcy hm2 Δ b good hΔ hk hT hn Cδ W V β₂ x y γ N hW hWV hdW hx0 hx hy hy1 hN hvol hvar hH ht hfl
    hcell hσ hσW hσV hgap hbad hnum hS halt ↦ ?_⟩
  obtain ⟨Ξ, hne, hcard, hunit, hΞ⟩ := exists_slopes e
  have hΞ := hΞ M ω
  obtain ⟨hE1, hE2, ξ, hξ, hE3⟩ := eligible_energy hΞ hne hcard hc hel rfl
  set E := ∑ ξ ∈ Ξ, meanEnergy M ω ξ c (-(m : ℤ)) with hE
  have hσ0 : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hσv : 0 < sigmaBar M (boxScale d m + 2) := (Annealed.sigmaBar M _).2
  have hσn : 0 < sigmaBar M (childScale m) := (Annealed.sigmaBar M _).2
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE1
  have hv : boxScale d m + 4 ≤ -(m : ℤ) + 2 := by have := boxScale_le d m; have := testCutoff_add_two_le (show 1 ≤ d by omega) m; omega
  have hc0 : cube c (-(m : ℤ)) ⊆ cube 0 0 := (chainA_cube_subset c (by omega)).trans hc
  have hq0 : 0 < q := by linarith
  obtain ⟨z, hz, l, i, hl, hlv, hsub, h⟩ := HL M ω e' ξ c m j (hunit ξ hξ) hj hc (childScale m) k y₀ hcy hm2 (by unfold childScale; omega) Δ b good hΔ hk hT hn
    Cδ W E β₂ x y N hW hE0 hx0 hx hy hN hvar (by
      calc _ ≤ ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d * (8 * E) := by gcongr; exact hE2 ξ hξ
        _ = 8 * ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d * E := by ring
        _ ≤ _ := by gcongr) hH
    (tail_le_energy hσ (by omega) hE1 (by positivity) ht) hfl hcell hσ hσW (hE3.trans (mul_le_mul_of_nonneg_right hdW (meanEnergy_nonneg _ _ _ _ _)))
    hbad hnum hS fun z hz ↦ halt z hz ξ
  rw [mul_div_cancel_left₀ q two_ne_zero] at h
  have hnl : childScale m ≤ l := by omega
  have hzn : z ∈ nearCells c m j := mem_nearCells_iff.2 (hz.trans (by gcongr; norm_num))
  have hzD : cube (latticePt (boxScale d m) z) (boxScale d m) ⊆ cube 0 0 := (cube_subset_of_mem_nearCells (by omega) hj hzn (by omega)).trans hc
  have hlD : cube (latticePt l i) l ⊆ cube 0 0 := ((chainA_cube_subset _ (by omega)).trans hsub).trans hzD
  refine ⟨z, hz, l, i, hnl, hl, hlv, hsub, ?_⟩
  refine (lower_numbers (a := childScale m - -(m : ℤ)) (g' := l - childScale m) (by linarith) hWV hE0 (div_pos hσn hσv) hy hy1 hq0 hP (by unfold childScale; ring) hgap (by omega)
    (by rw [← mul_div_assoc, le_div_iff₀ hσv]; exact hσV) h).trans ?_
  have hV0 : 0 < V := by linarith
  exact mul_le_mul_of_nonneg_left (le_sum_mass hΞ hc0 hE0 hE hnl i hlD hq0 hξ) (by positivity)

end ScalarMultifractal.Levels.OneParent
