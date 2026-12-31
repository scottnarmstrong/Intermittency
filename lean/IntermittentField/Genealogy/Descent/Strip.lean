module

public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.TwoLevel.Defs.Box
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The strip bound (`e.gen.strip`, `06:41`)

If `x` has density at most `K / |□_k|` on `□_k` and `l ≤ k`, then `x` and `x + r` lie in different
cells of scale `l` (with `x + r ∈ □_k`) with probability at most `d K |r|_∞ 3^{-l}`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- One coordinate: if `y, y + ρ ∈ (-H/2, H/2)`, `H = L N`, and `y/L`, `(y+ρ)/L` round differently, then `y` lies in
the interval of length `|ρ|` ending at a threshold `L (j - 1/2)`, one of at most `N` thresholds. -/
private theorem gndesc_strip_coord {L : ℝ} (hL : 0 < L) (N : ℕ) {y ρ : ℝ}
    (hy : -(L * N / 2) < y ∧ y < L * N / 2) (hy' : -(L * N / 2) < y + ρ ∧ y + ρ < L * N / 2)
    (hne : round (y / L) ≠ round ((y + ρ) / L)) :
    ∃ j ∈ Finset.Icc (⌊(1 - (N : ℝ)) / 2⌋ + 1) (⌊(1 - (N : ℝ)) / 2⌋ + N),
      y ∈ Set.Ico (min (L * (j - 1 / 2)) (L * (j - 1 / 2) - ρ)) (max (L * (j - 1 / 2)) (L * (j - 1 / 2) - ρ)) := by
  have key : ∀ j : ℤ, -(L * N / 2) < L * (j - 1 / 2) → L * (j - 1 / 2) < L * N / 2 →
      j ∈ Finset.Icc (⌊(1 - (N : ℝ)) / 2⌋ + 1) (⌊(1 - (N : ℝ)) / 2⌋ + N) := by
    intro j h1 h2
    have h1' : -((N : ℝ) / 2) < j - 1 / 2 := by
      by_contra h
      have := not_lt.1 h
      nlinarith
    have h2' : (j : ℝ) - 1 / 2 < N / 2 := by
      by_contra h
      have := not_lt.1 h
      nlinarith
    rw [Finset.mem_Icc]
    have a1 := Int.floor_le ((1 - (N : ℝ)) / 2)
    have a2 := Int.lt_floor_add_one ((1 - (N : ℝ)) / 2)
    constructor
    · have : ⌊(1 - (N : ℝ)) / 2⌋ < j := by
        rw [Int.floor_lt]; linarith
      omega
    · have : j < ⌊(1 - (N : ℝ)) / 2⌋ + N + 1 := by
        have : (j : ℝ) < ((⌊(1 - (N : ℝ)) / 2⌋ + N + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
  rw [round_eq, round_eq] at hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hj1 := Int.floor_le ((y + ρ) / L + 1 / 2)
    have hj2 : y / L + 1 / 2 < ⌊(y + ρ) / L + 1 / 2⌋ := by
      have := Int.lt_floor_add_one (y / L + 1 / 2)
      have h' : ⌊y / L + 1 / 2⌋ + 1 ≤ ⌊(y + ρ) / L + 1 / 2⌋ := h
      have : ((⌊y / L + 1 / 2⌋ + 1 : ℤ) : ℝ) ≤ ⌊(y + ρ) / L + 1 / 2⌋ := by exact_mod_cast h'
      push_cast at this
      linarith
    set j := ⌊(y + ρ) / L + 1 / 2⌋
    have e1 : y < L * (j - 1 / 2) := by
      have : y / L < j - 1 / 2 := by linarith
      rwa [div_lt_iff₀ hL, mul_comm] at this
    have e2 : L * (j - 1 / 2) ≤ y + ρ := by
      have : (j : ℝ) - 1 / 2 ≤ (y + ρ) / L := by linarith
      rwa [le_div_iff₀ hL, mul_comm] at this
    refine ⟨j, key j (by linarith [hy.1]) (by linarith [hy'.2]), ?_⟩
    exact ⟨(min_le_right _ _).trans (by linarith), lt_max_of_lt_left e1⟩
  · have hj1 := Int.floor_le (y / L + 1 / 2)
    have hj2 : (y + ρ) / L + 1 / 2 < ⌊y / L + 1 / 2⌋ := by
      have := Int.lt_floor_add_one ((y + ρ) / L + 1 / 2)
      have h' : ⌊(y + ρ) / L + 1 / 2⌋ + 1 ≤ ⌊y / L + 1 / 2⌋ := h
      have : ((⌊(y + ρ) / L + 1 / 2⌋ + 1 : ℤ) : ℝ) ≤ ⌊y / L + 1 / 2⌋ := by exact_mod_cast h'
      push_cast at this
      linarith
    set j := ⌊y / L + 1 / 2⌋
    have e1 : L * (j - 1 / 2) ≤ y := by
      have : (j : ℝ) - 1 / 2 ≤ y / L := by linarith
      rwa [le_div_iff₀ hL, mul_comm] at this
    have e2 : y + ρ < L * (j - 1 / 2) := by
      have : (y + ρ) / L < j - 1 / 2 := by linarith
      rwa [div_lt_iff₀ hL, mul_comm] at this
    refine ⟨j, key j (by linarith [hy'.1]) (by linarith [hy.2]), ?_⟩
    exact ⟨(min_le_left _ _).trans e1, by
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩

theorem gndesc_strip_cube (l : ℤ) :
    cube (0 : Vec d) l = Set.univ.pi fun _ ↦ Set.Ioo (-((3 : ℝ) ^ l / 2)) ((3 : ℝ) ^ l / 2) := by
  rw [TwoLevel.chain_cube_eq_pi]
  simp

theorem gndesc_strip_volume_cube (l : ℤ) :
    volume (cube (0 : Vec d) l) = ENNReal.ofReal ((3 : ℝ) ^ l) ^ d := by
  rw [gndesc_strip_cube, volume_pi_pi]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  ring_nf

/-- A random point with law at most a multiple of Lebesgue measure on `□_k` lies in `□_k` almost surely. -/
theorem gndesc_ae_mem_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → Vec d}
    (hx : AEMeasurable x P) {c : ℝ≥0∞} {k : ℤ}
    (hdens : P.map x ≤ c • volume.restrict (cube (0 : Vec d) k)) : ∀ᵐ ω ∂P, x ω ∈ cube (0 : Vec d) k := by
  have hmeas : MeasurableSet (cube (0 : Vec d) k) := by
    rw [gndesc_strip_cube]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have h0 : P.map x (cube (0 : Vec d) k)ᶜ = 0 := by
    refine le_antisymm ((hdens _).trans ?_) bot_le
    simp [Measure.restrict_apply' hmeas]
  rw [Measure.map_apply_of_aemeasurable hx hmeas.compl] at h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  simpa using hω

/-- The part of `□_l` where the `a`th coordinate lies in `I` has volume at most `|I| (3^l)^{d-1}`. -/
private theorem gndesc_strip_volume_slab (l : ℤ) (a : Fin d) (I : Set ℝ) :
    volume (cube (0 : Vec d) l ∩ {y | y a ∈ I}) ≤ volume I * ENNReal.ofReal ((3 : ℝ) ^ l) ^ (d - 1) := by
  have hsub : cube (0 : Vec d) l ∩ {y | y a ∈ I} ⊆ Set.univ.pi
      (Function.update (fun _ : Fin d ↦ Set.Ioo (-((3 : ℝ) ^ l / 2)) ((3 : ℝ) ^ l / 2)) a I) := by
    rintro y ⟨hy, hya⟩
    rw [gndesc_strip_cube, Set.mem_univ_pi] at hy
    rw [Set.mem_univ_pi]
    intro b
    by_cases hb : b = a
    · subst hb; simpa using hya
    · simpa [Function.update_of_ne hb] using hy b
  refine (measure_mono hsub).trans ?_
  rw [volume_pi_pi]
  have : ∀ b, volume (Function.update (fun _ : Fin d ↦ Set.Ioo (-((3 : ℝ) ^ l / 2)) ((3 : ℝ) ^ l / 2)) a I b) =
      Function.update (fun _ : Fin d ↦ ENNReal.ofReal ((3 : ℝ) ^ l)) a (volume I) b := by
    intro b
    rw [Function.apply_update (fun _ s ↦ volume s)]
    simp only [Real.volume_Ioo]
    congr 2
    ring_nf
  simp only [this]
  rw [Finset.prod_update_of_mem (Finset.mem_univ a), Finset.prod_const]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

/-- (e.gen.strip), `06:41`: a random point `x` with `x ∼ ≤ K |□_k|⁻¹` (law at most `K / |□_k|` times Lebesgue measure
on `□_k`), `r ∈ ℝ^d` and `l ≤ k`: the probability that `x + r ∈ □_k` and `x`, `x + r` lie in different cells of
scale `l` is at most `d K |r|_∞ 3^{-l}`. -/
theorem gndesc_strip {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → Vec d} (hx : AEMeasurable x P)
    {K : ℝ} (hK : 0 ≤ K) {k l : ℤ} (hl : l ≤ k)
    (hdens : P.map x ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) k)) •
      volume.restrict (cube (0 : Vec d) k)) (r : Vec d) :
    P {ω | x ω + r ∈ cube (0 : Vec d) k ∧ cellOf l (x ω) ≠ cellOf l (x ω + r)} ≤
      ENNReal.ofReal (d * K * ‖r‖ * (3 : ℝ) ^ (-l)) := by
  set H : ℝ := (3 : ℝ) ^ k with hHdef
  have hH : 0 < H := zpow_pos (by norm_num) _
  set L : ℝ := (3 : ℝ) ^ l with hLdef
  have hL : 0 < L := zpow_pos (by norm_num) _
  set N : ℕ := 3 ^ (k - l).toNat with hN
  have hHN : H = L * N := by
    rw [hHdef, hLdef, hN]
    have : (3 : ℝ) ^ k = (3 : ℝ) ^ l * (3 : ℝ) ^ (k - l) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [this]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hcu := gndesc_strip_cube (d := d) k
  have hmeas : MeasurableSet (cube (0 : Vec d) k) := by
    rw [hcu]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hae := gndesc_ae_mem_cube hx hdens
  set T : Finset ℤ := Finset.Icc (⌊(1 - (N : ℝ)) / 2⌋ + 1) (⌊(1 - (N : ℝ)) / 2⌋ + N) with hT
  have hTcard : T.card = N := by simp [hT]
  set U : Set (Vec d) := ⋃ a : Fin d, ⋃ j ∈ T, (cube (0 : Vec d) k ∩
    {y | y a ∈ Set.Ico (min (L * (j - 1 / 2)) (L * (j - 1 / 2) - r a))
      (max (L * (j - 1 / 2)) (L * (j - 1 / 2) - r a))}) with hU
  have hsub : {ω | x ω + r ∈ cube (0 : Vec d) k ∧ cellOf l (x ω) ≠ cellOf l (x ω + r)} ≤ᵐ[P]
      x ⁻¹' U := by
    filter_upwards [hae] with ω hω hE
    obtain ⟨hE1, hE2⟩ := hE
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hE2
    have hω' := hω
    rw [hcu, Set.mem_univ_pi] at hω' hE1
    obtain ⟨j, hj, hyj⟩ := gndesc_strip_coord hL N (y := x ω a) (ρ := r a)
      (by simpa [← hHN, ← hHdef] using hω' a) (by simpa [← hHN, ← hHdef] using hE1 a) (by simpa [cellOf] using ha)
    simp only [Set.mem_preimage, hU, Set.mem_iUnion]
    exact ⟨a, j, hj, hω, hyj⟩
  have hvol : volume (cube (0 : Vec d) k) = ENNReal.ofReal H ^ d := gndesc_strip_volume_cube _
  set q : ℝ≥0∞ := ENNReal.ofReal ‖r‖ * ENNReal.ofReal H ^ (d - 1) with hq
  have hB : ∀ (a : Fin d), ∀ j ∈ T, volume (cube (0 : Vec d) k ∩
      {y | y a ∈ Set.Ico (min (L * (j - 1 / 2)) (L * (j - 1 / 2) - r a))
        (max (L * (j - 1 / 2)) (L * (j - 1 / 2) - r a))}) ≤ q := by
    intro a j _
    refine (gndesc_strip_volume_slab _ a _).trans ?_
    rw [Real.volume_Ico, max_sub_min_eq_abs', sub_sub_cancel]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by simpa using norm_le_pi_norm r a)) le_rfl
  have hsum : volume U ≤ d * (N * q) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc _ ≤ ∑ a : Fin d, ∑ j ∈ T, q :=
          Finset.sum_le_sum fun a _ ↦ (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (hB a))
      _ = d * (N * q) := by simp [hTcard, nsmul_eq_mul]
  calc P {ω | x ω + r ∈ cube (0 : Vec d) k ∧ cellOf l (x ω) ≠ cellOf l (x ω + r)}
      ≤ P (x ⁻¹' U) := measure_mono_ae hsub
    _ ≤ P.map x U := Measure.le_map_apply hx U
    _ ≤ ((ENNReal.ofReal K / volume (cube (0 : Vec d) k)) • volume.restrict (cube (0 : Vec d) k)) U :=
        hdens U
    _ = ENNReal.ofReal K / volume (cube (0 : Vec d) k) * volume (U ∩ cube (0 : Vec d) k) := by
        simp [Measure.restrict_apply' hmeas]
    _ ≤ ENNReal.ofReal K / volume (cube (0 : Vec d) k) * (d * (N * q)) :=
        mul_le_mul' le_rfl ((measure_mono Set.inter_subset_left).trans hsum)
    _ = ENNReal.ofReal (K / H ^ d * (d * (N * (‖r‖ * H ^ (d - 1))))) := by
        rw [hvol, hq, ← ENNReal.ofReal_pow hH.le, ← ENNReal.ofReal_pow hH.le,
          ← ENNReal.ofReal_div_of_pos (pow_pos hH d), ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (div_nonneg hK (pow_pos hH d).le)]
    _ = ENNReal.ofReal (d * K * ‖r‖ * (3 : ℝ) ^ (-l)) := by
        congr 1
        rcases d with _ | e
        · simp
        · have hNL : (N : ℝ) = H / L := by rw [hHN]; field_simp
          rw [zpow_neg, ← hLdef, hNL]
          simp only [Nat.add_sub_cancel, pow_succ]
          field_simp

/-- (e.gen.strip) when `x + r ∈ □_k` almost surely (as for the points `U₀ + r_i` at `06:85`). -/
theorem gndesc_strip_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → Vec d} (hx : AEMeasurable x P)
    {K : ℝ} (hK : 0 ≤ K) {k l : ℤ} (hl : l ≤ k)
    (hdens : P.map x ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) k)) •
      volume.restrict (cube (0 : Vec d) k)) (r : Vec d) (hr : ∀ᵐ ω ∂P, x ω + r ∈ cube (0 : Vec d) k) :
    P {ω | cellOf l (x ω) ≠ cellOf l (x ω + r)} ≤ ENNReal.ofReal (d * K * ‖r‖ * (3 : ℝ) ^ (-l)) :=
  (measure_mono_ae (by filter_upwards [hr] with ω h hne using ⟨h, hne⟩)).trans
    (gndesc_strip hx hK hl hdens r)

end IntermittentField
