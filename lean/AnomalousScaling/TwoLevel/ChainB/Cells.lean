module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.ChainB.Oscillation
public import Homogenization.Sobolev.L2Ambient
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# The partition forcing in `L²`, on boxes of scale at least `k`

AZ `sections/09-two-levels.tex:178-181`: for a box `B ⊆ Ξ` of scale at least `k`,
`∫_B |𝔊_k(φ)|² ≤ C 𝔰² ∫_B M_{k+2}(x)² dx`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_sq)
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {z : Vec d} {mΞ k i : ℤ} {φ : Vec d → ℝ} {B : Set (Vec d)}

/-- `𝔊_k(φ)` depends on `φ` only up to a null set of `Ξ`. -/
theorem chain_forcing_congr (j : ShellField d) (k : ℤ) {ψ : Vec d → ℝ}
    (h : φ =ᵐ[volume.restrict (cube z mΞ)] ψ) :
    partitionForcing j k z mΞ φ =ᵐ[volume.restrict (cube z mΞ)] partitionForcing j k z mΞ ψ := by
  refine h.mono fun x hx ↦ tsum_congr fun y ↦ ?_
  have hm : volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) φ =
      volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) ψ :=
    congrArg (_ * ·) (integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right h))
  rw [hx, hm]

/-- `𝔊_k(φ)` is square integrable on every measurable part of `Ξ`. -/
theorem chain_memVectorL2_forcing (j : ShellField d) (k : ℤ) (hB : MeasurableSet B)
    (hBΞ : B ⊆ cube z mΞ) (hφ : MemLp φ 2 (volume.restrict (cube z mΞ))) :
    MemVectorL2 B (partitionForcing j k z mΞ φ) := by
  have hΞb : Bornology.IsBounded (cube z mΞ) := (isBox_cube z mΞ).isBounded
  have hBb := hΞb.subset hBΞ
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBb.measure_lt_top.ne
  obtain ⟨Y, hY⟩ := chain_exists_index k hBb
  set c : (Fin d → ℤ) → ℝ :=
    fun y ↦ volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) φ
  have hsum : MemLp (fun x ↦ ∑ y ∈ Y, (φ x - c y) • partitionShell j k y x) 2
      (volume.restrict B) := by
    refine memLp_finsetSum _ fun y _ ↦ MemLp.of_eval fun a ↦ ?_
    have hg : Continuous fun x ↦ partitionShell j k y x a :=
      (continuous_apply a).comp (chain_contDiff_partitionShell j k y).continuous
    obtain ⟨C, hC⟩ := hBb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
    have hg' : MemLp (fun x ↦ partitionShell j k y x a) ⊤ (volume.restrict B) :=
      MemLp.of_bound hg.aestronglyMeasurable C
        ((ae_restrict_mem hB).mono fun x hx ↦ hC x (subset_closure hx))
    exact MemLp.fun_mul (p := 2) (q := ⊤) (r := 2)
      (MemLp.sub (hφ.mono_measure (Measure.restrict_mono hBΞ le_rfl)) (memLp_const (c y))) hg'
  exact hsum.ae_eq ((ae_restrict_mem hB).mono fun x hx ↦
    (chain_tsum_eq_sum j (fun y h ↦ (hY y).2 h) hx _).symm)

theorem chain_integrable_vecNormSq {A : Set (Vec d)} {F : Vec d → Vec d} (hF : MemVectorL2 A F) :
    Integrable (fun x ↦ vecNormSq (F x)) (volume.restrict A) := by
  simp only [vecNormSq, vecDot, ← sq]
  exact integrable_finsetSum _ fun a _ ↦ (MemLp.eval hF a).integrable_sq

/-- Both sides of the bounds for `𝔊_k(φ)` on `V ⊆ Ξ` are unchanged when `φ` is replaced by a
measurable representative. -/
theorem chain_exists_representative (j : ShellField d) (k : ℤ) {V : Set (Vec d)}
    (hVΞ : V ⊆ cube z mΞ) (hφ : MemLp φ 2 (volume.restrict (cube z mΞ))) :
    ∃ ψ : Vec d → ℝ, Measurable ψ ∧ MemLp ψ 2 (volume.restrict (cube z mΞ)) ∧
      (∀ l, averagedOscillation z mΞ l φ V = averagedOscillation z mΞ l ψ V) ∧
      partitionForcing j k z mΞ φ =ᵐ[volume.restrict V] partitionForcing j k z mΞ ψ := by
  have hm := hφ.aestronglyMeasurable.aemeasurable
  refine ⟨_, hm.measurable_mk, hφ.ae_eq hm.ae_eq_mk, fun l ↦ ?_,
    ae_restrict_of_ae_restrict_of_subset hVΞ (chain_forcing_congr j k hm.ae_eq_mk)⟩
  change Real.sqrt (volumeAverage V fun x ↦ chainOsc z mΞ φ l x ^ 2) =
    Real.sqrt (volumeAverage V fun x ↦ chainOsc z mΞ (hm.mk φ) l x ^ 2)
  rw [chain_osc_congr hm.ae_eq_mk]

/-- The `L²` bound on a box of scale at least `k` (`09:178-181`). -/
theorem chain_integral_forcing_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ShellField d) (k i : ℤ) (z : Vec d) (mΞ : ℤ) (B : Set (Vec d)),
      IsBox B i → k ≤ i → B ⊆ cube z mΞ → ∀ φ : Vec d → ℝ, Measurable φ →
      MemLp φ 2 (volume.restrict (cube z mΞ)) → ∀ s : ℝ, 0 ≤ s →
      (∀ w ∈ B, Root.shellWeight k j w ≤ s) →
      ∫ w in B, vecNormSq (partitionForcing j k z mΞ φ w) ≤
        C * s ^ 2 * ∫ w in B, chainOsc z mΞ φ (k + 2) w ^ 2 := by
  obtain ⟨C0, hC0, hg⟩ := chain_partitionShell_pointwise d
  refine ⟨2 ^ d * C0 ^ 2 * (9 ^ (d + 2) * 4 ^ d) * 4 ^ d, by positivity,
    fun j k i z mΞ B hB hki hBΞ φ hφm hφ s hs0 hs ↦ ?_⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have hBm := hB.measurableSet
  have hBfin : volume B ≠ ⊤ := hB.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBfin
  obtain ⟨Y, hY⟩ := chain_exists_index k hB.isBounded
  set c : (Fin d → ℤ) → ℝ :=
    fun y ↦ volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) φ with hc
  set Q : (Fin d → ℤ) → Set (Vec d) := fun y ↦ cube (latticePt k y) (k + 1) with hQ
  have hQm : ∀ y, MeasurableSet (Q y) := fun y ↦ (isBox_cube _ _).measurableSet
  have hQfin : ∀ (y) (A : Set (Vec d)), volume (Q y ∩ A) ≠ ⊤ := fun y A ↦
    ne_top_of_le_ne_top (chain_volume_cube_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hmem : ∀ A : Set (Vec d), A ⊆ cube z mΞ → MemLp φ 2 (volume.restrict A) := fun A hA ↦
    hφ.mono_measure (Measure.restrict_mono hA le_rfl)
  set M : Vec d → ℝ := fun w ↦ chainOsc z mΞ φ (k + 2) w ^ 2 with hM
  have hMint : Integrable M (volume.restrict B) := chain_integrable_osc_sq hBm hBΞ _ hφm hφ
  have hM0 : ∀ w, 0 ≤ M w := fun w ↦ sq_nonneg _
  set K : ℝ := C0 * (3 : ℝ) ^ (-k) * s with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hC0.le (zpow_nonneg zero_le_three _)) hs0
  set I : (Fin d → ℤ) → ℝ := fun y ↦ ∫ w in Q y ∩ cube z mΞ, (φ w - c y) ^ 2 with hI
  have hIint : ∀ y, Integrable (fun w ↦ (φ w - c y) ^ 2)
      (volume.restrict (Q y ∩ cube z mΞ)) := fun y ↦ by
    have : IsFiniteMeasure (volume.restrict (Q y ∩ cube z mΞ)) :=
      isFiniteMeasure_restrict.2 (hQfin y _)
    exact ((hmem _ Set.inter_subset_right).sub (memLp_const (c y))).integrable_sq
  -- each cell, against any point of the cell in `B`
  have hcell : ∀ y ∈ Y, ∀ x ∈ Q y ∩ B,
      I y ≤ 9 ^ (d + 2) * ((3 : ℝ) ^ k) ^ d * ((3 : ℝ) ^ k) ^ 2 * M x := by
    intro y hy x hx
    obtain ⟨p, hpS, hpB⟩ := (hY y).1 hy
    have hxy : ∀ a, |x a - (3 : ℝ) ^ k * y a| ≤ (3 : ℝ) ^ (k + 1) := fun a ↦ by
      refine (chain_mem_cell.1 hx.1 a).le.trans ?_
      rw [zpow_add_one₀ (three_ne_zero' ℝ)]
      linarith only [h3]
    obtain ⟨hsub, hpos, -⟩ := chain_cell_subset ⟨p, hpS, hBΞ hpB⟩ hxy
    set E := cube x (k + 2) ∩ cube z mΞ with hE
    set m := volumeAverage E φ with hm
    have hEfin : volume E ≠ ⊤ :=
      ne_top_of_le_ne_top (chain_volume_cube_ne_top _ _) (measure_mono Set.inter_subset_left)
    have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hEfin
    have hEm : MemLp φ 2 (volume.restrict E) := hmem _ Set.inter_subset_right
    have hEpos : 0 < (volume E).toReal :=
      hpos.trans_le (ENNReal.toReal_mono hEfin (measure_mono hsub))
    -- the mean minimizes
    have h1 : I y ≤ ∫ w in Q y ∩ cube z mΞ, (φ w - m) ^ 2 := by
      have h := chain_sq_split (hQfin y _) hpos (hmem _ Set.inter_subset_right) m
      refine le_of_mul_le_mul_left ?_ (inv_pos.2 hpos)
      exact le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) h.symm
    have h2 : ∫ w in Q y ∩ cube z mΞ, (φ w - m) ^ 2 ≤ ∫ w in E, (φ w - m) ^ 2 :=
      setIntegral_mono_set (hEm.sub (memLp_const m)).integrable_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦ hsub h)
    have h3' : ∫ w in E, (φ w - m) ^ 2 =
        (volume E).toReal * ((3 : ℝ) ^ min (k + 2) mΞ * chainOsc z mΞ φ (k + 2) x) ^ 2 := by
      have e : (3 : ℝ) ^ min (k + 2) mΞ * chainOsc z mΞ φ (k + 2) x =
          normalizedL2On E (fun w ↦ φ w - m) := by
        rw [chainOsc, cubeOscillation, ← hE, zpow_neg,
          mul_inv_cancel_left₀ (zpow_ne_zero _ (three_ne_zero' ℝ))]
      rw [e, normalizedL2On_sq, volumeAverage, mul_inv_cancel_left₀ hEpos.ne']
    have e9 : (3 : ℝ) ^ (k + 2) = 9 * (3 : ℝ) ^ k := by
      rw [zpow_add₀ (three_ne_zero' ℝ), mul_comm]
      norm_num
    have hv : (volume E).toReal ≤ (9 * (3 : ℝ) ^ k) ^ d := by
      rw [← e9, ← chain_volume_cube x]
      exact ENNReal.toReal_mono (chain_volume_cube_ne_top _ _)
        (measure_mono Set.inter_subset_left)
    have hr : (3 : ℝ) ^ min (k + 2) mΞ ≤ 9 * (3 : ℝ) ^ k := by
      rw [← e9]
      exact zpow_le_zpow_right₀ (by norm_num) (min_le_left _ _)
    refine (h1.trans (h2.trans_eq h3')).trans ?_
    refine le_trans (mul_le_mul hv (pow_le_pow_left₀
      (mul_nonneg (zpow_nonneg zero_le_three _) (chainOsc_nonneg _ _ _ _ _))
      (mul_le_mul_of_nonneg_right hr (chainOsc_nonneg _ _ _ _ _)) 2) (sq_nonneg _)
      (by positivity)) (le_of_eq ?_)
    rw [hM, mul_pow, mul_pow, mul_pow, pow_add]
    ring
  have hcell' : ∀ y ∈ Y,
      I y ≤ 9 ^ (d + 2) * 4 ^ d * ((3 : ℝ) ^ k) ^ 2 * ∫ w in Q y ∩ B, M w := by
    intro y hy
    have hvol := chain_volume_cell_inter_box hB hki ((hY y).1 hy)
    have : IsFiniteMeasure (volume.restrict (Q y ∩ B)) := isFiniteMeasure_restrict.2 (hQfin y _)
    have hMQ : Integrable M (volume.restrict (Q y ∩ B)) :=
      hMint.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
    set R : ℝ := 9 ^ (d + 2) * ((3 : ℝ) ^ k) ^ d * ((3 : ℝ) ^ k) ^ 2 with hR
    have h := setIntegral_mono_on (integrable_const (I y)) (hMQ.const_mul R)
      ((hQm y).inter hBm) (hcell y hy)
    rw [setIntegral_const, measureReal_def, smul_eq_mul, integral_const_mul] at h
    have hI0 : 0 ≤ I y := integral_nonneg fun _ ↦ sq_nonneg _
    have h' := (mul_le_mul_of_nonneg_right hvol hI0).trans h
    have e : ((3 : ℝ) ^ k / 4) ^ d = ((3 : ℝ) ^ k) ^ d / 4 ^ d := div_pow _ _ _
    have hpos : (0 : ℝ) < ((3 : ℝ) ^ k / 4) ^ d := by positivity
    refine le_of_mul_le_mul_left (h'.trans_eq ?_) hpos
    rw [e, hR]
    field_simp
  -- pointwise, at most `2^d` cells are active
  have hpt : ∀ w ∈ B, vecNormSq (partitionForcing j k z mΞ φ w) ≤
      2 ^ d * K ^ 2 * ∑ y ∈ Y, (Q y).indicator (fun w ↦ (φ w - c y) ^ 2) w *
        (partitionSupport k y).indicator 1 w := by
    intro w hw
    classical
    set Y' := Y.filter fun y ↦ w ∈ partitionSupport k y with hY'
    have hG : partitionForcing j k z mΞ φ w = ∑ y ∈ Y', (φ w - c y) • partitionShell j k y w := by
      refine tsum_eq_sum fun y hy ↦ ?_
      have h : w ∉ partitionSupport k y := fun h ↦
        hy (Finset.mem_filter.2 ⟨(hY y).2 ⟨w, h, hw⟩, h⟩)
      rw [partitionShell_eq_zero j h, smul_zero]
    have hcard : Y'.card ≤ 2 ^ d := by
      refine chain_card_meet (A := {w}) (k := k) w (c := 0) (by norm_num) (fun v hv a ↦ ?_)
        fun y hy ↦ ⟨w, (Finset.mem_filter.1 hy).2, rfl⟩
      rw [Set.mem_singleton_iff] at hv
      simp [hv]
    have h1 : vecNorm (partitionForcing j k z mΞ φ w) ≤ ∑ y ∈ Y', |φ w - c y| * K := by
      rw [hG]
      refine (chain_vecNorm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [chain_vecNorm_smul]
      exact mul_le_mul_of_nonneg_left ((hg j k y w).1.trans
        (mul_le_mul_of_nonneg_left (hs w hw) (mul_nonneg hC0.le (zpow_nonneg zero_le_three _))))
        (abs_nonneg _)
    have h2 : vecNormSq (partitionForcing j k z mΞ φ w) ≤
        2 ^ d * ∑ y ∈ Y', (|φ w - c y| * K) ^ 2 := by
      rw [← vecNorm_sq_eq_vecNormSq]
      refine (pow_le_pow_left₀ (vecNorm_nonneg _) h1 2).trans
        (sq_sum_le_card_mul_sum_sq.trans ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine h2.trans_eq ?_
    rw [mul_assoc, Finset.mul_sum Y (a := K ^ 2), hY', Finset.sum_filter]
    refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ ?_)
    split_ifs with h
    · have hQw : w ∈ Q y := partitionSupport_subset_cube k y h
      rw [Set.indicator_of_mem hQw, Set.indicator_of_mem h, Pi.one_apply, mul_pow, sq_abs]
      ring
    · rw [Set.indicator_of_notMem h, mul_zero, mul_zero]
  have hterm : ∀ y, Integrable (fun w ↦ (Q y).indicator (fun w ↦ (φ w - c y) ^ 2) w *
      (partitionSupport k y).indicator 1 w) (volume.restrict B) ∧
      ∫ w in B, (Q y).indicator (fun w ↦ (φ w - c y) ^ 2) w *
        (partitionSupport k y).indicator 1 w ≤ I y := by
    intro y
    have hsq : Integrable (fun w ↦ (φ w - c y) ^ 2) (volume.restrict B) :=
      ((hmem _ hBΞ).sub (memLp_const (c y))).integrable_sq
    have hSm : MeasurableSet (partitionSupport k y) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have e : (fun w ↦ (Q y).indicator (fun w ↦ (φ w - c y) ^ 2) w *
        (partitionSupport k y).indicator 1 w) =
        (partitionSupport k y).indicator (fun w ↦ (φ w - c y) ^ 2) := by
      funext w
      by_cases h : w ∈ partitionSupport k y
      · have hQw : w ∈ Q y := partitionSupport_subset_cube k y h
        rw [Set.indicator_of_mem hQw, Set.indicator_of_mem h, Set.indicator_of_mem h,
          Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [e]
    refine ⟨hsq.indicator hSm, ?_⟩
    rw [setIntegral_indicator hSm]
    exact setIntegral_mono_set (hIint y) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun w h ↦ ⟨partitionSupport_subset_cube k y h.2, hBΞ h.1⟩)
  -- bounded overlap of the cells
  have hover : ∑ y ∈ Y, ∫ w in Q y ∩ B, M w ≤ 4 ^ d * ∫ w in B, M w := by
    have e : ∀ y, ∫ w in Q y ∩ B, M w = ∫ w in B, (Q y).indicator M w := fun y ↦ by
      rw [setIntegral_indicator (hQm y), Set.inter_comm]
    simp only [e]
    rw [← integral_finsetSum _ fun y _ ↦ hMint.indicator (hQm y), ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w ↦
      Finset.sum_nonneg fun y _ ↦ Set.indicator_nonneg (fun w _ ↦ hM0 w) w)
      (hMint.const_mul _) (Filter.Eventually.of_forall fun w ↦ ?_)
    classical
    dsimp only
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hM0 w)
    have hcard : (Y.filter fun y ↦ w ∈ Q y).card ≤ 4 ^ d := by
      refine chain_card_le (fun a ↦ w a / (3 : ℝ) ^ k - 3 / 2) (L := 3) (by norm_num)
        fun y hy a ↦ ?_
      have h := abs_lt.1 (chain_mem_cell.1 (Finset.mem_filter.1 hy).2 a)
      have e' : w a / (3 : ℝ) ^ k * (3 : ℝ) ^ k = w a := div_mul_cancel₀ _ h3.ne'
      constructor
      · refine le_of_mul_le_mul_right ?_ h3
        rw [sub_mul, e']
        linarith only [h.1, h.2]
      · refine le_of_mul_le_mul_right ?_ h3
        rw [add_mul, sub_mul, e']
        linarith only [h.1, h.2]
    exact_mod_cast hcard
  have hGint := chain_integrable_vecNormSq (chain_memVectorL2_forcing j k hBm hBΞ hφ)
  calc ∫ w in B, vecNormSq (partitionForcing j k z mΞ φ w)
      ≤ ∫ w in B, 2 ^ d * K ^ 2 * ∑ y ∈ Y, (Q y).indicator (fun w ↦ (φ w - c y) ^ 2) w *
          (partitionSupport k y).indicator 1 w :=
        setIntegral_mono_on hGint
          ((integrable_finsetSum _ fun y _ ↦ (hterm y).1).const_mul _) hBm hpt
    _ ≤ 2 ^ d * K ^ 2 * ∑ y ∈ Y, I y := by
        rw [integral_const_mul, integral_finsetSum _ fun y _ ↦ (hterm y).1]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ (hterm y).2) (by positivity)
    _ ≤ 2 ^ d * K ^ 2 * (9 ^ (d + 2) * 4 ^ d * ((3 : ℝ) ^ k) ^ 2 *
          (4 ^ d * ∫ w in B, M w)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hcell').trans ?_) (by positivity)
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hover (by positivity)
    _ = _ := by
        have e : (3 : ℝ) ^ (-k) * (3 : ℝ) ^ k = 1 := by
          rw [zpow_neg, inv_mul_cancel₀ h3.ne']
        have e2 : K ^ 2 * ((3 : ℝ) ^ k) ^ 2 = C0 ^ 2 * s ^ 2 := by
          rw [hK, ← mul_pow, ← mul_pow, show C0 * (3 : ℝ) ^ (-k) * s * (3 : ℝ) ^ k =
            C0 * s * ((3 : ℝ) ^ (-k) * (3 : ℝ) ^ k) by ring, e, mul_one]
        linear_combination (2 ^ d * (9 ^ (d + 2) * 4 ^ d) * 4 ^ d * ∫ w in B, M w) * e2

end AnomalousScaling.TwoLevel
