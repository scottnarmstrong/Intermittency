module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.One.Diff.Core.Variables
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Count.ShellTails
import ScalarMultifractal.One.Diff.Core.AnnuliTail
import ScalarMultifractal.One.Diff.Core.Witness

/-! # Counts of the scales and of the super-blocks at which the variables are large

Source: `sections/14b-one.tex:399-436`. The observers `j` of a finite set are placed at the integers `pos j`;
the observer `j` counts if a part of `Ξ_k` (or of `Ψ_k`) over the sites `S j` exceeds a fixed level `v` at some
scale `k ∈ A j`. Then one site contributes more than its share. If the sites are at distance at least `h`
from the scales, the number of observers which count is at least `n` with probability at most
`exp(#K - (c/γ) 3^{h/4096} n)`. For `h = 0` and single scales this is (B3); for super-blocks and `h = s₁ H` it
gives the three tails of (B4). -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- The growth of the levels in the distance `n ≥ h`. -/
private theorem growth_le {e : ℝ} (he : 0 < e) {n h : ℕ} (hn : h ≤ n) :
    min 1 (e * Real.log 3) * (3 : ℝ) ^ (e * h) * (1 + n) ≤ (3 : ℝ) ^ (2 * e * n) := by
  have h1 : min 1 (e * Real.log 3) * (1 + n) ≤ (3 : ℝ) ^ (e * n) := by
    rw [Real.rpow_def_of_pos three_pos]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h2 : min 1 (e * Real.log 3) * n ≤ e * Real.log 3 * n := by gcongr; exact min_le_right _ _
    linarith [min_le_left 1 (e * Real.log 3)]
  have h3 : (3 : ℝ) ^ (e * h) ≤ (3 : ℝ) ^ (e * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have h4 : (3 : ℝ) ^ (2 * e * n) = (3 : ℝ) ^ (e * n) * (3 : ℝ) ^ (e * n) := by
    rw [← Real.rpow_add three_pos]; congr 1; ring
  rw [h4]
  calc _ = (3 : ℝ) ^ (e * h) * (min 1 (e * Real.log 3) * (1 + n)) := by ring
    _ ≤ _ := by gcongr

/-- The rate of the witnesses is large for small `γ`. -/
private theorem rate_small {C c γ x : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hγ : 0 < γ)
    (h : γ ≤ c / (4 * Real.log (16 * C))) (hx : 1 ≤ x) :
    16 * C * Real.exp (-(c / γ * x / 4)) ≤ 1 := by
  have h16 : 0 < 16 * C := by linarith
  have hl : 0 < Real.log (16 * C) := Real.log_pos (by linarith)
  have h1 : Real.log (16 * C) ≤ c / γ * x / 4 := by
    have h2 : Real.log (16 * C) * 4 ≤ c / γ := by
      rw [le_div_iff₀ hγ]
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    have h3 : c / γ ≤ c / γ * x := le_mul_of_one_le_right (by positivity) hx
    linarith
  calc _ ≤ 16 * C * Real.exp (-Real.log (16 * C)) := by gcongr
    _ = 1 := by rw [Real.exp_neg, Real.exp_log h16, mul_inv_cancel₀ h16.ne']

/-- The count of the observers `j` with a large variable `E j k` at some scale `k ∈ A j`, from the witnesses `B j k i`,
which are measurable for independent sites at distance at least four. -/
private theorem measure_card_large_le {Ω κ : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : Finset κ) {pos : κ → ℤ} (hpos : Set.InjOn pos K)
    (𝓢 : ℤ → MeasurableSpace Ω) (h𝓢 : ∀ i, 𝓢 i ≤ mΩ)
    (hind : ∀ c : ℤ, iIndep (fun n : ℤ ↦ 𝓢 (n * (4 : ℕ) + c)) μ) (A : κ → Set ℤ) {E : κ → ℤ → Ω → Prop}
    {B : κ → ℤ → ℤ → Set Ω} (hwit : ∀ j k ω, E j k ω → ∃ i, ω ∈ B j k i)
    (hB : ∀ j k i, MeasurableSet[𝓢 i] (B j k i)) {C q γ X : ℝ} (hC : 1 ≤ C) (hq : 0 < q) (hγ : 0 < γ)
    (hγ' : γ ≤ q / (4 * Real.log (16 * C))) (hX : 1 ≤ X)
    (hp : ∀ j ∈ K, ∀ k ∈ A j, ∀ i, (B j k i).Nonempty → |pos j - i| ≤ |k - i| ∧
      μ (B j k i) ≤ ENNReal.ofReal (C * Real.exp (-(q / γ * X * (1 + |k - i| : ℤ)))))
    [∀ ω, DecidablePred fun j ↦ ∃ k ∈ A j, E j k ω] (n : ℝ) :
    μ {ω | n ≤ (K.filter fun j ↦ ∃ k ∈ A j, E j k ω).card} ≤
      ENNReal.ofReal (Real.exp (K.card - q / 32 / γ * X * n)) := by
  classical
  refine (measure_mono (t := {ω | n ≤ (K.filter fun j ↦ ∃ k ∈ A j, ∃ i, ω ∈ B j k i).card})
    fun ω hω ↦ ?_).trans ((measure_card_observer_le μ K hpos 𝓢 h𝓢 (R := 4) (by norm_num) hind A B
      (fun j _ k _ ↦ hB j k) hC (rate_small hC hq hγ hγ' hX) hp n).trans_eq ?_)
  · refine le_trans (Set.mem_ofPred_eq ▸ hω) (Nat.cast_le.2 (Finset.card_le_card ?_))
    exact Finset.monotone_filter_right _ fun j _ ⟨k, hk, h⟩ ↦ ⟨k, hk, hwit j k ω h⟩
  · congr 3; push_cast; ring

/-- **The count for `Ξ`.** -/
theorem exists_xi_count (d : ℕ) [NeZero d] {cstar v : ℝ} (hcstar : 0 < cstar) (hv : 0 < v) :
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ (T : Finset ℤ) (w : Vec d) {κ : Type} (K : Finset κ)
        {pos : κ → ℤ}, Set.InjOn pos K → ∀ (A S : κ → Set ℤ) (h : ℕ),
        (∀ j ∈ K, ∀ k ∈ A j, ∀ ι ∈ S j, ι ≤ k → |pos j - ι| ≤ k - ι ∧ (h : ℤ) ≤ k - ι) →
        ∀ [∀ ω, DecidablePred fun j ↦ ∃ k ∈ A j, ENNReal.ofReal v < xiPart M T w (S j) k ω] (n : ℝ),
          M.P.toMeasure {ω | n ≤ (K.filter fun j ↦ ∃ k ∈ A j,
            ENNReal.ofReal v < xiPart M T w (S j) k ω).card} ≤
          ENNReal.ofReal (Real.exp (K.card - c / γ * (3 : ℝ) ^ ((h : ℝ) / 4096) * n)) := by
  classical
  set a : ℝ := 3 ^ (-(1 / 512) : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  obtain ⟨C, c, γ₀, hC, hc, hγ₀, H⟩ := exists_annularError_tail d (u₀ := v * (1 - a)) hcstar
    (by positivity)
  set κ₀ := min 1 (1 / 4096 * Real.log 3) with hκ₀
  have hκ : 0 < κ₀ := lt_min one_pos (by have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); positivity)
  set q := c * (v * (1 - a)) ^ (1 / 4 : ℝ) * κ₀ with hq
  have hq0 : 0 < q := by positivity
  have hl : 0 < Real.log (16 * C) := Real.log_pos (by linarith)
  refine ⟨q / 32, min γ₀ (q / (4 * Real.log (16 * C))), by positivity, lt_min hγ₀ (by positivity),
    fun γ M hM hR hγ T w κ K pos hpos A S h hdist _ n ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let lev (k ι : ℤ) : ℝ := v * (1 - a) * (a ^ (k - ι).toNat)⁻¹
  let B (j : κ) (k ι : ℤ) : Set (ℤ → ShellField d) :=
    {ω | (ι ∈ S j ∧ ι ≤ k) ∧ ENNReal.ofReal (lev k ι) < annularError M T w ι ω}
  -- one site exceeds its share
  have hwit (j : κ) (k : ℤ) (ω : ℤ → ShellField d) (hlt : ENNReal.ofReal v < xiPart M T w (S j) k ω) :
      ∃ ι, ω ∈ B j k ι := by
    have hpow (n : ℕ) : (3 : ℝ) ^ (-(1 / 256 * (n : ℝ))) = a ^ (2 * n) := by
      rw [ha, ← Real.rpow_mul_natCast (by norm_num)]
      congr 1; push_cast; ring
    simp only [xiPart, hpow] at hlt
    obtain ⟨n, hn⟩ := exists_lt_of_lt_tsum (t := fun n : ℕ ↦ ENNReal.ofReal (v * (1 - a) * (a ^ n)⁻¹))
      hlt (by
        have h1 (n : ℕ) : ENNReal.ofReal (a ^ (2 * n)) * ENNReal.ofReal (v * (1 - a) * (a ^ n)⁻¹) =
            ENNReal.ofReal (v * (1 - a) * a ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [two_mul, pow_add]; field_simp
        simp only [h1]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
          ((summable_geometric_of_lt_one ha0.le ha1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one ha0.le ha1]
        exact ENNReal.ofReal_le_ofReal (by rw [mul_assoc, mul_inv_cancel₀ h1a.ne', mul_one]))
    have hS : k - (n : ℤ) ∈ S j := by
      by_contra hS
      rw [Set.indicator_of_notMem hS] at hn
      exact not_lt_zero hn
    rw [Set.indicator_of_mem hS] at hn
    refine ⟨k - n, ⟨hS, by lia⟩, ?_⟩
    simpa only [lev, sub_sub_cancel, Int.toNat_natCast] using hn
  refine (Measure.completion_apply M.P.toMeasure _).symm.trans_le ?_
  refine measure_card_large_le (mΩ := completedSigma M) (completedLaw M) K hpos
    (fun ι ↦ sigmaLE M (ι - separationDepth d) (siteAnnulus w ι)) (fun ι ↦ sigmaLE_le_completedSigma M _ _)
    (iIndep_siteAnnulus M hM w) A (X := (3 : ℝ) ^ ((h : ℝ) / 4096))
    (E := fun j k ω ↦ ENNReal.ofReal v < xiPart M T w (S j) k ω) (B := B) hwit
    (fun j k ι ↦ ?_) hC hq0 hγ0 (hγ.trans (min_le_right _ _))
    (Real.one_le_rpow (by norm_num) (by positivity)) ?_ n
  · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (ι - separationDepth d) (siteAnnulus w ι)
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_annularError M T w ι))
  · rintro j hj k hk ι ⟨ω, ⟨hι, hιk⟩, -⟩
    obtain ⟨h1, h2⟩ := hdist j hj k hk ι hι hιk
    have h3 : |k - ι| = k - ι := abs_of_nonneg (by lia)
    refine ⟨by rwa [h3], ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k - ι = m := ⟨(k - ι).toNat, by lia⟩
    have h4 : v * (1 - a) ≤ lev k ι := le_mul_of_one_le_right (by positivity)
      ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ ha0.le ha1.le))
    refine (measure_mono fun ω hω ↦ hω.2).trans ((H γ M hM hR (hγ.trans (min_le_left _ _)) T w ι _
      h4).trans (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by linarith)
    have h5 : ((a ^ m)⁻¹) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ (2 * (1 / 4096) * (m : ℝ)) := by
      rw [ha, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h6 := growth_le (e := 1 / 4096) (by norm_num) (show h ≤ m by lia)
    rw [← hκ₀] at h6
    rw [h3, hm]
    simp only [lev, hm, Int.toNat_natCast]
    rw [Real.mul_rpow (by positivity) (by positivity), h5]
    calc _ = c / γ * (v * (1 - a)) ^ (1 / 4 : ℝ) *
          (κ₀ * (3 : ℝ) ^ (1 / 4096 * (h : ℝ)) * (1 + m)) := by
            rw [hq, show (h : ℝ) / 4096 = 1 / 4096 * h by ring]; push_cast; ring
      _ ≤ c / γ * (v * (1 - a)) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (2 * (1 / 4096) * (m : ℝ)) := by gcongr
      _ = _ := by ring

/-- A geometric series in the distance to `k`. -/
private theorem tsum_pow_natAbs {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (k : ℤ) :
    ∑' m : ℤ, ENNReal.ofReal (b ^ (k - m).natAbs) = ENNReal.ofReal ((1 + b) / (1 - b)) := by
  have h0 : 0 < 1 - b := sub_pos.2 hb1
  have h1 : HasSum (fun n : ℕ ↦ b ^ ((n : ℤ)).natAbs) (1 - b)⁻¹ := by
    simpa using hasSum_geometric_of_lt_one hb.le hb1
  have h2 : HasSum (fun n : ℕ ↦ b ^ (-((n : ℤ) + 1)).natAbs) ((1 - b)⁻¹ * b) := by
    refine ((hasSum_geometric_of_lt_one hb.le hb1).mul_right b).congr_fun fun n ↦ ?_
    rw [← pow_succ]
    congr 1
  have h4 : HasSum (fun j : ℤ ↦ b ^ j.natAbs) ((1 - b)⁻¹ + (1 - b)⁻¹ * b) :=
    HasSum.of_nat_of_neg_add_one h1 h2
  have h3 : HasSum (fun m : ℤ ↦ b ^ (k - m).natAbs) ((1 - b)⁻¹ + (1 - b)⁻¹ * b) := by
    have h5 := (Equiv.subLeft k).hasSum_iff.2 h4
    simpa only [Function.comp_def, Equiv.subLeft_apply] using h5
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) h3.summable]
  congr 1
  refine h3.tsum_eq.trans ?_
  field_simp

/-- **The count for `Ψ`.** The marks and the centre may depend on the observer. -/
theorem exists_psi_count (d : ℕ) {cstar v : ℝ} (hv : 0 < v) :
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {κ : Type} (T : κ → Finset ℤ) (w : κ → Vec d) (K : Finset κ)
        {pos : κ → ℤ}, Set.InjOn pos K → ∀ (A S : κ → Set ℤ) (h : ℕ),
        (∀ j ∈ K, ∀ k ∈ A j, ∀ m ∈ S j, |pos j - m| ≤ |k - m| ∧ (h : ℤ) ≤ |k - m|) →
        ∀ [∀ ω, DecidablePred fun j ↦ ∃ k ∈ A j, ENNReal.ofReal v < psiPart γ (T j) (w j) (S j) k ω]
          (n : ℝ),
          M.P.toMeasure {ω | n ≤ (K.filter fun j ↦ ∃ k ∈ A j,
            ENNReal.ofReal v < psiPart γ (T j) (w j) (S j) k ω).card} ≤
          ENNReal.ofReal (Real.exp (K.card - c / γ * (3 : ℝ) ^ ((h : ℝ) / 4096) * n)) := by
  classical
  have hlog := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  set b : ℝ := 3 ^ (-(1 / 256) : ℝ) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  set r := v * ((1 - b) / (1 + b)) with hr
  have hr0 : 0 < r := by positivity
  set κ₀ := min 1 (1 / 512 * Real.log 3) with hκ₀
  have hκ : 0 < κ₀ := lt_min one_pos (by positivity)
  set q := r * κ₀ / 2 with hq
  have hq0 : 0 < q := by positivity
  have hl : 0 < Real.log (16 * 1) := Real.log_pos (by norm_num)
  refine ⟨q / 32, min (min r (q / (d * Real.log 3 + 1))) (q / (4 * Real.log (16 * 1))), by positivity,
    lt_min (lt_min hr0 (by positivity)) (by positivity),
    fun γ M hM hγ κ T w K pos hpos A S h hdist _ n ↦ ?_⟩
  simp only [le_min_iff] at hγ
  obtain ⟨⟨hγ1, hγ2⟩, hγ3⟩ := hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let lev (k m : ℤ) : ℝ := r / γ * (b ^ (k - m).natAbs)⁻¹
  let B (j : κ) (k m : ℤ) : Set (ℤ → ShellField d) :=
    {ω | m ∈ S j ∧ ENNReal.ofReal (lev k m) < countZeta γ (T j) ω (w j) k m ^ 2}
  have hwit (j : κ) (k : ℤ) (ω : ℤ → ShellField d)
      (hlt : ENNReal.ofReal v < psiPart γ (T j) (w j) (S j) k ω) : ∃ m, ω ∈ B j k m := by
    have hpow (m : ℤ) : (3 : ℝ) ^ (-(2 * (1 / 256) * |(k : ℝ) - m|)) = b ^ (2 * (k - m).natAbs) := by
      have h1 : |(k : ℝ) - m| = ((k - m).natAbs : ℝ) := by
        rw [Nat.cast_natAbs]; push_cast; rfl
      rw [h1, hb, ← Real.rpow_mul_natCast (by norm_num)]
      congr 1; push_cast; ring
    rw [psiPart, ← ENNReal.tsum_mul_left] at hlt
    simp only [hpow, ← mul_assoc] at hlt
    obtain ⟨m, hm⟩ := exists_lt_of_lt_tsum (t := fun m : ℤ ↦ ENNReal.ofReal (lev k m)) hlt (by
      have h1 (m : ℤ) : ENNReal.ofReal γ * ENNReal.ofReal (b ^ (2 * (k - m).natAbs)) *
          ENNReal.ofReal (lev k m) = ENNReal.ofReal r * ENNReal.ofReal (b ^ (k - m).natAbs) := by
        rw [← ENNReal.ofReal_mul hγ0.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hr0.le]
        congr 1; simp only [lev]; rw [two_mul, pow_add]; field_simp
      simp only [h1]
      rw [ENNReal.tsum_mul_left, tsum_pow_natAbs hb0 hb1, ← ENNReal.ofReal_mul hr0.le]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hr]; field_simp)))
    have hS : m ∈ S j := by
      by_contra hS
      rw [Set.indicator_of_notMem hS] at hm
      exact not_lt_zero hm
    rw [Set.indicator_of_mem hS] at hm
    exact ⟨m, hS, hm⟩
  have hind (c : ℤ) : iIndep (fun n : ℤ ↦ MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω (n * (4 : ℕ) + c)) inferInstance) M.P.toMeasure :=
    (show iIndep (fun m : ℤ ↦ MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω m) inferInstance)
      M.P.toMeasure from M.shellPrefix.independent).precomp (g := fun n : ℤ ↦ n * (4 : ℕ) + c)
        fun x y hxy ↦ by simpa using hxy
  refine measure_card_large_le M.P.toMeasure K hpos
    (fun m ↦ MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω m) inferInstance)
    (fun m ↦ (measurable_pi_apply m).comap_le) hind A (X := (3 : ℝ) ^ ((h : ℝ) / 4096))
    (E := fun j k ω ↦ ENNReal.ofReal v < psiPart γ (T j) (w j) (S j) k ω) (B := B) hwit (fun j k m ↦ ?_)
    (C := 1) le_rfl hq0 hγ0 hγ3 (Real.one_le_rpow (by norm_num) (by positivity)) ?_ n
  · let : MeasurableSpace (ℤ → ShellField d) :=
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω m) inferInstance
    have h1 : Measurable fun ω : ℤ → ShellField d ↦ countZeta γ (T j) ω (w j) k m :=
      (measurable_countShell_iSup γ m (cube (pathCentre (T j) k (w j)) k)).comp
        (comap_measurable fun ω : ℤ → ShellField d ↦ ω m)
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (h1.pow_const 2))
  · rintro j hj k hk m ⟨ω, hm, -⟩
    obtain ⟨h1, h2⟩ := hdist j hj k hk m hm
    refine ⟨h1, ?_⟩
    set N := (k - m).natAbs with hN
    have hNabs : |k - m| = N := (Int.natCast_natAbs _).symm
    have hlev : lev k m = r / γ * (3 : ℝ) ^ (2 * (1 / 512) * (N : ℝ)) := by
      simp only [lev]
      rw [← hN, hb, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 2; ring
    have hrγ : 1 ≤ r / γ := (one_le_div hγ0).2 hγ1
    have h3 : 1 ≤ lev k m := by
      rw [hlev]
      exact one_le_mul_of_one_le_of_one_le hrγ (Real.one_le_rpow (by norm_num) (by positivity))
    have h4 : 1 ≤ Real.sqrt (lev k m) := Real.one_le_sqrt.2 h3
    have htail := pre_count_zeta_tail M (T j) (w j) k m _ h4
    rw [Real.sq_sqrt (by linarith), hM.1] at htail
    refine (measure_mono fun ω hω ↦ ?_).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
    · by_contra hn
      refine (hω.2.trans_le (pow_le_pow_left' (not_lt.1 hn) 2)).ne ?_
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
    have h6 := growth_le (e := 1 / 512) (by norm_num) (show h ≤ N by lia)
    rw [← hκ₀] at h6
    have h7 : (3 : ℝ) ^ ((h : ℝ) / 4096) ≤ (3 : ℝ) ^ (1 / 512 * (h : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
    have h8 : 2 * (q / γ * (3 : ℝ) ^ ((h : ℝ) / 4096) * (1 + N)) ≤ lev k m := by
      rw [hlev]
      calc _ = r / γ * (κ₀ * (3 : ℝ) ^ ((h : ℝ) / 4096) * (1 + N)) := by rw [hq]; ring
        _ ≤ r / γ * (κ₀ * (3 : ℝ) ^ (1 / 512 * (h : ℝ)) * (1 + N)) := by gcongr
        _ ≤ _ := by gcongr
    have h9 : d * Real.log 3 * N ≤ q / γ * (3 : ℝ) ^ ((h : ℝ) / 4096) * (1 + N) := by
      have h10 : d * Real.log 3 ≤ q / γ := by
        rw [le_div_iff₀ hγ0]
        rw [le_div_iff₀ (by positivity)] at hγ2
        nlinarith
      calc _ ≤ q / γ * 1 * (1 + N) := by rw [mul_one]; gcongr; linarith
        _ ≤ _ := by gcongr; exact Real.one_le_rpow (by norm_num) (by positivity)
    have h11 : ((3 : ℝ) ^ d) ^ (k - m).toNat ≤ Real.exp (d * Real.log 3 * N) := by
      have h12 : Real.exp (d * Real.log 3 * N) = ((3 : ℝ) ^ d) ^ N := by
        rw [Real.exp_mul, mul_comm (d : ℝ), Real.exp_mul, Real.exp_log three_pos, Real.rpow_natCast,
          Real.rpow_natCast]
      rw [h12]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by lia)
    calc _ ≤ Real.exp (d * Real.log 3 * N) * Real.exp (-lev k m) := by gcongr
      _ = Real.exp (d * Real.log 3 * N - lev k m) := by rw [← Real.exp_add]; rfl
      _ ≤ _ := by
        rw [one_mul, hNabs]
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith

end ScalarMultifractal.One.Diff.Core
