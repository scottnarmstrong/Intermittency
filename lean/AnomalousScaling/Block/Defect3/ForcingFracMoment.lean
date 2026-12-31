module

public import AnomalousScaling.Block.Defect3.ForcingBand
public import AnomalousScaling.Block.Defect3.ForcingShell
import AnomalousScaling.Block.Defect3.ForcingSeries
import AnomalousScaling.Block.Defect3.ForcingMoment
import AnomalousScaling.Block.Defect3.EnergyMoment
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Fractional forcing moment

The square sum is first estimated as an extended random variable, so
finiteness follows from the moment and justifies taking the real value.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.Block

private theorem blk_forcing_rms_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β : ℝ} {g : ℕ} (i k m : ℤ)
    {r B C : ℝ} (hr : 2 ≤ r) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hC' : (∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2) *
          max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
        ENNReal.ofReal ((3 : ℝ) ^ (β * ((m : ℝ) - min ((k : ℝ) + 2 - n) m))) ^ 2)
        ≤ ENNReal.ofReal (C * (1 + (g : ℝ))))
    (F : ℤ → Ω → ℝ) (hF0 : ∀ l ω, 0 ≤ F l ω)
    (hF : ∀ l, Measurable (F l) ∧ eLpNorm (F l) (ENNReal.ofReal (2 * r)) μ ≤
      ENNReal.ofReal (B * (3 : ℝ) ^ (β * ((m : ℝ) - min l m)))) :
    let R := fun ω ↦ (∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2) *
          max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
        ENNReal.ofReal (F (k + 2 - n) ω ^ 2)) ^ (1 / 2 : ℝ)
    Measurable R ∧ (∀ᵐ ω ∂μ, R ω ≠ ∞) ∧
      eLpNorm (fun ω ↦ (R ω).toReal) (ENNReal.ofReal (2 * r)) μ ≤
        ENNReal.ofReal (B * Real.sqrt (C * (1 + (g : ℝ)))) := by
  intro R
  let W (n : ℕ) := ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2) *
    max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0))
  let D (n : ℕ) := (3 : ℝ) ^ (β * ((m : ℝ) - min ((k : ℝ) + 2 - n) m))
  have hD (n : ℕ) : B * D n = B * (3 : ℝ) ^ (β * ((m : ℝ) - min (k + 2 - (n : ℤ)) m)) := by
    simp [D, Int.cast_min]
  have hR : Measurable R := (Measurable.tsum fun n : ℕ ↦
    (((hF (k + 2 - n)).1.pow_const 2).ennreal_ofReal.const_mul (W n))).pow_const _
  have h := blk_weighted_rms_moment (μ := μ) (q := 2 * r) (by linarith) W
    (fun n : ℕ ↦ F (k + 2 - n)) (fun n ↦ (hF _).1) (fun n ω ↦ hF0 _ ω) (fun n ↦ B * D n)
    (fun n ↦ hD n ▸ (hF _).2)
  have he (n : ℕ) : W n * ENNReal.ofReal (B * D n) ^ 2 =
      ENNReal.ofReal B ^ 2 * (W n * ENNReal.ofReal (D n) ^ 2) := by
    rw [ENNReal.ofReal_mul hB, mul_pow]
    ring
  simp_rw [he] at h
  rw [ENNReal.tsum_mul_left] at h
  have hnorm : eLpNorm R (ENNReal.ofReal (2 * r)) μ ≤
      ENNReal.ofReal (B * Real.sqrt (C * (1 + (g : ℝ)))) := by
    refine h.trans ((ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hC') (by norm_num)).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ C * (1 + (g : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.ofReal_mul hB]
  have hp : 0 < 2 * r := by linarith
  have hfinite : ∀ᵐ ω ∂μ, R ω ≠ ∞ := by
    have H := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnorm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp)
      ENNReal.ofReal_ne_top hR.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at H
    simp only [enorm_eq_self] at H
    have H' : (∫⁻ ω, R ω ^ (2 * r) ∂μ) ≠ ∞ := fun hz ↦
      H (hz ▸ ENNReal.top_rpow_of_pos (one_div_pos.2 hp))
    filter_upwards [ae_lt_top (hR.pow_const (2 * r)) H'] with ω hω htop
    rw [htop, ENNReal.top_rpow_of_pos hp] at hω
    exact lt_irrefl _ hω
  refine ⟨hR, hfinite, (eLpNorm_mono_enorm hR.ennreal_toReal.aestronglyMeasurable
    (fun ω ↦ ?_)).trans hnorm⟩
  rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
  exact ENNReal.ofReal_toReal_le

/-- A measurable majorant for the fractional partition forcing. Its moment
has the factor ((1+g)^{3/2}3^{sg}) from AZ Step 3. -/
theorem blk_exists_frac_forcing_majorant (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      0 < γ → γ ≤ γ₀ →
      ∀ (L m : ℤ) (g : ℕ), m - L = g → (3 : ℝ) ^ (γ * (g + 2 : ℝ)) ≤ 2 →
      ∀ (x y : Vec d) (i : ℤ), L - 1 ≤ i → i ≤ m → cube y i ⊆ cube x m →
      ∀ (u : (ℤ → ShellField d) → Vec d → ℝ), (∀ ω, MemLp (u ω) 2 (volume.restrict (cube x m))) →
      ∀ r B β : ℝ, 2 ≤ r → 0 ≤ B → 0 ≤ β → 2 * β ≤ 1 → β * ((g : ℝ) + 2) ≤ 1 →
      (∀ l : ℤ, let F := fun ω ↦ averagedOscillation x m l (u ω) (cube y i)
        Measurable F ∧ eLpNorm F (ENNReal.ofReal (2 * r)) M.P.toMeasure ≤
          ENNReal.ofReal (B * (3 : ℝ) ^ (β * ((m : ℝ) - min l m)))) →
      ∃ U : (ℤ → ShellField d) → ℝ, Measurable U ∧
        (∀ᵐ ω ∂M.P.toMeasure,
          fracSeminorm s (cube y i) (partitionForcingBand ω L m x m (u ω)) ≠ ∞ ∧
          AnomalousScaling.FirstOrder.foForcing (Annealed.sigmaBar M L) s y i
            (partitionForcingBand ω L m x m (u ω)) ≤ U ω) ∧
        eLpNorm U (ENNReal.ofReal r) M.P.toMeasure ≤
          ENNReal.ofReal (C * B * Real.sqrt ((r + g) * γ) *
            (1 + (g : ℝ)) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (s * g)) := by
  obtain ⟨A, δ, hA, hδ, hS⟩ := blk_exists_forcing_shell_moment d cstar hcstar
  obtain ⟨D, hD, hDle⟩ := blk_exists_partition_forcing_band_frac_le d hs
  obtain ⟨H, hH, hHle⟩ := blk_exists_forcing_series_le
  let C := D * (2 * A) * Real.sqrt H
  refine ⟨C, δ, by dsimp only [C]; positivity, hδ, ?_⟩
  intro γ M hM hγ hγδ L m g hg hsmall x y i hiL him hsub u hu r B β hr hB hβ hβ2 hβg hF
  let J := Finset.Ioc L m
  let μ := M.P.toMeasure
  let F l (ω : ℤ → ShellField d) := averagedOscillation x m l (u ω) (cube y i)
  let W k (n : ℕ) := ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2) *
          max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0))
  let R k ω := (∑' n : ℕ, W k n * ENNReal.ofReal (F (k + 2 - n) ω ^ 2)) ^ (1 / 2 : ℝ)
  let P (k : ℤ) := (3 : ℝ) ^ min (s * ((i : ℝ) - k)) ((i : ℝ) - k)
  let T k (ω : ℤ → ShellField d) := Root.shellSize 0 k (foNbhd k (cube y i)) (ω k)
  let σ : ℝ := Annealed.sigmaBar M L
  let S k ω := σ⁻¹ * (T k ω).toReal
  let U ω := D * ∑ k ∈ J, P k * (S k ω * (R k ω).toReal)
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hR (k : ℤ) (hk : k ∈ J) : Measurable (R k) ∧
      (∀ᵐ ω ∂μ, R k ω ≠ ∞) ∧ eLpNorm (fun ω ↦ (R k ω).toReal) (ENNReal.ofReal (2 * r)) μ ≤
        ENNReal.ofReal (B * Real.sqrt (H * (1 + (g : ℝ)))) := by
    have hk' := Finset.mem_Ioc.1 hk
    exact blk_forcing_rms_bound i k m hr hB hH.le
      (hHle β g hβ hβ2 hβg i k m L hg hiL him hk'.1 hk'.2) F
      (fun _ _ ↦ Real.sqrt_nonneg _) hF
  have hT (k : ℤ) (ω : ℤ → ShellField d) : T k ω ≠ ∞ :=
    (chain_shellSize_enlarged k (ω k) (isBox_cube y i).isBounded).1
  refine ⟨U, ?_, ?_, ?_⟩
  · apply Measurable.const_mul
    refine Finset.measurable_fun_sum _ fun k hk ↦ ?_
    have hSm : Measurable (S k) :=
      ((Root.measurable_shellSize 0 k (foNbhd k (cube y i))).comp
        (measurable_pi_apply k)).ennreal_toReal.const_mul _
    exact (hSm.mul (hR k hk).1.ennreal_toReal).const_mul _
  · have hfin : ∀ᵐ ω ∂μ, ∀ k ∈ J, R k ω ≠ ∞ :=
      (ae_all_iff.2 fun k ↦ by
        by_cases hk : k ∈ J
        · exact (hR k hk).2.1.mono fun _ h _ ↦ h
        · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hk h))
    filter_upwards [hfin] with ω hω
    have h := hDle ω x y L m i hsub (u ω) (hu ω)
    change ENNReal.ofReal ((3 : ℝ) ^ (s * i)) *
      fracSeminorm s (cube y i) (partitionForcingBand ω L m x m (u ω)) ≤
        ENNReal.ofReal D * ∑ k ∈ J, T k ω * ENNReal.ofReal (P k) * R k ω at h
    have htop : (ENNReal.ofReal D * ∑ k ∈ J, T k ω * ENNReal.ofReal (P k) * R k ω) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.sum_ne_top.2 fun k hk ↦ ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (hT k ω) ENNReal.ofReal_ne_top) (hω k hk))
    have hfinite : fracSeminorm s (cube y i) (partitionForcingBand ω L m x m (u ω)) ≠ ∞ := by
      have h' := ne_top_of_le_ne_top htop h
      intro hz
      rw [hz, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos three_pos _))] at h'
      exact h' rfl
    refine ⟨hfinite, ?_⟩
    have h' := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono htop h) (inv_nonneg.2 hσ.le)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg three_pos.le _),
      ENNReal.toReal_ofReal hD.le, ENNReal.toReal_sum (fun k hk ↦ ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (hT k ω) ENNReal.ofReal_ne_top) (hω k hk))] at h'
    refine h'.trans_eq ?_
    dsimp only [U, S]
    rw [mul_left_comm _ D, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg three_pos.le _)]
      ring
  · have hr0 : 0 < r := by linarith
    have ha : 0 ≤ A * Real.sqrt ((2 * r + (g : ℝ)) * γ) := by positivity
    have hb : 0 ≤ B * Real.sqrt (H * (1 + (g : ℝ))) := by positivity
    have hqC := blk_weighted_sum_moment (μ := μ) (q := r) (B :=
      (A * Real.sqrt ((2 * r + (g : ℝ)) * γ)) * (B * Real.sqrt (H * (1 + (g : ℝ)))))
      (by linarith) (mul_nonneg ha hb) J P (fun _ _ ↦ Real.rpow_nonneg three_pos.le _)
      (fun k ω ↦ S k ω * (R k ω).toReal) fun k hk ↦
        blk_eLpNorm_mul_le hr0
          (hS γ M hM hγ hγδ L m g hg hsmall y i k him (Finset.mem_Ioc.1 hk).1
            (Finset.mem_Ioc.1 hk).2 (2 * r) (by linarith)) (hR k hk).2.2 ha
    have hcard : J.card = g := by dsimp only [J]; rw [Int.card_Ioc]; omega
    have hsum : (∑ k ∈ J, P k) ≤ (g : ℝ) * (3 : ℝ) ^ (s * g) := by
      calc
        _ ≤ ∑ _k ∈ J, (3 : ℝ) ^ (s * g) := Finset.sum_le_sum fun k hk ↦ by
          have hki : i - k ≤ (g : ℤ) := by have := (Finset.mem_Ioc.1 hk).1; omega
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hki) hs.1.le)
        _ = _ := by simp [hcard, nsmul_eq_mul]
    change eLpNorm (D • fun ω ↦ ∑ k ∈ J, P k * (S k ω * (R k ω).toReal))
      (ENNReal.ofReal r) μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hD.le]
    refine (mul_le_mul' le_rfl hqC).trans ?_
    rw [← ENNReal.ofReal_mul hD.le]
    apply ENNReal.ofReal_le_ofReal
    have hsqrt : Real.sqrt ((2 * r + (g : ℝ)) * γ) ≤ 2 * Real.sqrt ((r + (g : ℝ)) * γ) := by
      have hh : (2 * r + (g : ℝ)) * γ ≤ 4 * ((r + (g : ℝ)) * γ) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hγ.le
        linarith [Nat.cast_nonneg (α := ℝ) g]
      exact (Real.sqrt_le_sqrt hh).trans_eq (by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num])
    have hpow : (1 + (g : ℝ)) ^ (3 / 2 : ℝ) = (1 + (g : ℝ)) * Real.sqrt (1 + (g : ℝ)) := by
      rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_add_one (by positivity)]
      norm_num
    calc
      _ ≤ D * (((g : ℝ) * (3 : ℝ) ^ (s * g)) *
        (A * (2 * Real.sqrt ((r + (g : ℝ)) * γ)) * (B * Real.sqrt (H * (1 + (g : ℝ)))))) := by
        gcongr
      _ ≤ D * (((1 + (g : ℝ)) * (3 : ℝ) ^ (s * g)) *
        (A * (2 * Real.sqrt ((r + (g : ℝ)) * γ)) * (B * Real.sqrt (H * (1 + (g : ℝ)))))) := by
        gcongr
        linarith
      _ = _ := by dsimp only [C]; rw [hpow, Real.sqrt_mul hH.le]; ring

end AnomalousScaling.Block
