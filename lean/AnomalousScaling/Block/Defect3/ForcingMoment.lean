module

public import AnomalousScaling.Block.Defect3.ForcingBand
public import AnomalousScaling.Block.Defect3.ForcingShell
import AnomalousScaling.Block.Defect3.ForcingSeries
import AnomalousScaling.Block.Defect3.EnergyMoment
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.ChainB.Oscillation

/-!
# Moments for the partition forcing

The (L^2) forcing uses the affine correction's oscillations. The
fractional forcing uses the full solution's oscillations, with a square
sum of the forcing weights. Both estimates hold for the same fresh band.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.Block

/-- Minkowski’s inequality for the weighted finite sums of forcing terms. -/
theorem blk_weighted_sum_moment {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q B : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B) (I : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (F : ι → Ω → ℝ)
    (hF : ∀ i ∈ I, eLpNorm (F i) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω ↦ ∑ i ∈ I, w i * F i ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((∑ i ∈ I, w i) * B) := by
  let G := fun i ↦ w i • F i
  rw [show (fun ω ↦ ∑ i ∈ I, w i * F i ω) = ∑ i ∈ I, G i from
    funext fun ω ↦ (Finset.sum_apply ω I G).symm, Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ mul_nonneg (hw i hi) hB)]
  exact (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hq)).trans (Finset.sum_le_sum fun i hi ↦ by
    change eLpNorm (w i • F i) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hw i hi), ENNReal.ofReal_mul (hw i hi)]
    exact mul_le_mul' le_rfl (hF i hi))

private theorem blk_short_scale_weights_le (i k : ℤ) :
    (∑ l ∈ Finset.Ioc (min k i) (k + 2), (3 : ℝ) ^ (l - k)) ≤ 14 := by
  let J := Finset.Ioc (min k i) (k + 2)
  let t (l : ℤ) := (k + 2 - l).toNat
  have ht (l : ℤ) (hl : l ∈ J) : (t l : ℤ) = k + 2 - l :=
    Int.toNat_of_nonneg (by have := (Finset.mem_Ioc.1 hl).2; omega)
  have he (l : ℤ) (hl : l ∈ J) : (3 : ℝ) ^ (l - k) = 9 * (1 / 3 : ℝ) ^ t l := by
    rw [show l - k = 2 - (t l : ℤ) by rw [ht l hl]; ring, zpow_sub₀ (by norm_num),
      zpow_natCast]
    rw [div_pow]
    norm_num [div_eq_mul_inv]
  have hinj : Set.InjOn t (↑J : Set ℤ) := by
    intro l hl l' hl' h
    have := ht l hl
    have := ht l' hl'
    omega
  calc
    _ = ∑ l ∈ J, 9 * (1 / 3 : ℝ) ^ t l := Finset.sum_congr rfl he
    _ = ∑ n ∈ J.image t, 9 * (1 / 3 : ℝ) ^ n := (Finset.sum_image (f := fun n : ℕ ↦ 9 * (1 / 3 : ℝ) ^ n) hinj).symm
    _ ≤ ∑' n : ℕ, 9 * (1 / 3 : ℝ) ^ n :=
      Summable.sum_le_tsum _ (fun n _ ↦ by positivity)
        ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)).mul_left 9)
    _ ≤ _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

private theorem blk_forcing_l2_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L i m : ℤ) (g : ℕ) (hg : m - L = g) (hi : L - 1 ≤ i)
    {r A B γ : ℝ} (hr : 2 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (S F : ℤ → Ω → ℝ)
    (hS : ∀ k ∈ Finset.Ioc L m, eLpNorm (S k) (ENNReal.ofReal (2 * r)) μ ≤
      ENNReal.ofReal (A * Real.sqrt ((2 * r + g) * γ)))
    (hF : ∀ l : ℤ, L ≤ l → eLpNorm (F l) (ENNReal.ofReal (2 * r)) μ ≤
      ENNReal.ofReal (B * (1 + (g : ℝ)) * Real.sqrt (2 * r * γ))) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.Ioc L m, S k ω *
      ∑ l ∈ Finset.Ioc (min k i) (k + 2), (3 : ℝ) ^ (l - k) * F l ω)
      (ENNReal.ofReal r) μ ≤ ENNReal.ofReal
        (56 * A * B * r * γ * (1 + (g : ℝ)) ^ (5 / 2 : ℝ)) := by
  let I := Finset.Ioc L m
  let W (k : ℤ) := fun ω ↦ ∑ l ∈ Finset.Ioc (min k i) (k + 2), (3 : ℝ) ^ (l - k) * F l ω
  let a := A * Real.sqrt ((2 * r + (g : ℝ)) * γ)
  let b := 14 * (B * (1 + (g : ℝ)) * Real.sqrt (2 * r * γ))
  have hr0 : 0 < r := by linarith
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hW (k : ℤ) (hk : k ∈ I) : eLpNorm (W k) (ENNReal.ofReal (2 * r)) μ ≤ ENNReal.ofReal b := by
    refine (blk_weighted_sum_moment (by linarith : 1 ≤ 2 * r) (by positivity)
      (Finset.Ioc (min k i) (k + 2)) (fun l ↦ (3 : ℝ) ^ (l - k)) (fun _ _ ↦ by positivity) F
      (fun l hl ↦ hF l (by
        have hkl := (Finset.mem_Ioc.1 hk).1
        have hli := (Finset.mem_Ioc.1 hl).1
        omega))).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (blk_short_scale_weights_le i k) (by positivity))
  have hs := blk_weighted_sum_moment (μ := μ) (B := a * b) (by linarith : 1 ≤ r)
      (mul_nonneg ha hb) I (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
      (fun k ω ↦ S k ω * W k ω) fun k hk ↦ blk_eLpNorm_mul_le hr0 (hS k hk) (hW k hk) ha
  have hcard : I.card = g := by dsimp only [I]; rw [Int.card_Ioc]; omega
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hs
  refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
  have hg1 : 0 ≤ 1 + (g : ℝ) := by positivity
  have hmul : (2 * r + (g : ℝ)) * γ ≤ 2 * r * γ * (1 + (g : ℝ)) := by
    rw [mul_right_comm (2 * r)]
    apply mul_le_mul_of_nonneg_right _ hγ
    nlinarith only [mul_nonneg (show 0 ≤ 2 * r - 1 by linarith) (Nat.cast_nonneg (α := ℝ) g)]
  have hsqrt : Real.sqrt ((2 * r + (g : ℝ)) * γ) ≤
      Real.sqrt (2 * r * γ) * Real.sqrt (1 + (g : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hmul
  have hpow : (1 + (g : ℝ)) ^ (5 / 2 : ℝ) = (1 + (g : ℝ)) ^ 2 * Real.sqrt (1 + (g : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add (by positivity)]
    norm_num
  dsimp only [a, b]
  rw [hpow]
  calc
    _ ≤ (g : ℝ) * (A * (Real.sqrt (2 * r * γ) * Real.sqrt (1 + (g : ℝ))) *
        (14 * (B * (1 + (g : ℝ)) * Real.sqrt (2 * r * γ)))) := by gcongr
    _ = (28 * A * B * r * γ * ((g : ℝ) * (1 + (g : ℝ)))) * Real.sqrt (1 + (g : ℝ)) := by
      have hh := Real.sq_sqrt (show 0 ≤ 2 * r * γ by positivity)
      linear_combination ((g : ℝ) * A * 14 * B * (1 + (g : ℝ)) * Real.sqrt (1 + (g : ℝ))) * hh
    _ ≤ _ := by
      have hm : (g : ℝ) * (1 + (g : ℝ)) ≤ (1 + (g : ℝ)) ^ 2 := by nlinarith
      have hl := mul_le_mul_of_nonneg_left hm
        (show 0 ≤ 28 * A * B * r * γ * Real.sqrt (1 + (g : ℝ)) by positivity)
      have hr := mul_nonneg (show 0 ≤ 28 * A * B * r * γ by positivity)
        (show 0 ≤ (1 + (g : ℝ)) ^ 2 * Real.sqrt (1 + (g : ℝ)) by positivity)
      nlinarith only [hl, hr]

/-- A measurable majorant for the normalized (L^2) partition forcing.
The inputs are the spatial oscillation moments of the affine correction. -/
theorem blk_exists_l2_forcing_majorant (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      0 < γ → γ ≤ γ₀ →
      ∀ (L m : ℤ) (g : ℕ), m - L = g → (3 : ℝ) ^ (γ * (g + 2 : ℝ)) ≤ 2 →
      ∀ (x y : Vec d) (i : ℤ), L - 1 ≤ i → i ≤ m → cube y i ⊆ cube x m →
      ∀ (f : (ℤ → ShellField d) → Vec d → ℝ), (∀ ω, MemLp (f ω) 2 (volume.restrict (cube x m))) →
      ∀ r B : ℝ, 2 ≤ r → 0 ≤ B →
      (∀ l : ℤ, L ≤ l →
        let F := fun ω ↦ averagedOscillation x m l (f ω) (cube y i)
        Measurable F ∧ eLpNorm F (ENNReal.ofReal (2 * r)) M.P.toMeasure ≤
          ENNReal.ofReal (B * (1 + (g : ℝ)) * Real.sqrt (2 * r * γ))) →
      ∃ U : (ℤ → ShellField d) → ℝ, Measurable U ∧
        (∀ ω, (Annealed.sigmaBar M L : ℝ)⁻¹ *
          normalizedL2On (cube y i) (fun z ↦ vecNorm (partitionForcingBand ω L m x m (f ω) z))
          ≤ U ω) ∧
        eLpNorm U (ENNReal.ofReal r) M.P.toMeasure ≤
          ENNReal.ofReal (C * B * r * γ * (1 + (g : ℝ)) ^ (5 / 2 : ℝ)) := by
  obtain ⟨A, δ, hA, hδ, hS⟩ := blk_exists_forcing_shell_moment d cstar hcstar
  obtain ⟨D, hD, hDle⟩ := blk_exists_partition_forcing_band_L2_le d
  refine ⟨D * 56 * A, δ, by positivity, hδ, ?_⟩
  intro γ M hM hγ hγδ L m g hg hsmall x y i hiL him hsub f hf r B hr hB hF
  let S k (ω : ℤ → ShellField d) := (Annealed.sigmaBar M L : ℝ)⁻¹ *
    (Root.shellSize 0 k (foNbhd k (cube y i)) (ω k)).toReal
  let F l (ω : ℤ → ShellField d) := averagedOscillation x m l (f ω) (cube y i)
  let U ω := D * ∑ k ∈ Finset.Ioc L m, S k ω *
    ∑ l ∈ Finset.Ioc (min k i) (k + 2), (3 : ℝ) ^ (l - k) * F l ω
  refine ⟨U, ?_, ?_, ?_⟩
  · apply Measurable.const_mul
    refine Finset.measurable_fun_sum _ fun k hk ↦ ?_
    have hSm : Measurable (S k) :=
      ((Root.measurable_shellSize 0 k (foNbhd k (cube y i))).comp
        (measurable_pi_apply k)).ennreal_toReal.const_mul _
    refine hSm.mul (Finset.measurable_fun_sum _ fun l hl ↦ ?_)
    have hkL := (Finset.mem_Ioc.1 hk).1
    have hli := (Finset.mem_Ioc.1 hl).1
    exact (hF l (by omega)).1.const_mul _
  · intro ω
    have h := mul_le_mul_of_nonneg_left (hDle ω x y L m i hsub (f ω) (hf ω))
      (inv_nonneg.2 (Annealed.sigmaBar M L).2.le)
    refine h.trans_eq ?_
    dsimp only [U, S, F]
    rw [mul_left_comm _ D, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have h := blk_forcing_l2_moment L i m g hg hiL hr hA.le hB hγ.le S F
      (fun k hk ↦ hS γ M hM hγ hγδ L m g hg hsmall y i k him (Finset.mem_Ioc.1 hk).1
        (Finset.mem_Ioc.1 hk).2 (2 * r) (by linarith)) (fun l hl ↦ (hF l hl).2)
    change eLpNorm (D • fun ω ↦ ∑ k ∈ Finset.Ioc L m, S k ω *
      ∑ l ∈ Finset.Ioc (min k i) (k + 2), (3 : ℝ) ^ (l - k) * F l ω)
      (ENNReal.ofReal r) M.P.toMeasure ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hD.le]
    refine (mul_le_mul' le_rfl h).trans_eq ?_
    rw [← ENNReal.ofReal_mul hD.le]
    congr 1
    ring

end AnomalousScaling.Block
