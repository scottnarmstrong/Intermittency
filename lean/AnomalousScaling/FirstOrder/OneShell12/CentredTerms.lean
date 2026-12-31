module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Common.SubGaussian.Cond.Basic
public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.Partition
public import Algsuperdiff.Section3.Model
import AnomalousScaling.Common.SubGaussian.Cond.Law
import AnomalousScaling.FirstOrder.OneShell12.CellCentering
import AnomalousScaling.FirstOrder.OneShell12.ShellMaximum
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.MeasureTheory.Integral.Prod

/-! # The terms of the centring estimate

The conditional `L⁸` norms of the two kinds of terms of AZ 13:304-310: the square of the size of
the resampled shell, for the fine scales, and the squares of the cell sums, for the coarse ones.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {Ω : Type*} {G mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Conditional Minkowski for a finite sum. -/
theorem foCondNorm_sum_le [IsFiniteMeasure μ] (hG : G ≤ mΩ) {q : ℝ} (hq : 1 ≤ q) {ι : Type*}
    (s : Finset ι) {X : ι → Ω → ℝ≥0∞} (hX : ∀ i ∈ s, Measurable[mΩ] (X i)) :
    @foCondNorm Ω mΩ G μ q (fun ω ↦ ∑ i ∈ s, X i ω) ≤ᵐ[μ]
      fun ω ↦ ∑ i ∈ s, @foCondNorm Ω mΩ G μ q (X i) ω := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  induction s using Finset.induction_on with
  | empty =>
    have h : (fun ω : Ω ↦ (∑ i ∈ (∅ : Finset ι), X i ω) ^ q) = 0 := funext fun ω ↦ by
      rw [Finset.sum_empty, ENNReal.zero_rpow_of_pos hq0, Pi.zero_apply]
    refine .of_forall fun ω ↦ ?_
    rw [foCondNorm, h, condLExp_zero, Pi.zero_apply,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 hq0)]
    exact zero_le
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hX
    have hs : Measurable[mΩ] fun ω ↦ ∑ j ∈ s, X j ω := Finset.measurable_fun_sum s hX.2
    have h := foCondNorm_add_le (mΩ := mΩ) (μ := μ) hG hq hX.1 hs
    simp only [Finset.sum_insert hi]
    filter_upwards [h, ih hX.2] with ω h1 h2
    exact h1.trans (add_le_add le_rfl h2)

/-- A set of the conditioning σ-algebra restricts a conditional bound. -/
private theorem oneShell_condLExp_indicator_le [IsProbabilityMeasure μ] (hG : G ≤ mΩ)
    {S : Set Ω} (hS : MeasurableSet[G] S) {f g : Ω → ℝ≥0∞} (h : μ⁻[f | G] ≤ᵐ[μ] g) :
    μ⁻[S.indicator f | G] ≤ᵐ[μ] S.indicator g := by
  have he : μ⁻[S.indicator f | G] =ᵐ[μ] S.indicator (μ⁻[f | G]) := by
    refine (ae_eq_condLExp hG μ _ ((measurable_condLExp _ _ _).indicator hS)
      fun s hs ↦ ?_).symm
    rw [setLIntegral_indicator (hG _ hS), setLIntegral_indicator (hG _ hS),
      setLIntegral_condLExp hG μ _ (hS.inter hs)]
  filter_upwards [he, h] with ω h1 h2
  rw [h1]
  exact Set.indicator_le_indicator h2

/-- The conditional `L⁸` norm of the square of a variable with a conditional `ψ₂` bound, on a set
of the conditioning σ-algebra where the bound is at most `c`. -/
theorem oneShell_foCondNorm_sq_le [IsProbabilityMeasure μ] (hG : G ≤ mΩ) {X b : Ω → ℝ}
    (h : @CondPsi2Le Ω ℝ _ X b G mΩ μ) (hX : AEStronglyMeasurable[mΩ] X μ) {S : Set Ω}
    (hS : MeasurableSet[G] S) {c : Ω → ℝ} (hbc : ∀ ω ∈ S, b ω ≤ c ω)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    @foCondNorm Ω mΩ G μ 8 (S.indicator fun ω ↦ ENNReal.ofReal (κ * X ω ^ 2)) ≤ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (κ * (8 * c ω) ^ 2) := by
  have hmom := h.condLExp_enorm_rpow_le hG hX (q := 16) (by norm_num)
  have hS' := oneShell_condLExp_indicator_le (μ := μ) hG hS hmom
  have hpow : ∀ x : ℝ≥0∞, (x ^ (2 : ℕ)) ^ (8 : ℝ) = x ^ (16 : ℝ) := fun x ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hpt : (fun ω ↦ (S.indicator (fun ω ↦ ENNReal.ofReal (κ * X ω ^ 2)) ω) ^ (8 : ℝ)) =
      ENNReal.ofReal κ ^ (8 : ℝ) • S.indicator fun ω ↦ ‖X ω‖ₑ ^ (16 : ℝ) := by
    funext ω
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, ENNReal.ofReal_mul hκ,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq_abs, ← Real.norm_eq_abs,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hpow]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
        ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
  have hκtop : ENNReal.ofReal κ ^ (8 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hsmul := condLExp_smul' (mΩ := G) (P := μ) (S.indicator fun ω ↦ ‖X ω‖ₑ ^ (16 : ℝ)) hκtop
  have hb0 : ∀ᵐ ω ∂μ, 0 ≤ b ω := h.2.1.mono fun _ hω ↦ hω.1
  filter_upwards [hS', hsmul, hb0] with ω h1 h2 h3
  rw [foCondNorm, hpt, h2, Pi.smul_apply, smul_eq_mul]
  by_cases hω : ω ∈ S
  · have hc0 : 0 ≤ c ω := h3.trans (hbc ω hω)
    have h4 : μ⁻[S.indicator fun ω ↦ ‖X ω‖ₑ ^ (16 : ℝ) | G] ω ≤
        ENNReal.ofReal (8 * c ω) ^ (16 : ℝ) := by
      refine h1.trans ?_
      rw [Set.indicator_of_mem hω]
      refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
      rw [show √(16 : ℝ) = 4 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
        norm_num, show (2 : ℝ) * 4 = 8 by norm_num]
      exact mul_le_mul_of_nonneg_left (hbc ω hω) (by norm_num)
    refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl h4) (by norm_num)).trans_eq ?_
    rw [← hpow (ENNReal.ofReal (8 * c ω)), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, show (8 : ℝ) * (1 / 8) = 1 by norm_num, ENNReal.rpow_one,
      ← ENNReal.ofReal_pow (mul_nonneg (by norm_num) hc0), ← ENNReal.ofReal_mul hκ]
  · rw [Set.indicator_of_notMem hω] at h1
    rw [nonpos_iff_eq_zero.1 h1, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le

/-- The average of a component of the partition forcing of a random shell is measurable. -/
theorem oneShell_stronglyMeasurable_forcing_integral (hG : G ≤ mΩ) {K : Ω → ShellField d}
    (hK : Measurable[mΩ] K) (k : ℤ) {xV : Vec d} {mV : ℤ} (i : Fin d) {B : Set (Vec d)}
    (hB : MeasurableSet B) (hBV : B ⊆ cube xV mV) {Φ : Ω × Vec d → ℝ}
    (hΦ : Measurable[G.prod inferInstance] Φ)
    (hΦL : ∀ ω, MemLp (fun x ↦ Φ (ω, x)) 2 (volume.restrict (cube xV mV))) :
    StronglyMeasurable[mΩ] fun ω ↦
      ∫ x in B, partitionForcing (K ω) k xV mV (fun p ↦ Φ (ω, p)) x i := by
  have hb : Bornology.IsBounded B := (cube_isDomain xV mV).2.1.subset hBV
  have hμ : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨s, hs⟩ := chain_exists_index k hb
  set c : (Fin d → ℤ) → Ω → ℝ := fun y ω ↦
    volumeAverage (cube (latticePt k y) (k + 1) ∩ cube xV mV) fun x ↦ Φ (ω, x) with hc
  set F : (Fin d → ℤ) → Ω × Vec d → ℝ := fun y p ↦ Φ p - c y p.1 with hF
  have hFm : ∀ y, Measurable[G.prod inferInstance] (F y) := fun y ↦ by
    have hcm : Measurable[G] (c y) := by
      let : MeasurableSpace Ω := G
      exact (hΦ.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (cube (latticePt k y) (k + 1) ∩ cube xV mV))).measurable.const_mul _
    exact hΦ.sub (hcm.comp measurable_fst)
  have hint : ∀ ω y, IntegrableOn (fun x ↦ F y (ω, x) * partitionShell (K ω) k y x i) B :=
    fun ω y ↦ by
      have hcont : Continuous fun x ↦ partitionShell (K ω) k y x i :=
        (continuous_apply i).comp (chain_contDiff_partitionShell (K ω) k y).continuous
      obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
      have hpart : MemLp (fun x ↦ partitionShell (K ω) k y x i) ⊤ (volume.restrict B) :=
        MemLp.of_bound hcont.aestronglyMeasurable C
          ((ae_restrict_mem hB).mono fun x hx ↦ hC x (subset_closure hx))
      have hsub := ((hΦL ω).mono_measure (Measure.restrict_mono hBV le_rfl)).sub
        (memLp_const (c y ω))
      exact (hsub.fun_mul (p := 2) (q := ⊤) (r := 2) hpart).integrable one_le_two
  have he : (fun ω ↦ ∫ x in B, partitionForcing (K ω) k xV mV (fun p ↦ Φ (ω, p)) x i) =
      fun ω ↦ ∑ y ∈ s, ∫ x in B, F y (ω, x) * partitionShell (K ω) k y x i := by
    funext ω
    rw [← integral_finsetSum s fun y _ ↦ hint ω y]
    refine setIntegral_congr_fun hB fun x hx ↦ ?_
    have hh := congrFun (chain_tsum_eq_sum (K ω) (fun y ↦ (hs y).2) hx
      (fun y ↦ Φ (ω, x) - c y ω)) i
    simpa only [partitionForcing, hc, hF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh
  rw [he]
  refine (Finset.measurable_fun_sum s fun y _ ↦ ?_).stronglyMeasurable
  have h := @stronglyMeasurable_partition_cell_integral d Ω G k y i B (F y) (hFm y)
  have hpair : @Measurable Ω (Ω × ShellField d) mΩ (G.prod inferInstance)
      fun ω ↦ (ω, K ω) := (measurable_id'' hG).prodMk hK
  exact (h.measurable.comp hpair)

/-- The conditional `L⁸` norm of `A(ω) 𝔰_k(U^{[k]})²`, with `A` known and the shell fresh. -/
theorem oneShell_foCondNorm_shell_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} {G mΩ : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ], G ≤ mΩ →
      ∀ (M : ABKModel d) (k : ℤ) {K : Ω → ShellField d}, Measurable[mΩ] K →
        @Indep Ω G (MeasurableSpace.comap K inferInstance) mΩ μ →
        @Measure.map Ω (ShellField d) mΩ _ K μ =
          M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) →
        ∀ (y : Vec d) (t : ℤ) {A : Ω → ℝ≥0∞}, Measurable[G] A →
          @foCondNorm Ω mΩ G μ 8
              (fun ω ↦ A ω * Root.shellSize 0 k (foNbhd k (cube y t)) (K ω) ^ 2) ≤ᵐ[μ]
            fun ω ↦ A ω * ENNReal.ofReal
              ((C * (3 : ℝ) ^ (M.gamma * (k : ℝ))) ^ 2 * (1 + ((t - k).toNat : ℝ))) := by
  obtain ⟨C, hC, HC⟩ := eLpNorm_foNbhd_shellSize_sixteen_le d
  refine ⟨C, hC, ?_⟩
  intro Ω G mΩ μ _ hG M k K hK hind hlaw y t A hA
  set S := foNbhd k (cube y t) with hS
  set Y := Root.shellSize 0 k S with hY
  have hYm : Measurable Y := Root.measurable_shellSize _ _ _
  set a := ENNReal.ofReal ((3 : ℝ) ^ (M.gamma * (k : ℝ))) with ha
  set b := ENNReal.ofReal (C * √(1 + ((t - k).toNat : ℝ))) with hb
  have hsize : ∀ j, Y j = a * Root.shellSize M.gamma k S j := fun j ↦ by
    rw [hY, ha, Root.shellSize, Root.shellSize, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _), ← Real.rpow_add three_pos,
      add_neg_cancel, zero_mul, neg_zero]
  have h16 : ∫⁻ ω, Y (K ω) ^ (16 : ℝ) ∂μ ≤ (a * b) ^ (16 : ℝ) := by
    have h := HC M y t k
    have hm : Measurable fun ω : ℤ → ShellField d ↦ Root.shellSize M.gamma k S (ω k) :=
      (Root.measurable_shellSize _ _ _).comp (measurable_pi_apply k)
    rw [← hS, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hm.aestronglyMeasurable] at h
    simp only [enorm_eq_self, ENNReal.toReal_ofNat] at h
    have h' := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 16 by norm_num)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (16 : ℝ) ≠ 0),
      ENNReal.rpow_one] at h'
    have htr : ∫⁻ ω, Y (K ω) ^ (16 : ℝ) ∂μ =
        ∫⁻ ω : ℤ → ShellField d, Y (ω k) ^ (16 : ℝ) ∂M.P.toMeasure := by
      rw [← lintegral_map (hYm.pow_const _) hK, hlaw,
        lintegral_map (hYm.pow_const _) (measurable_pi_apply k)]
    rw [htr, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    simp only [hsize, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 16 by norm_num)]
    rw [lintegral_const_mul _ (hm.pow_const _)]
    exact mul_le_mul' le_rfl h'
  have hpow : ∀ x : ℝ≥0∞, (x ^ (2 : ℕ)) ^ (8 : ℝ) = x ^ (16 : ℝ) := fun x ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  set f : Ω × ShellField d → ℝ≥0∞ := fun p ↦ A p.1 ^ (8 : ℝ) * Y p.2 ^ (16 : ℝ) with hf
  have hfm : Measurable[G.prod inferInstance] f :=
    ((hA.pow_const _).comp measurable_fst).mul ((hYm.pow_const _).comp measurable_snd)
  have hcond := condLExp_comp_of_indep hG hK hind hfm
  have he : (fun ω ↦ (A ω * Y (K ω) ^ 2) ^ (8 : ℝ)) = fun ω ↦ f (ω, K ω) := funext fun ω ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpow]
  filter_upwards [hcond] with ω hω
  rw [foCondNorm, he, hω]
  simp only [hf]
  rw [lintegral_const_mul _ (show Measurable fun ω' ↦ Y (K ω') ^ (16 : ℝ) from
    (hYm.comp hK).pow_const _)]
  refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl h16) (by norm_num)).trans_eq ?_
  rw [← hpow (a * b), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (8 : ℝ) * (1 / 8) = 1 by norm_num, ENNReal.rpow_one]
  have h3 : 0 ≤ (3 : ℝ) ^ (M.gamma * (k : ℝ)) := Real.rpow_nonneg zero_le_three _
  rw [ha, hb, ← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_pow
    (mul_nonneg h3 (mul_nonneg hC.le (Real.sqrt_nonneg _)))]
  congr 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow]
  ring

end AnomalousScaling.FirstOrder
