module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.Root.Defs.Shell
public import Homogenization.Sobolev.L2Ambient
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# The `L²` bound for the partition forcing

AZ Lemma `l.two.chain`(b), `sections/09-two-levels.tex:130` and `:178-186`: for a box `V ⊆ Ξ` of
scale `i`,
`‖𝔊_k(φ)‖_{L̲²(V)} ≤ C 𝔰 ∑_{k∧i < l ≤ k+2} 3^{l-k} M̄_l(φ; V)`,
with `𝔰 = 𝔰_k(V + (-3^{k+1}, 3^{k+1})^d)`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- Minkowski's inequality in `L²`, for a function dominated by a finite sum. -/
private theorem chain_sqrt_integral_le_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : Finset ι) {f : α → ℝ} {g : ι → α → ℝ} (hg : ∀ t ∈ T, MemLp (g t) 2 μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : ∀ᵐ x ∂μ, f x ≤ ∑ t ∈ T, g t x) :
    Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤ ∑ t ∈ T, Real.sqrt (∫ x, g t x ^ 2 ∂μ) := by
  have hnorm : ∀ {h : α → ℝ}, MemLp h 2 μ →
      eLpNorm h 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, h x ^ 2 ∂μ)) := fun {h} hh ↦ by
    rw [hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]
  have hsum : MemLp (fun x ↦ ∑ t ∈ T, g t x) 2 μ := memLp_finsetSum _ hg
  have h1 : ∫ x, f x ^ 2 ∂μ ≤ ∫ x, (∑ t ∈ T, g t x) ^ 2 ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hsum.integrable_sq ?_
    filter_upwards [hf0, hf] with x h0 h
    exact pow_le_pow_left₀ h0 h 2
  refine (Real.sqrt_le_sqrt h1).trans ?_
  have h2 := eLpNorm_sum_le (μ := μ) (f := g) (s := T) (p := 2) one_le_two
  rw [show (∑ t ∈ T, g t) = fun x ↦ ∑ t ∈ T, g t x from funext fun x ↦ Finset.sum_apply _ _ _,
    hnorm hsum, Finset.sum_congr rfl fun t ht ↦ hnorm (hg t ht),
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _,
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)] at h2
  exact h2

private theorem chain_normalized_le_sum {ι : Type*} (T : Finset ι) {V : Set (Vec d)}
    (hV : MeasurableSet V) {f : Vec d → ℝ} {g : ι → Vec d → ℝ}
    (hg : ∀ t ∈ T, MemLp (g t) 2 (volume.restrict V)) (hf0 : ∀ x ∈ V, 0 ≤ f x)
    (hf : ∀ x ∈ V, f x ≤ ∑ t ∈ T, g t x) :
    normalizedL2On V f ≤ ∑ t ∈ T, normalizedL2On V (g t) := by
  have hc : 0 ≤ (volume V).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  simp only [normalizedL2On, volumeAverage, Real.sqrt_mul hc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (chain_sqrt_integral_le_sum T hg ((ae_restrict_mem hV).mono hf0)
      ((ae_restrict_mem hV).mono hf)) (Real.sqrt_nonneg _)

/-- The `L²` bound on a box of scale below `k` at each of its points (`09:182-185`). -/
private theorem chain_normalized_forcing_le_small (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ShellField d) (k i : ℤ) (z : Vec d) (mΞ : ℤ) (V : Set (Vec d)),
      IsBox V i → i < k → V ⊆ cube z mΞ → ∀ φ : Vec d → ℝ,
      MemLp φ 2 (volume.restrict (cube z mΞ)) → ∀ s : ℝ, 0 ≤ s →
      (∀ w ∈ V, Root.shellWeight k j w ≤ s) → ∀ x ∈ V,
      normalizedL2On V (fun w ↦ vecNorm (partitionForcing j k z mΞ φ w)) ≤
        C * s * ∑ t ∈ Finset.Ioc i (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x := by
  obtain ⟨C0, hC0, hg⟩ := chain_partitionShell_pointwise d
  set A : ℝ := Real.sqrt (6 ^ d) + Real.sqrt (12 ^ d) with hA
  have hA0 : 0 < A := add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_nonneg _)
  refine ⟨2 ^ d * C0 * A, by positivity, fun j k i z mΞ V hV hik hVΞ φ hφ s hs0 hs x hx ↦ ?_⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have hVm := hV.measurableSet
  have hVfin : volume V ≠ ⊤ := hV.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVfin
  have hVpos := hV.volume_toReal_pos
  obtain ⟨Y, hY⟩ := chain_exists_index k hV.isBounded
  set c : (Fin d → ℤ) → ℝ :=
    fun y ↦ volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) φ with hc
  set K : ℝ := C0 * (3 : ℝ) ^ (-k) * s with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hC0.le (zpow_nonneg zero_le_three _)) hs0
  have hik' : (3 : ℝ) ^ i * 3 ≤ (3 : ℝ) ^ k := by
    rw [← zpow_add_one₀ (three_ne_zero' ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by lia)
  obtain ⟨a, b, hVab, hab⟩ := id hV
  have hmemV : ∀ w ∈ V, ∀ n, a n < w n ∧ w n < b n := fun w hw n ↦ by
    rw [hVab] at hw
    exact hw n (Set.mem_univ n)
  have hcard : Y.card ≤ 2 ^ d := by
    refine chain_card_meet (A := V) (k := k) a (c := 1 / 3) (by norm_num) (fun w hw n ↦ ?_)
      fun y hy ↦ (hY y).1 hy
    have h := hmemV w hw n
    exact ⟨h.1.le, by linarith only [h.2, (hab n).2, hik']⟩
  set S : ℝ := ∑ t ∈ Finset.Ioc i (k + 2), (3 : ℝ) ^ t * chainOsc z mΞ φ t x with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (chainOsc_nonneg _ _ _ _ _)
  have hVφ : MemLp φ 2 (volume.restrict V) := hφ.mono_measure (Measure.restrict_mono hVΞ le_rfl)
  -- each cell
  have hcell : ∀ y ∈ Y, normalizedL2On V (fun w ↦ φ w - c y) ≤ A * S := by
    intro y hy
    obtain ⟨p, hpS, hpV⟩ := (hY y).1 hy
    have hxΞ := hVΞ hx
    obtain ⟨hsub, hvol⟩ := chain_box_subset hV hVΞ hx
    set m := volumeAverage (cube x (i + 1) ∩ cube z mΞ) φ with hm
    have h1 : normalizedL2On V (fun w ↦ φ w - m) ≤
        Real.sqrt (12 ^ d) * ((3 : ℝ) ^ (i + 1) * chainOsc z mΞ φ (i + 1) x) :=
      chain_normalized_sub_le hsub hVpos hvol hφ
    have hxy : ∀ n, |x n - (3 : ℝ) ^ k * y n| ≤ (3 : ℝ) ^ (k + 1) := fun n ↦ by
      have h2 := abs_le.1 (chain_mem_support.1 hpS n)
      have h4 := hmemV x hx n
      have h5 := hmemV p hpV n
      rw [zpow_add_one₀ (three_ne_zero' ℝ), abs_le]
      constructor <;> linarith only [h2.1, h2.2, h4.1, h4.2, h5.1, h5.2, (hab n).2, hik', h3]
    have h2 := chain_telescope (i := i) (k := k) hik.le hxΞ ⟨p, hpS, hVΞ hpV⟩ hxy hφ
    have h3' : normalizedL2On V (fun w ↦ φ w - c y) ≤
        normalizedL2On V (fun w ↦ φ w - m) + |m - c y| := by
      have h := chain_normalized_le_sum (Finset.univ : Finset (Fin 2)) hVm
        (f := fun w ↦ |φ w - c y|) (g := ![fun w ↦ |φ w - m|, fun _ ↦ |m - c y|])
        (fun t _ ↦ by
          fin_cases t
          · exact (hVφ.sub (memLp_const m)).abs
          · exact memLp_const _)
        (fun _ _ ↦ abs_nonneg _) (fun w _ ↦ by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          exact abs_sub_le _ _ _)
      have e : ∀ g : Vec d → ℝ, normalizedL2On V (fun w ↦ |g w|) = normalizedL2On V g :=
        fun g ↦ by simp only [normalizedL2On, sq_abs]
      have e' : normalizedL2On V (fun _ ↦ |m - c y|) = |m - c y| := by
        rw [normalizedL2On, volumeAverage, setIntegral_const, measureReal_def, smul_eq_mul,
          inv_mul_cancel_left₀ hVpos.ne', Real.sqrt_sq (abs_nonneg _)]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      rwa [e, e, e'] at h
    have hsplit : S = (3 : ℝ) ^ (i + 1) * chainOsc z mΞ φ (i + 1) x +
        ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ t * chainOsc z mΞ φ t x := by
      rw [hS, show Finset.Ioc i (k + 2) = insert (i + 1) (Finset.Ioc (i + 1) (k + 2)) by
          ext t
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          lia,
        Finset.sum_insert (by simp)]
    have hfirst : 0 ≤ (3 : ℝ) ^ (i + 1) * chainOsc z mΞ φ (i + 1) x :=
      mul_nonneg (zpow_nonneg zero_le_three _) (chainOsc_nonneg _ _ _ _ _)
    have hrest : 0 ≤ ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ t * chainOsc z mΞ φ t x :=
      Finset.sum_nonneg fun t _ ↦
        mul_nonneg (zpow_nonneg zero_le_three _) (chainOsc_nonneg _ _ _ _ _)
    refine h3'.trans ((add_le_add h1 h2).trans ?_)
    rw [← hA, hsplit, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hfirst) le_rfl
  have h1 : normalizedL2On V (fun w ↦ vecNorm (partitionForcing j k z mΞ φ w)) ≤
      ∑ y ∈ Y, normalizedL2On V (fun w ↦ K * |φ w - c y|) := by
    refine chain_normalized_le_sum Y hVm
      (fun y _ ↦ ((hVφ.sub (memLp_const (c y))).abs).const_mul K)
      (fun _ _ ↦ vecNorm_nonneg _) fun w hw ↦ ?_
    have e : partitionForcing j k z mΞ φ w = ∑ y ∈ Y, (φ w - c y) • partitionShell j k y w :=
      chain_tsum_eq_sum j (fun y h ↦ (hY y).2 h) hw _
    rw [e]
    refine (chain_vecNorm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    rw [chain_vecNorm_smul, mul_comm K]
    exact mul_le_mul_of_nonneg_left ((hg j k y w).1.trans
      (mul_le_mul_of_nonneg_left (hs w hw) (mul_nonneg hC0.le (zpow_nonneg zero_le_three _))))
      (abs_nonneg _)
  have h2 : ∀ y ∈ Y, normalizedL2On V (fun w ↦ K * |φ w - c y|) ≤ K * (A * S) := fun y hy ↦ by
    have e : normalizedL2On V (fun w ↦ K * |φ w - c y|) =
        K * normalizedL2On V (fun w ↦ φ w - c y) := by
      simp only [normalizedL2On, volumeAverage, mul_pow, sq_abs]
      rw [integral_const_mul, mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
    rw [e]
    exact mul_le_mul_of_nonneg_left (hcell y hy) hK0
  have hsum : (3 : ℝ) ^ (-k) * S =
      ∑ t ∈ Finset.Ioc i (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_assoc, ← zpow_add₀ (three_ne_zero' ℝ), neg_add_eq_sub]
  refine h1.trans ((Finset.sum_le_sum h2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← hsum]
  have hc2 : (Y.card : ℝ) ≤ 2 ^ d := by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hc2 (mul_nonneg hK0 (mul_nonneg hA0.le hS0))).trans_eq ?_
  rw [hK]
  ring

/-- **`l.two.chain`(b), the bound in `L²`** (`09:130`). -/
theorem two_chain_forcing_L2 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ShellField d) (k : ℤ) (z : Vec d) (mΞ : ℤ) (V : Set (Vec d)) (i : ℤ),
      IsBox V i → V ⊆ cube z mΞ → ∀ φ : Vec d → ℝ, MemLp φ 2 (volume.restrict (cube z mΞ)) →
      MemVectorL2 V (partitionForcing j k z mΞ φ) ∧
        normalizedL2On V (fun x ↦ vecNorm (partitionForcing j k z mΞ φ x)) ≤
          C * (Root.shellSize 0 k (V + Set.univ.pi fun _ : Fin d ↦
              Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) j).toReal *
            ∑ l ∈ Finset.Ioc (min k i) (k + 2),
              (3 : ℝ) ^ (l - k) * averagedOscillation z mΞ l φ V := by
  obtain ⟨C1, hC1, hlarge⟩ := chain_integral_forcing_le d
  obtain ⟨C2, hC2, hsmall⟩ := chain_normalized_forcing_le_small d
  refine ⟨Real.sqrt C1 + C2, add_pos (Real.sqrt_pos.2 hC1) hC2,
    fun j k z mΞ V i hV hVΞ φ hφ ↦ ?_⟩
  have hVm := hV.measurableSet
  refine ⟨chain_memVectorL2_forcing j k hVm hVΞ hφ, ?_⟩
  obtain ⟨ψ, hψm, hψ, hosc, hae⟩ := chain_exists_representative j k hVΞ hφ
  have hGae : normalizedL2On V (fun x ↦ vecNorm (partitionForcing j k z mΞ φ x)) =
      normalizedL2On V (fun x ↦ vecNorm (partitionForcing j k z mΞ ψ x)) :=
    congrArg (fun t ↦ Real.sqrt (_ * t))
      (integral_congr_ae (hae.mono fun x hx ↦ by simp only [hx]))
  simp only [hosc, hGae]
  set s := (Root.shellSize 0 k (V + Set.univ.pi fun _ : Fin d ↦
    Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) j).toReal with hsdef
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hs : ∀ w ∈ V, Root.shellWeight k j w ≤ s := (chain_shellSize_enlarged k j hV.isBounded).2
  set N := normalizedL2On V (fun x ↦ vecNorm (partitionForcing j k z mΞ ψ x)) with hN
  have hM0 : ∀ l, 0 ≤ averagedOscillation z mΞ l ψ V := fun l ↦ Real.sqrt_nonneg _
  set S := ∑ l ∈ Finset.Ioc (min k i) (k + 2),
    (3 : ℝ) ^ (l - k) * averagedOscillation z mΞ l ψ V with hS
  have hterm0 : ∀ l : ℤ, 0 ≤ (3 : ℝ) ^ (l - k) * averagedOscillation z mΞ l ψ V := fun l ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (hM0 l)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ hterm0 l
  have hVfin : volume V ≠ ⊤ := hV.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVfin
  have hVpos := hV.volume_toReal_pos
  have hc : 0 ≤ (volume V).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hmain : N ≤ Real.sqrt C1 * s * S ∨ N ≤ C2 * s * S := by
    rcases le_or_gt k i with h | h
    · left
      have h1 : N ≤ Real.sqrt C1 * s * averagedOscillation z mΞ (k + 2) ψ V := by
        have h2 := hlarge j k i z mΞ V hV h hVΞ ψ hψm hψ s hs0 hs
        have e1 : N = Real.sqrt ((volume V).toReal⁻¹ *
            ∫ w in V, vecNormSq (partitionForcing j k z mΞ ψ w)) := by
          simp only [hN, normalizedL2On, volumeAverage, vecNorm_sq_eq_vecNormSq]
        have e2 : Real.sqrt C1 * s * averagedOscillation z mΞ (k + 2) ψ V =
            Real.sqrt ((volume V).toReal⁻¹ *
              (C1 * s ^ 2 * ∫ w in V, chainOsc z mΞ ψ (k + 2) w ^ 2)) := by
          have e : averagedOscillation z mΞ (k + 2) ψ V = Real.sqrt ((volume V).toReal⁻¹ *
              ∫ w in V, chainOsc z mΞ ψ (k + 2) w ^ 2) := rfl
          rw [e, mul_left_comm, mul_assoc C1, Real.sqrt_mul hC1.le, Real.sqrt_mul (sq_nonneg s),
            Real.sqrt_sq hs0, mul_assoc]
        rw [e1, e2]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 hc)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.sqrt_nonneg _) hs0))
      refine le_trans ?_ (Finset.single_le_sum (fun l _ ↦ hterm0 l)
        (Finset.mem_Ioc.2 ⟨show min k i < k + 2 by lia, le_rfl⟩))
      refine le_mul_of_one_le_left (hM0 _) ?_
      rw [add_sub_cancel_left]
      norm_num
    · right
      set F : Vec d → ℝ := fun x ↦
        ∑ t ∈ Finset.Ioc i (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ ψ t x with hF
      have hN0 : 0 ≤ N := normalizedL2On_nonneg _ _
      have hCs : 0 ≤ C2 * s := mul_nonneg hC2.le hs0
      have hosc2 : ∀ t : ℤ, MemLp (fun x ↦ (3 : ℝ) ^ (t - k) * chainOsc z mΞ ψ t x) 2
          (volume.restrict V) := fun t ↦
        ((memLp_two_iff_integrable_sq (chain_measurable_osc z mΞ t hψm).aestronglyMeasurable).2
          (chain_integrable_osc_sq hVm hVΞ t hψm hψ)).const_mul _
      have h1 : normalizedL2On V (fun _ ↦ N) ≤ normalizedL2On V (fun x ↦ C2 * s * F x) := by
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hc)
        have hFint : Integrable (fun x ↦ (C2 * s * F x) ^ 2) (volume.restrict V) :=
          ((memLp_finsetSum _ fun t _ ↦ hosc2 t).const_mul _).integrable_sq
        refine setIntegral_mono_on (integrable_const _) hFint hVm fun x hx ↦
          pow_le_pow_left₀ hN0 ?_ 2
        exact hsmall j k i z mΞ V hV h hVΞ ψ hψ s hs0 hs x hx
      have h2 : normalizedL2On V (fun _ ↦ N) = N := by
        rw [normalizedL2On, volumeAverage, setIntegral_const, measureReal_def, smul_eq_mul,
          inv_mul_cancel_left₀ hVpos.ne', Real.sqrt_sq hN0]
      have h3 : normalizedL2On V (fun x ↦ C2 * s * F x) ≤
          ∑ t ∈ Finset.Ioc i (k + 2), normalizedL2On V
            (fun x ↦ C2 * s * ((3 : ℝ) ^ (t - k) * chainOsc z mΞ ψ t x)) := by
        refine chain_normalized_le_sum _ hVm (fun t _ ↦ (hosc2 t).const_mul _)
          (fun x _ ↦ mul_nonneg hCs (Finset.sum_nonneg fun t _ ↦ mul_nonneg
            (zpow_nonneg zero_le_three _) (chainOsc_nonneg _ _ _ _ _))) fun x _ ↦ ?_
        rw [hF, Finset.mul_sum]
      have h4 : ∀ t : ℤ, normalizedL2On V
            (fun x ↦ C2 * s * ((3 : ℝ) ^ (t - k) * chainOsc z mΞ ψ t x)) =
          C2 * s * ((3 : ℝ) ^ (t - k) * averagedOscillation z mΞ t ψ V) := fun t ↦ by
        have e : averagedOscillation z mΞ t ψ V = Real.sqrt ((volume V).toReal⁻¹ *
            ∫ w in V, chainOsc z mΞ ψ t w ^ 2) := rfl
        have h3t : (0 : ℝ) ≤ (3 : ℝ) ^ (t - k) := zpow_nonneg zero_le_three _
        simp only [normalizedL2On, volumeAverage, ← mul_assoc (C2 * s), mul_pow (C2 * s * _)]
        rw [integral_const_mul, e, mul_left_comm, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (mul_nonneg hCs h3t)]
      rw [h2] at h1
      refine h1.trans (h3.trans_eq ?_)
      rw [Finset.sum_congr rfl fun t _ ↦ h4 t, ← Finset.mul_sum, hS, min_eq_right h.le]
  have hsS : 0 ≤ s * S := mul_nonneg hs0 hS0
  rcases hmain with h | h
  · refine h.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC2.le) hsS
  · refine h.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hsS

end AnomalousScaling.TwoLevel
