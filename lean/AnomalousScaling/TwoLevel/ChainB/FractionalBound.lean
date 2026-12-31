module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.ForcingOscillation
import AnomalousScaling.TwoLevel.ChainB.Gagliardo
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.ChainB.Series
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# The fractional bound for the partition forcing

AZ Lemma `l.two.chain`(b), `sections/09-two-levels.tex:131` and `:188-202`: for a box `V ⊆ Ξ` of
scale `i` and `s ∈ (0, 1/4]`,
`3^{si} 𝔥_s(𝔊_k(φ); V) ≤ C 𝔰 3^{min{s(i-k), i-k}} (∑_{l ≤ k+2} 3^{-3(k∧i-l)_+/2} M̄_l(φ;V)²)^{1/2}`,
with `𝔰 = 𝔰_k(V + (-3^{k+1}, 3^{k+1})^d)`. The sum is written with `l = k + 2 - n`, `n ∈ ℕ`, in
`ℝ≥0∞`: it may diverge for `φ ∈ L²`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_sq)
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- **`l.two.chain`(b), the fractional bound** (`09:131`). -/
theorem two_chain_forcing_frac (d : ℕ) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ShellField d) (k : ℤ) (z : Vec d) (mΞ : ℤ) (V : Set (Vec d)) (i : ℤ),
      IsBox V i → V ⊆ cube z mΞ → ∀ φ : Vec d → ℝ, MemLp φ 2 (volume.restrict (cube z mΞ)) →
      ENNReal.ofReal ((3 : ℝ) ^ (s * i)) * fracSeminorm s V (partitionForcing j k z mΞ φ) ≤
        ENNReal.ofReal C *
          Root.shellSize 0 k (V + Set.univ.pi fun _ : Fin d ↦
            Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) j *
          ENNReal.ofReal ((3 : ℝ) ^ min (s * ((i : ℝ) - k)) ((i : ℝ) - k)) *
          (∑' n : ℕ, ENNReal.ofReal
              ((3 : ℝ) ^ (-(3 / 2) * max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
            ENNReal.ofReal (averagedOscillation z mΞ (k + 2 - n) φ V ^ 2)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C1, hC1, hlarge⟩ := chain_integral_forcing_le d
  obtain ⟨C2, hC2, hsmall⟩ := chain_oscillation_forcing_le d
  obtain ⟨C3, hC3, hscales⟩ := chain_exists_scales_le hs.1 hs.2
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 2 ^ (d + 2) * (3 : ℝ) ^ ((d : ℝ) + 2 * s) := ⟨_, rfl⟩
  have hK00 : 0 < K0 := hK0 ▸ mul_pos (by positivity) (Real.rpow_pos_of_pos three_pos _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max C1 C2 := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ lt_max_of_lt_left hC1
  refine ⟨Real.sqrt (K0 * A * C3), Real.sqrt_pos.2 (mul_pos (mul_pos hK00 hA0) hC3),
    fun j k z mΞ V i hV hVΞ φ hφ ↦ ?_⟩
  have hVm := hV.measurableSet
  have hVfin : volume V ≠ ⊤ := hV.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVfin
  have hVpos := hV.volume_toReal_pos
  have hV0 : volume V ≠ 0 := fun h ↦ by
    rw [h, ENNReal.toReal_zero] at hVpos
    exact lt_irrefl _ hVpos
  obtain ⟨ψ, hψm, hψ, hosc, hae⟩ := chain_exists_representative j k hVΞ hφ
  -- `𝔊_k(ψ)` as a finite sum on `V`
  obtain ⟨Y, hY⟩ := chain_exists_index k hV.isBounded
  obtain ⟨G, hG⟩ : ∃ G : Vec d → Vec d, G = fun x ↦ ∑ y ∈ Y,
      (ψ x - volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) ψ) •
        partitionShell j k y x := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact Finset.measurable_fun_sum _ fun y _ ↦ (hψm.sub_const _).smul
      (chain_contDiff_partitionShell j k y).continuous.measurable
  have hGV : ∀ x ∈ V, partitionForcing j k z mΞ ψ x = G x := fun x hx ↦ by
    rw [hG]
    exact chain_tsum_eq_sum j (fun y h ↦ (hY y).2 h) hx _
  have hfrac : fracSeminorm s V (partitionForcing j k z mΞ φ) = fracSeminorm s V G := by
    have h : partitionForcing j k z mΞ φ =ᵐ[volume.restrict V] G :=
      hae.trans ((ae_restrict_mem hVm).mono hGV)
    unfold fracSeminorm
    refine congrArg (fun I ↦ ((volume V)⁻¹ * I) ^ (1 / 2 : ℝ)) (lintegral_congr_ae ?_)
    filter_upwards [h] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [h] with y hy
    rw [hx, hy]
  simp only [hosc, hfrac]
  obtain ⟨hfin, hsw0⟩ := chain_shellSize_enlarged k j hV.isBounded
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (Root.shellSize 0 k (V + Set.univ.pi fun _ : Fin d ↦
      Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) j).toReal := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ ENNReal.toReal_nonneg
  have hσE : Root.shellSize 0 k (V + Set.univ.pi fun _ : Fin d ↦
      Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) j = ENNReal.ofReal σ := by
    rw [hσ, ENNReal.ofReal_toReal hfin]
  have hsw : ∀ w ∈ V, Root.shellWeight k j w ≤ σ := fun w hw ↦ hσ ▸ hsw0 w hw
  rw [hσE]
  -- the oscillations and the majorant `h`
  obtain ⟨N, hN⟩ : ∃ N : ℤ → Vec d → ℝ≥0∞,
      N = fun l x ↦ ENNReal.ofReal (chainOsc z mΞ ψ l x ^ 2) := ⟨_, rfl⟩
  have hNm : ∀ l, Measurable (N l) := fun l ↦ by
    rw [hN]
    exact ((chain_measurable_osc z mΞ l hψm).pow_const 2).ennreal_ofReal
  have hNint : ∀ (l : ℤ) (B : Set (Vec d)), MeasurableSet B → B ⊆ V →
      ENNReal.ofReal (∫ w in B, chainOsc z mΞ ψ l w ^ 2) = ∫⁻ w in B, N l w := fun l B hB hBV ↦ by
    rw [hN]
    exact ofReal_integral_eq_lintegral_ofReal
      (chain_integrable_osc_sq hB (hBV.trans hVΞ) l hψm hψ)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℤ → ℝ≥0∞,
      μ = fun l ↦ ENNReal.ofReal (averagedOscillation z mΞ l ψ V ^ 2) := ⟨_, rfl⟩
  have hμN : ∀ l, μ l = (volume V)⁻¹ * ∫⁻ w in V, N l w := fun l ↦ by
    rw [hμ]
    dsimp only
    rw [chain_averagedOscillation_sq, volumeAverage,
      ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos hVpos,
      ENNReal.ofReal_toReal hVfin, hNint l V hVm subset_rfl]
  have hμe : ∀ l, ENNReal.ofReal (averagedOscillation z mΞ l ψ V ^ 2) = μ l := fun l ↦ by rw [hμ]
  simp only [hμe]
  obtain ⟨T, hTdef⟩ : ∃ T : ℤ → ℝ≥0∞, T = fun l ↦ if l ≤ k then
      ENNReal.ofReal ((3 : ℝ) ^ (2 * (l - k))) *
        (μ (l + 1) + ∑ t ∈ Finset.Ioc (l + 1) (k + 2), ENNReal.ofReal ((3 : ℝ) ^ (t - k)) * μ t)
      else μ (k + 2) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℤ → Vec d → ℝ≥0∞, h = fun l x ↦ if l ≤ k then
      ENNReal.ofReal (C2 * σ ^ 2 * (3 : ℝ) ^ (2 * (l - k))) *
        (N (l + 1) x + ∑ t ∈ Finset.Ioc (l + 1) (k + 2),
          ENNReal.ofReal ((3 : ℝ) ^ (t - k)) * N t x)
      else ENNReal.ofReal (C1 * σ ^ 2 / ((3 : ℝ) ^ l) ^ d) *
        ∫⁻ w in cube x l ∩ V, N (k + 2) w := ⟨_, rfl⟩
  have hhyp : ∀ n : ℕ, ∀ x ∈ V, ∃ c : Vec d,
      ∫⁻ w in cube x (i - n) ∩ V, ENNReal.ofReal (vecNormSq (G w - c)) ≤
        ENNReal.ofReal (((3 : ℝ) ^ (i - n)) ^ d) * h (i - n) x := by
    intro n x hx
    obtain ⟨l, hl⟩ : ∃ l : ℤ, l = i - n := ⟨_, rfl⟩
    rw [← hl]
    have hB : IsBox (cube x l ∩ V) l := chain_isBox_cube_inter_box hV (by lia) hx
    have hBm := hB.measurableSet
    have hBV : cube x l ∩ V ⊆ V := Set.inter_subset_right
    have hBΞ := hBV.trans hVΞ
    have h3l : (0 : ℝ) < ((3 : ℝ) ^ l) ^ d := pow_pos (zpow_pos three_pos _) d
    have : IsFiniteMeasure (volume.restrict (cube x l ∩ V)) :=
      isFiniteMeasure_restrict.2 hB.isBounded.measure_lt_top.ne
    -- passage from a bound on the integral to the lower integral
    have hconv : ∀ (c : Vec d) (X : ℝ),
        ∫ w in cube x l ∩ V, vecNormSq (partitionForcing j k z mΞ ψ w - c) ≤ X →
        ∫⁻ w in cube x l ∩ V, ENNReal.ofReal (vecNormSq (G w - c)) ≤ ENNReal.ofReal X := by
      intro c X hX
      have hint : Integrable (fun w ↦ vecNormSq (partitionForcing j k z mΞ ψ w - c))
          (volume.restrict (cube x l ∩ V)) := chain_integrable_vecNormSq
        (MemLp.sub (chain_memVectorL2_forcing j k hBm hBΞ hψ) (memLp_const c))
      have e : ∫⁻ w in cube x l ∩ V, ENNReal.ofReal (vecNormSq (G w - c)) =
          ∫⁻ w in cube x l ∩ V,
            ENNReal.ofReal (vecNormSq (partitionForcing j k z mΞ ψ w - c)) :=
        setLIntegral_congr_fun hBm fun w hw ↦ by rw [hGV w (hBV hw)]
      rw [e, ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hX
    rcases le_or_gt l k with hlk | hlk
    · obtain ⟨c, hc⟩ := hsmall j k l z mΞ _ hB hlk hBΞ x
        ⟨chain_mem_cube.2 fun a ↦ by
          rw [sub_self, abs_zero]
          exact half_pos (zpow_pos three_pos _), hx⟩
        Set.inter_subset_left ψ hψ σ hσ0 fun w hw ↦ hsw w (hBV hw)
      refine ⟨c, (hconv c _ hc).trans ?_⟩
      have hvol : (volume (cube x l ∩ V)).toReal ≤ ((3 : ℝ) ^ l) ^ d := by
        rw [← chain_volume_cube x]
        exact ENNReal.toReal_mono (chain_volume_cube_ne_top _ _)
          (measure_mono Set.inter_subset_left)
      have hS0 : 0 ≤ ∑ t ∈ Finset.Ioc (l + 1) (k + 2),
          (3 : ℝ) ^ (t - k) * chainOsc z mΞ ψ t x ^ 2 :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (zpow_nonneg zero_le_three _) (sq_nonneg _)
      have hC0' : 0 ≤ C2 * σ ^ 2 * (3 : ℝ) ^ (2 * (l - k)) :=
        mul_nonneg (mul_nonneg hC2.le (sq_nonneg _)) (zpow_nonneg zero_le_three _)
      have eh : h l x = ENNReal.ofReal (C2 * σ ^ 2 * (3 : ℝ) ^ (2 * (l - k)) *
          (chainOsc z mΞ ψ (l + 1) x ^ 2 + ∑ t ∈ Finset.Ioc (l + 1) (k + 2),
            (3 : ℝ) ^ (t - k) * chainOsc z mΞ ψ t x ^ 2)) := by
        rw [hh]
        dsimp only
        rw [ite_eq_left hlk, hN, ENNReal.ofReal_mul hC0', ENNReal.ofReal_add (sq_nonneg _) hS0,
          ENNReal.ofReal_sum_of_nonneg fun t _ ↦
            mul_nonneg (zpow_nonneg zero_le_three _) (sq_nonneg _)]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_))
        rw [ENNReal.ofReal_mul (zpow_nonneg zero_le_three _)]
      rw [eh, ← ENNReal.ofReal_mul h3l.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hvol
        (mul_nonneg hC0' (add_nonneg (sq_nonneg _) hS0)))
    · have h1 := hlarge j k l z mΞ _ hB hlk.le hBΞ ψ hψm hψ σ hσ0 fun w hw ↦ hsw w (hBV hw)
      refine ⟨0, (hconv 0 (C1 * σ ^ 2 * ∫ w in cube x l ∩ V, chainOsc z mΞ ψ (k + 2) w ^ 2)
        (by simpa only [sub_zero] using h1)).trans (le_of_eq ?_)⟩
      rw [hh]
      dsimp only
      rw [ite_eq_right (not_le.2 hlk), ENNReal.ofReal_mul (mul_nonneg hC1.le (sq_nonneg _)),
        hNint _ _ hBm hBV, ← mul_assoc, ← ENNReal.ofReal_mul h3l.le, mul_div_cancel₀ _ h3l.ne']
  have hmean : ∀ l : ℤ, (volume V)⁻¹ * ∫⁻ x in V, h l x ≤ ENNReal.ofReal (A * σ ^ 2) * T l := by
    intro l
    have h3l : (0 : ℝ) < ((3 : ℝ) ^ l) ^ d := pow_pos (zpow_pos three_pos _) d
    rcases le_or_gt l k with hlk | hlk
    · have e : ∫⁻ x in V, h l x = ENNReal.ofReal (C2 * σ ^ 2 * (3 : ℝ) ^ (2 * (l - k))) *
          ((∫⁻ x in V, N (l + 1) x) + ∑ t ∈ Finset.Ioc (l + 1) (k + 2),
            ENNReal.ofReal ((3 : ℝ) ^ (t - k)) * ∫⁻ x in V, N t x) := by
        rw [hh]
        dsimp only
        simp only [ite_eq_left hlk]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hNm _),
          lintegral_finsetSum _ fun t _ ↦ (hNm t).const_mul _]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_))
        rw [lintegral_const_mul _ (hNm t)]
      have eT : (volume V)⁻¹ * ∫⁻ x in V, h l x =
          ENNReal.ofReal (C2 * σ ^ 2) * T l := by
        rw [e, hTdef]
        dsimp only
        rw [ite_eq_left hlk, ENNReal.ofReal_mul (mul_nonneg hC2.le (sq_nonneg _)),
          mul_left_comm, mul_assoc, mul_add, Finset.mul_sum, ← hμN]
        refine congrArg _ (congrArg _ (congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_)))
        rw [mul_left_comm, ← hμN]
      rw [eT]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (hA ▸ le_max_right _ _) (sq_nonneg _))) le_rfl
    · have e : ∫⁻ x in V, h l x ≤
          ENNReal.ofReal (C1 * σ ^ 2) * ∫⁻ x in V, N (k + 2) x := by
        rw [hh]
        dsimp only
        simp only [ite_eq_right (not_le.2 hlk)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl
          (chain_lintegral_lintegral_cube_le V l (hNm _))).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hC1.le (sq_nonneg _))
          h3l.le), div_mul_cancel₀ _ h3l.ne']
      have eT : T l = μ (k + 2) := by
        rw [hTdef]
        exact ite_eq_right (not_le.2 hlk)
      refine (mul_le_mul' le_rfl e).trans ?_
      rw [mul_left_comm, ← hμN, eT]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (hA ▸ le_max_left _ _) (sq_nonneg _))) le_rfl
  -- the fractional integral
  obtain ⟨a, b, hVab, hab⟩ := id hV
  have hgag := chain_gagliardo a b i (fun n ↦ (hab n).2) hGm hs.1.le h
    (fun n x hx ↦ by
      rw [← hVab] at hx ⊢
      exact hhyp n x hx)
  rw [← hVab, ← hK0] at hgag
  obtain ⟨I, hI⟩ : ∃ I : ℝ≥0∞, I = ∫⁻ x in V, ∫⁻ y in V, ENNReal.ofReal (vecNormSq (G x - G y)) *
      ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) := ⟨_, rfl⟩
  rw [← hI] at hgag
  have hfs : fracSeminorm s V G = ((volume V)⁻¹ * I) ^ (1 / 2 : ℝ) := by
    rw [hI]
    rfl
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0∞, S = ∑' n : ℕ, ENNReal.ofReal
      ((3 : ℝ) ^ (-(3 / 2) * max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
        μ (k + 2 - n) := ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨e0, he0⟩ : ∃ e0 : ℝ, e0 = min (s * ((i : ℝ) - k)) ((i : ℝ) - k) := ⟨_, rfl⟩
  rw [← he0]
  have hsum := hscales k i μ T
    (fun l hl ↦ by rw [hTdef]; exact ite_eq_left hl)
    (fun l hl ↦ by rw [hTdef]; exact ite_eq_right (not_le.2 hl))
  rw [← he0, ← hS] at hsum
  have hmain : ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) * ((volume V)⁻¹ * I) ≤
      ENNReal.ofReal (K0 * A * σ ^ 2) *
        (ENNReal.ofReal (C3 * (3 : ℝ) ^ (2 * e0)) * S) := by
    have hterm : ∀ n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) * ((volume V)⁻¹ *
          (ENNReal.ofReal (K0 * (3 : ℝ) ^ (-(2 * s) * ((i - n : ℤ) : ℝ))) *
            ∫⁻ x in V, h (i - n) x)) ≤
        ENNReal.ofReal (K0 * A * σ ^ 2) *
          (ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) * T (i - n)) := fun n ↦ by
      have e : ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
            ENNReal.ofReal (K0 * (3 : ℝ) ^ (-(2 * s) * ((i - n : ℤ) : ℝ))) =
          ENNReal.ofReal K0 * ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _), ← ENNReal.ofReal_mul hK00.le,
          mul_left_comm, ← Real.rpow_add three_pos]
        congr 3
        push_cast
        ring
      have e' : ENNReal.ofReal (K0 * A * σ ^ 2) =
          ENNReal.ofReal K0 * ENNReal.ofReal (A * σ ^ 2) := by
        rw [mul_assoc, ENNReal.ofReal_mul hK00.le]
      rw [e', mul_left_comm (volume V)⁻¹, ← mul_assoc, e]
      refine (mul_le_mul' le_rfl (hmean (i - n))).trans_eq ?_
      ring
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hgag)).trans ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hsum
  -- take square roots
  have hroot : ∀ r : ℝ, ENNReal.ofReal ((3 : ℝ) ^ r) =
      ENNReal.ofReal ((3 : ℝ) ^ (2 * r)) ^ (1 / 2 : ℝ) := fun r ↦ by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos three_pos _),
      ← Real.rpow_mul zero_le_three]
    congr 2
    ring
  have hsq : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r = ENNReal.ofReal (r ^ 2) ^ (1 / 2 : ℝ) :=
    fun r hr ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hr]
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hrhs : ENNReal.ofReal (Real.sqrt (K0 * A * C3)) * ENNReal.ofReal σ *
        ENNReal.ofReal ((3 : ℝ) ^ e0) * S ^ (1 / 2 : ℝ) =
      (ENNReal.ofReal (K0 * A * σ ^ 2) *
        (ENNReal.ofReal (C3 * (3 : ℝ) ^ (2 * e0)) * S)) ^ (1 / 2 : ℝ) := by
    have e : ENNReal.ofReal (K0 * A * σ ^ 2) * ENNReal.ofReal (C3 * (3 : ℝ) ^ (2 * e0)) =
        ENNReal.ofReal (K0 * A * C3) * ENNReal.ofReal (σ ^ 2) *
          ENNReal.ofReal ((3 : ℝ) ^ (2 * e0)) := by
      have h1 : 0 ≤ K0 * A * C3 := (mul_pos (mul_pos hK00 hA0) hC3).le
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_pos hK00 hA0).le (sq_nonneg _)),
        ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 (sq_nonneg _))]
      congr 1
      ring
    rw [← mul_assoc (ENNReal.ofReal (K0 * A * σ ^ 2)), e,
      ENNReal.mul_rpow_of_nonneg _ _ h12, ENNReal.mul_rpow_of_nonneg _ _ h12,
      ENNReal.mul_rpow_of_nonneg _ _ h12, ← hsq σ hσ0, ← hroot,
      ENNReal.ofReal_rpow_of_nonneg (mul_pos (mul_pos hK00 hA0) hC3).le h12,
      ← Real.sqrt_eq_rpow]
  rw [hfs, hrhs, hroot (s * i), ← ENNReal.mul_rpow_of_nonneg _ _ h12]
  refine ENNReal.rpow_le_rpow ?_ h12
  rw [← mul_assoc 2 s]
  exact hmain

end AnomalousScaling.TwoLevel
