module

public import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Common.SubGaussian.Lemma
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty

/-!
# Gaussian bounds for the shell sums

AZ `sections/08-weighted.tex:160,171-175`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise Topology

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.SubGaussian

variable {d : ℕ}

private theorem shellWindow_cover (d : ℕ) :
    ∃ n : ℕ, ∀ (w : Window d) (k : ℤ), w.scale ≤ k →
      ∃ z : Fin n → Vec d, w.nbhd (rhoC d + 3) ⊆ ⋃ i, closure (cube (z i) k) := by
  let R := (rhoC d + 4) * Real.sqrt d
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : Vec d) R).totallyBounded (1 / 2) (by norm_num)
  classical
  let : Fintype s := hs.fintype
  let n := Fintype.card s
  let e := (Fintype.equivFin s).symm
  refine ⟨n, fun w k hk ↦ ?_⟩
  let c := matVecMul (w.rot : Mat d) w.centre
  let q : ℝ := (3 : ℝ) ^ k
  have hq : 0 < q := zpow_pos three_pos _
  refine ⟨fun i ↦ c + q • (e i : Vec d), fun x hx ↦ ?_⟩
  have hdist : vecNorm (x - c) ≤ R * (3 : ℝ) ^ w.scale := by
    obtain ⟨y, ⟨u, hu, rfl⟩, hxy⟩ := hx
    have hu' : u - w.centre ∈ openCubeSet (originCube d w.scale) := by
      rwa [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hu
    have hy := Provider.Stream.vecNorm_le_of_mem_openCubeSet_originCube hu'
    have hrot : vecNorm (matVecMul (w.rot : Mat d) u - c) = vecNorm (u - w.centre) := by
      dsimp [c]
      rw [show matVecMul (w.rot : Mat d) u - matVecMul (w.rot : Mat d) w.centre =
        matVecMul (w.rot : Mat d) (u - w.centre) from (Matrix.mulVec_sub _ _ _).symm,
        vecNorm_matVecMul_orthogonal w.rot.2]
    have htri : vecNorm (x - c) ≤ vecNorm (x - matVecMul (w.rot : Mat d) u) +
        vecNorm (matVecMul (w.rot : Mat d) u - c) := by
      unfold vecNorm
      simpa only [WithLp.toLp_sub] using norm_sub_le_norm_sub_add_norm_sub
        (WithLp.toLp 2 x) (WithLp.toLp 2 (matVecMul (w.rot : Mat d) u)) (WithLp.toLp 2 c)
    rw [hrot] at htri
    have hn : 0 ≤ Real.sqrt d * (3 : ℝ) ^ w.scale := by positivity
    dsimp [R]
    linarith only [htri, hxy, hy, hn]
  have hR : 0 ≤ R := by
    dsimp [R]
    unfold rhoC rho2
    positivity
  have hscaled : q⁻¹ • (x - c) ∈ Metric.closedBall (0 : Vec d) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq.le),
      inv_mul_le_iff₀ hq, mul_comm q R]
    refine le_trans ?_ (hdist.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hk) hR))
    apply (pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).2
    exact fun i ↦ PiLp.norm_apply_le (WithLp.toLp 2 (x - c)) i
  obtain ⟨z, hz⟩ := Set.mem_iUnion.1 (hcov hscaled)
  obtain ⟨hzs, hb⟩ := Set.mem_iUnion.1 hz
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hzs⟩
  refine Set.mem_iUnion.2 ⟨i, subset_closure ?_⟩
  rw [mem_cube_iff_norm_sub_lt]
  rw [Metric.mem_ball, dist_eq_norm] at hb
  have he : x - (c + q • (e i : Vec d)) = q • (q⁻¹ • (x - c) - z) := by
    rw [hi, smul_sub, smul_inv_smul₀ hq.ne', sub_add_eq_sub_sub]
  rw [he, norm_smul, Real.norm_of_nonneg hq.le]
  simpa only [q, div_eq_mul_inv, one_div, one_mul] using mul_lt_mul_of_pos_left hb hq

private theorem windowShellSize_ofReal_le (γ : ℝ) (k : ℤ) (w : Window d) (j : ShellField d) :
    ENNReal.ofReal (windowShellSize γ k w j) ≤ 2 * shellSize γ k (w.nbhd (rhoC d + 3)) j := by
  let S := w.nbhd (rhoC d + 3)
  let a := (3 : ℝ) ^ (-(γ * k))
  let p := (3 : ℝ) ^ k
  let q := (3 : ℝ) ^ (2 * k)
  let D := fun x ↦ matrixDerivativeNorm (ShellField.deriv j x)
  let H := fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv j x)
  have hD₀ : 0 ≤ sSup (D '' S) := Real.sSup_nonneg fun _ ⟨x, _, he⟩ ↦
    he ▸ matrixDerivativeNorm_nonneg (ShellField.deriv j x)
  have hH₀ : 0 ≤ sSup (H '' S) := Real.sSup_nonneg fun _ ⟨x, _, he⟩ ↦
    he ▸ matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv j x)
  have hp : 0 ≤ p := zpow_nonneg zero_le_three _
  have hq : 0 ≤ q := zpow_nonneg zero_le_three _
  have ha : 0 ≤ a := Real.rpow_nonneg zero_le_three _
  let Y := sSup (shellWeight k j '' S)
  have hY₀ : 0 ≤ Y := Real.sSup_nonneg fun _ ⟨x, _, he⟩ ↦ he ▸
    add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hp (matrixDerivativeNorm_nonneg _)))
      (mul_nonneg hq (matrixSecondDerivativeNorm_nonneg _))
  have hY (x : Vec d) (hx : x ∈ S) : shellWeight k j x ≤ Y := by
    refine le_csSup (bddAbove_image_nbhd ?_ w _) (Set.mem_image_of_mem _ hx)
    exact (continuous_matrixOperatorNorm.comp j.contDiff_two.continuous).add
      (continuous_const.mul (matrixDerivativeNorm_continuous.comp j.deriv.continuous))
      |>.add (continuous_const.mul (matrixSecondDerivativeNorm_continuous.comp j.secondDeriv.continuous))
  have bound {f : Vec d → ℝ} {b : ℝ} (hb : 0 < b) (h : ∀ x ∈ S, b * f x ≤ Y) :
      b * sSup (f '' S) ≤ Y := by
    rw [mul_comm, ← le_div_iff₀ hb]
    exact Real.sSup_le (fun _ ⟨x, hx, he⟩ ↦ he ▸ (le_div_iff₀ hb).2 (by simpa only [mul_comm] using h x hx))
      (div_nonneg hY₀ hb.le)
  have hD := bound (f := D) (b := p) (zpow_pos three_pos _) fun x hx ↦
    (le_add_of_nonneg_left (show 0 ≤ matrixOperatorNorm (j x) from norm_nonneg _)).trans
      ((le_add_of_nonneg_right (mul_nonneg hq (matrixSecondDerivativeNorm_nonneg _))).trans (hY x hx))
  have hH := bound (f := H) (b := q) (zpow_pos three_pos _) fun x hx ↦
    (le_add_of_nonneg_left (add_nonneg (show 0 ≤ matrixOperatorNorm (j x) from norm_nonneg _)
      (mul_nonneg hp (matrixDerivativeNorm_nonneg _)))).trans (hY x hx)
  have key : ENNReal.ofReal (a * Y) ≤ shellSize γ k S j := by
    rw [ENNReal.ofReal_mul ha, shellSize]
    refine mul_le_mul_right (a := ENNReal.ofReal a) ?_
    apply ENNReal.ofReal_le_of_le_toReal
    by_cases h : (⨆ x ∈ S, ENNReal.ofReal (shellWeight k j x)) = ∞
    · exact False.elim ((not_lt_of_ge (iSup_le fun x ↦ iSup_le fun hx ↦
        ENNReal.ofReal_le_ofReal (hY x hx))) (by rw [h]; exact ENNReal.ofReal_lt_top))
    refine Real.sSup_le (fun _ ⟨x, hx, he⟩ ↦ he ▸ ?_) ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_le_iff_le_toReal h).1 (le_iSup₂ (f := fun x (_ : x ∈ S) ↦
      ENNReal.ofReal (shellWeight k j x)) x hx)
  change ENNReal.ofReal (a * (p * sSup (D '' S) + q * sSup (H '' S))) ≤ _
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add hD hH) ha)).trans ?_
  rw [mul_add, ENNReal.ofReal_add (mul_nonneg ha hY₀) (mul_nonneg ha hY₀), two_mul]
  exact add_le_add key key

private theorem shellWindow_uniform_psi2 (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (M : ABKModel d) (w : Window d) (k : ℤ), w.scale < k →
      psi2Norm (fun ω ↦ windowShellSize M.gamma k w (ω k)) M.P.toMeasure ≤ ENNReal.ofReal B := by
  obtain ⟨n, hn⟩ := shellWindow_cover d
  let L : ℝ := Real.sqrt (1 + Real.log (n + 1))
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hL : 1 ≤ L := Real.one_le_sqrt.2 (by linarith)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hLsq : L ^ 2 = 1 + Real.log ((n : ℝ) + 1) := Real.sq_sqrt (by linarith)
  refine ⟨4 * L, by linarith, fun M w k hk ↦ ?_⟩
  let X : (ℤ → ShellField d) → ℝ := fun ω ↦ windowShellSize M.gamma k w (ω k)
  have hX : Measurable X := (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
  have hX₀ (ω) : 0 ≤ X ω := windowShellSize_nonneg _ _ _ _
  obtain ⟨z, hz⟩ := hn w k hk.le
  let Y : (ℤ → ShellField d) → ℝ := fun ω ↦ (2 * L)⁻¹ * X ω
  have hY₀ (ω) : 0 ≤ Y ω := mul_nonneg (by positivity) (hX₀ ω)
  have hY : psi2Norm Y M.P.toMeasure ≤ 2 := by
    refine psi2Norm_le_two_of_gaussian_tail (hX.const_mul _).aestronglyMeasurable fun t ht ↦ ?_
    have htL : 1 ≤ L * t := by nlinarith only [mul_nonneg (sub_nonneg.2 hL) (sub_nonneg.2 ht), hL, ht]
    have hsub : {ω | t < ‖Y ω‖} ⊆ {ω | ENNReal.ofReal (L * t) <
        shellSize M.gamma k (w.nbhd (rhoC d + 3)) (ω k)} := by
      intro ω hω
      have hy : t < Y ω := by simpa only [Set.mem_ofPred_eq, Real.norm_of_nonneg (hY₀ ω)] using hω
      have hx : 2 * (L * t) < X ω := by
        have := (lt_inv_mul_iff₀ (show 0 < 2 * L by positivity)).1 hy
        linarith only [this, show (2 * L) * t = 2 * (L * t) by ring]
      have h := ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by positivity) hx.le) |>.2 hx
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
      exact lt_of_not_ge fun hc ↦ h.not_ge ((windowShellSize_ofReal_le _ _ _ _).trans
        (mul_le_mul_right (a := 2) hc))
    refine (measure_mono hsub).trans ((measure_lt_shellSize_le M k z hz htL).trans ?_)
    have hsq : 1 ≤ t ^ 2 := by nlinarith only [sq_nonneg (t - 1), ht]
    have hle : Real.log ((n : ℝ) + 1) + -(L * t) ^ 2 ≤ -t ^ 2 := by
      rw [mul_pow, hLsq]
      nlinarith only [mul_nonneg hlog (sub_nonneg.2 hsq)]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (Real.log ((n : ℝ) + 1))) *
          ENNReal.ofReal (Real.exp (-(L * t) ^ 2)) := by
        rw [Real.exp_log (by positivity)]
        gcongr
        rw [← ENNReal.ofReal_natCast n]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hle)
  have eqX : X = fun ω ↦ (2 * L) • Y ω := by
    ext ω
    rw [smul_eq_mul, show Y ω = (2 * L)⁻¹ * X ω from rfl, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  change psi2Norm X M.P.toMeasure ≤ _
  rw [eqX, psi2Norm_const_smul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_right (a := ENNReal.ofReal (2 * L)) hY).trans_eq (by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring)

private theorem shellSeries_exp {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ} (hB : 0 < B) {X : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hx : ∀ i ω, 0 ≤ X i ω)
    (hX : ∀ i, psi2Norm (X i) μ ≤ ENNReal.ofReal B) {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hAs : Summable α) (hA : ∑' i, α i ≤ 1) :
    (∀ᵐ ω ∂μ, Summable fun i ↦ α i * X i ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑' i, α i * X i ω) ^ 2 / B ^ 2)) ∂μ) ≤ 2 := by
  let Y (i : ι) (ω : Ω) := α i * X i ω
  have hY₀ i ω : 0 ≤ Y i ω := mul_nonneg (hα i) (hx i ω)
  have hYm (i) : Measurable (Y i) := (hm i).const_mul _
  have hsum (s : Finset ι) : ∑ i ∈ s, α i ≤ 1 :=
    (hAs.sum_le_tsum s (fun i _ ↦ hα i)).trans hA
  have hfinite (s : Finset ι) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i ∈ s, Y i ω) ^ 2 / B ^ 2)) ∂μ ≤ 2 := by
    have H := psi2Norm_sum_le (μ := μ) s fun i _ ↦ (hYm i).aestronglyMeasurable
    have hterm (i : ι) : psi2Norm (Y i) μ ≤ ENNReal.ofReal (α i) * ENNReal.ofReal B := by
      change psi2Norm (fun ω ↦ α i • X i ω) μ ≤ _
      rw [psi2Norm_const_smul, abs_of_nonneg (hα i)]
      exact mul_le_mul_right (hX i) (ENNReal.ofReal (α i))
    have hsumψ : psi2Norm (fun ω ↦ ∑ i ∈ s, Y i ω) μ ≤ ENNReal.ofReal B := by
      refine H.trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hα i)]
      simpa only [ENNReal.ofReal_one, one_mul] using
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hsum s)) (ENNReal.ofReal B))
    simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ hY₀ i _)] using
      lintegral_exp_sq_le_two_of_le (Finset.measurable_fun_sum s
        (fun i _ ↦ hYm i)).aestronglyMeasurable hB hsumψ
  have hfirst (i : ι) : (∫⁻ ω, ENNReal.ofReal (X i ω) ∂μ) ≤ ENNReal.ofReal B * 2 := by
    have h := lintegral_exp_sq_le_two_of_le (hm i).aestronglyMeasurable hB (hX i)
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal B * ENNReal.ofReal (Real.exp (‖X i ω‖ ^ 2 / B ^ 2)) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul hB.le]
        apply ENNReal.ofReal_le_ofReal
        have he : X i ω / B ≤ Real.exp ((X i ω / B) ^ 2) :=
          (show X i ω / B ≤ (X i ω / B) ^ 2 + 1 by nlinarith [sq_nonneg (X i ω / B - 1)])
            |>.trans (Real.add_one_le_exp _)
        rw [Real.norm_of_nonneg (hx i ω)]
        rw [div_pow] at he
        exact (div_le_iff₀ hB).1 he |>.trans_eq (mul_comm _ _)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right h (ENNReal.ofReal B)
  have hSm : Measurable fun ω ↦ ∑' i, ENNReal.ofReal (Y i ω) :=
    Measurable.tsum fun i ↦ (hYm i).ennreal_ofReal
  have hS : (∫⁻ ω, ∑' i, ENNReal.ofReal (Y i ω) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum fun i ↦ (hYm i).ennreal_ofReal.aemeasurable]
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num) :
      ENNReal.ofReal B * 2 ≠ ∞)
    calc
      _ ≤ ∑' i, ENNReal.ofReal (α i) * (ENNReal.ofReal B * 2) := by
        apply ENNReal.tsum_le_tsum
        intro i
        simp_rw [Y, ENNReal.ofReal_mul (hα i)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (hfirst i) (ENNReal.ofReal (α i))
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hα hAs]
        exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hA) _).trans_eq (by simp)
  have hsae : ∀ᵐ ω ∂μ, Summable (Y · ω) := by
    filter_upwards [ae_lt_top hSm hS] with ω hω
    have h := ENNReal.summable_toNNReal_of_tsum_ne_top hω.ne
    convert NNReal.summable_coe.2 h using 1
    funext i
    exact (ENNReal.toReal_ofReal (hY₀ i ω)).symm
  refine ⟨hsae, ?_⟩
  let g (s : Finset ι) (ω : Ω) :=
    ENNReal.ofReal (Real.exp ((∑ i ∈ s, Y i ω) ^ 2 / B ^ 2))
  calc
    _ = ∫⁻ ω, liminf (g · ω) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hsae] with ω hω
      exact (ENNReal.tendsto_ofReal ((hω.hasSum.pow 2).div_const (B ^ 2)).rexp).liminf_eq.symm
    _ ≤ _ :=
      (lintegral_liminf_le (fun s ↦ ((Finset.measurable_fun_sum s
        (fun i _ ↦ hYm i)).pow_const 2 |>.div_const _).exp.ennreal_ofReal)).trans
        (liminf_le_of_frequently_le' (.of_forall hfinite))

/-- Weight-sum bound for the rescaled upper band (AZ §8, `sections/08-weighted.tex:160,171-175`).
For `γ ≤ 1/4` and integers `l`, `top`, the shell weights `3^{-(1-γ)(k-l)}` summed over the band
`l < k ≤ top` have total at most `1`, uniformly in `l` and `top`. -/
theorem shellWeights_sum_le_one {γ : ℝ} (hγ : γ ≤ 1 / 4) (l top : ℤ) :
    ∑ k ∈ Finset.Ioc l top, (3 : ℝ) ^ (-((1 - γ) * (k - (l : ℝ)))) ≤ 1 := by
  let e (k : Finset.Ioc l top) : ℕ := (k.1 - l - 1).toNat
  have he (k : Finset.Ioc l top) : (e k : ℤ) = k.1 - l - 1 := by
    exact Int.toNat_of_nonneg (by have := (Finset.mem_Ioc.1 k.2).1; omega)
  have heinj : Function.Injective e := by
    intro k j h
    apply Subtype.ext
    have := congrArg (fun m : ℕ ↦ (m : ℤ)) h
    rw [he, he] at this
    lia
  let g (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hg : Summable g := summable_geometric_two
  have hg₀ (n : ℕ) : 0 ≤ g n := by positivity
  have hthree : (2 : ℝ) ≤ (3 : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num), Nat.cast_ofNat]
        norm_num
      _ ≤ ((3 : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by norm_num), Nat.cast_ofNat]
        congr 1
        ring
  have hw (k : Finset.Ioc l top) :
      (3 : ℝ) ^ (-((1 - γ) * (k.1 - (l : ℝ)))) ≤ g (e k + 1) := by
    have hkl : 0 ≤ (k.1 : ℝ) - l := sub_nonneg.2 (by exact_mod_cast (Finset.mem_Ioc.1 k.2).1.le)
    have hpow : (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg zero_le_three, one_div]
      exact inv_anti₀ (by norm_num) hthree
    have hcast : ((e k + 1 : ℕ) : ℝ) = (k.1 : ℝ) - l := by
      have hh := congrArg (fun z : ℤ ↦ (z : ℝ)) (he k)
      push_cast at hh ⊢
      linarith only [hh]
    calc
      _ ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ) * (k.1 - (l : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [mul_nonneg hkl (show 0 ≤ 1 / 4 - γ by linarith)]
      _ = ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (e k + 1) := by
        rw [← Real.rpow_mul_natCast zero_le_three, hcast]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) hpow _
  calc
    _ = ∑ k : Finset.Ioc l top, (3 : ℝ) ^ (-((1 - γ) * (k.1 - (l : ℝ)))) :=
      (Finset.sum_attach (Finset.Ioc l top) _).symm
    _ ≤ ∑ k : Finset.Ioc l top, g (e k + 1) := Finset.sum_le_sum fun k _ ↦ hw k
    _ ≤ ∑' n : ℕ, g (n + 1) := by
      rw [← tsum_fintype (L := .unconditional _) (f := fun k : Finset.Ioc l top ↦ g (e k + 1))]
      have hi : Function.Injective (fun n : ℕ ↦ n + 1) := fun _ _ h ↦ Nat.add_right_cancel h
      exact tsum_comp_le_tsum_of_inj (hg.comp_injective hi) (fun n ↦ hg₀ (n + 1)) heinj
    _ = 1 := by
      simp only [g, pow_succ, tsum_mul_right, tsum_geometric_two]
      norm_num

theorem measure_lt_of_lintegral_shell_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : ℝ} (hc : 0 ≤ c) {X : Ω → ℝ} (hm : Measurable X)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω ^ 2)) ∂μ ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < X ω} ≤ ENNReal.ofReal (2 * Real.exp (-(c * t ^ 2))) := by
  let f (ω : Ω) := ENNReal.ofReal (Real.exp (c * X ω ^ 2))
  let a := ENNReal.ofReal (Real.exp (c * t ^ 2))
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hf : Measurable f := ((hm.pow_const 2).const_mul c).exp.ennreal_ofReal
  have hsub : {ω | t < X ω} ⊆ {ω | a ≤ f ω} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hω.le 2) hc))
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hf.aemeasurable ha hat).trans ?_)
  refine (ENNReal.div_le_div_right h _).trans_eq ?_
  rw [div_eq_mul_inv, show a⁻¹ = ENNReal.ofReal (Real.exp (-(c * t ^ 2))) by
    change (ENNReal.ofReal (Real.exp (c * t ^ 2)))⁻¹ = _
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Lemma `l.wt.shells`(c)**: a dimension-only Gaussian moment for weighted sums of upper
shell sizes. The last two clauses apply to every finite cutoff, including `x_w` and `Z^b_w`. -/
theorem windowShellSum_gaussian (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (M : ABKModel d) (w : Window d),
      (∀ α : {k : ℤ // w.scale < k} → ℝ, (∀ k, 0 ≤ α k) → Summable α →
        (∑' k, α k) ≤ 1 →
        (∀ᵐ ω ∂M.P.toMeasure, Summable fun k ↦ α k * windowShellSize M.gamma k w (ω k)) ∧
        (∫⁻ ω, ENNReal.ofReal (Real.exp (c *
          (∑' k, α k * windowShellSize M.gamma k w (ω k)) ^ 2)) ∂M.P.toMeasure) ≤ 2) ∧
      ∀ top : ℤ,
        (∫⁻ ω, ENNReal.ofReal (Real.exp (c * windowShellSum M.gamma top w ω ^ 2))
          ∂M.P.toMeasure) ≤ 2 ∧
        ∀ t : ℝ, 0 ≤ t →
          M.P.toMeasure {ω | t < windowShellSum M.gamma top w ω} ≤
            ENNReal.ofReal (2 * Real.exp (-(c * t ^ 2))) := by
  obtain ⟨B, hB, hψ⟩ := shellWindow_uniform_psi2 d
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  refine ⟨(B ^ 2)⁻¹, by positivity, (inv_le_one₀ (by positivity)).2
    (by nlinarith only [hB, sq_nonneg (B - 1)]), fun M w ↦ ⟨?_, ?_⟩⟩
  · intro α hα hAs hA
    have h := shellSeries_exp (μ := M.P.toMeasure) hB₀
      (X := fun (k : {k : ℤ // w.scale < k}) (ω : ℤ → ShellField d) ↦
        windowShellSize M.gamma k w (ω k))
      (fun k ↦ (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k.1))
      (fun _ _ ↦ windowShellSize_nonneg _ _ _ _) (fun k ↦ hψ M w k k.2) hα hAs hA
    simpa only [div_eq_mul_inv, mul_comm ((B ^ 2)⁻¹)] using h
  · intro top
    let F := Finset.Ioc w.scale top
    let α (k : F) := (3 : ℝ) ^ (-((1 - M.gamma) * (k.1 - (w.scale : ℝ))))
    have hA : ∑' k, α k ≤ 1 := by
      rw [tsum_fintype]
      change (∑ k : F, (3 : ℝ) ^ (-((1 - M.gamma) * ((k.1 : ℝ) - w.scale)))) ≤ 1
      exact (Finset.sum_finset_coe
        (fun k : ℤ ↦ (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - w.scale)))) F).le.trans
        (shellWeights_sum_le_one M.shellPrefix.gamma_le_quarter w.scale top)
    have h := (shellSeries_exp (μ := M.P.toMeasure) hB₀
      (X := fun (k : F) (ω : ℤ → ShellField d) ↦ windowShellSize M.gamma k w (ω k))
      (fun k ↦ (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k.1))
      (fun _ _ ↦ windowShellSize_nonneg _ _ _ _) (fun k ↦ hψ M w k (Finset.mem_Ioc.1 k.2).1)
      (fun _ ↦ Real.rpow_nonneg zero_le_three _) (hasSum_fintype _).summable hA).2
    have he (ω : ℤ → ShellField d) :
        (∑' k : F, α k * windowShellSize M.gamma k w (ω k)) = windowShellSum M.gamma top w ω := by
      rw [tsum_fintype]
      exact Finset.sum_finset_coe (fun k : ℤ ↦
        (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - w.scale))) * windowShellSize M.gamma k w (ω k)) F
    change (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑' k : F, α k *
      windowShellSize M.gamma k w (ω k)) ^ 2 / B ^ 2)) ∂M.P.toMeasure) ≤ 2 at h
    simp_rw [he, div_eq_mul_inv, mul_comm _ ((B ^ 2)⁻¹)] at h
    refine ⟨h, fun t ht ↦ measure_lt_of_lintegral_shell_exp (by positivity) ?_ h ht⟩
    exact measurable_windowShellSum M.gamma fun k _ ↦
      (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)

end AnomalousScaling.Weighted
