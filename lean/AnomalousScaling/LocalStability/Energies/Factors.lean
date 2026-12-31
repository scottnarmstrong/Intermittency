module

public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.LocalStability.Est.Moments
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Root.Moments.Centre
import AnomalousScaling.Root.Moments.Weights
import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.Weighted.Defs.Bad
import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Weighted.TransferB.Shells
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The factors `p_Q` and `e_Q` on every Whitney cube

AZ `sections/12-local-stability.tex:415`: for every `Q ∈ 𝒲`, `(e.loc.moments)`, `(e.root.shell)`
and Hölder's inequality give `E p_Q⁴ ≤ C` and `E e_Q⁴ ≤ C γ²`; and `p_Q`, `e_Q` are measurable
for every `σ`-algebra which makes the shells at the points of `closure (81 Q)` measurable (for a
far cube, `𝓕_{≤L'}(81 Q) ∨ 𝓕_{>L'}`). Both hold for every cube `Q` with `l_Q + 4 ≤ L`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `ℰ_s(x + □_i; L)` is measurable for every `σ`-algebra which makes the cutoff fields on the
closed cube measurable. -/
private theorem energies_measurable_cubeError [NeZero d] (M : ABKModel d)
    {mΩ : MeasurableSpace (ℤ → ShellField d)} {s : ℝ} (hs : 0 < s) (x : Vec d) {i L : ℤ}
    (hiL : i ≤ L) (hm : ∀ (n : ℤ), ∀ y ∈ closure (cube x i), ∀ a b,
      Measurable fun ω ↦ coeffField M.nu n ω y a b) :
    Measurable (TwoLevel.cubeError M s x i L) := by
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  set H : (ℤ → ShellField d) → Mat d := fun ω ↦ rootCutoffShift M.nu 1 x i L ω with hH
  have hHdef : ∀ ω, H ω = volumeAverageMat (cube x i)
      (fun z ↦ coeffField M.nu L ω z - coeffField M.nu i ω z) := fun ω ↦ by
    simp only [hH, rootCutoffShift, ite_eq_left hiL, compare_rotCube_one]
  have hQ := rotCube_isDomain hR x i
  rw [compare_rotCube_one] at hQ
  have hHm : ∀ a b, Measurable fun ω ↦ H ω a b := fun a b ↦ by
    simp only [hHdef]
    exact Weighted.measurable_volumeAverage_of_continuous hQ.1.measurableSet
      hQ.2.1.measure_lt_top.ne
      (fun ω z ↦ (coeffField M.nu L ω z - coeffField M.nu i ω z) a b)
      (fun ω ↦ ((continuous_coeffField M.nu L ω).sub
        (continuous_coeffField M.nu i ω)).matrix_elem a b)
      fun z hz ↦ (hm L z (subset_closure hz) a b).sub (hm i z (subset_closure hz) a b)
  have hHs : ∀ ω a b, H ω a b + H ω b a = 0 := fun ω a b ↦ by
    have e : (fun z ↦ (coeffField M.nu L ω z - coeffField M.nu i ω z) b a) =
        fun z ↦ -(coeffField M.nu L ω z - coeffField M.nu i ω z) a b := funext fun z ↦ by
      simp only [Matrix.sub_apply]
      linarith only [coeffField_add_swap M.nu L ω z a b, coeffField_add_swap M.nu i ω z a b]
    simp only [hHdef, volumeAverageMat, volumeAverage]
    rw [e, integral_neg, mul_neg, add_neg_cancel]
  have heq : TwoLevel.cubeError M s x i L = fun ω ↦
      homogErrorS s 1 x i (fun y ↦ coeffField M.nu L ω y - H ω) (sigmaBar M i) := by
    funext ω
    have hband : TwoLevel.shellBand ω i L =
        fun z ↦ coeffField M.nu L ω z - coeffField M.nu i ω z := funext fun z ↦ by
      rw [TwoLevel.coeffField_eq_add_shellBand M.nu ω i L z, add_sub_cancel_left]
    simp only [TwoLevel.cubeError, ite_eq_left hiL, min_eq_left hiL, hHdef, hband]
  rw [heq]
  refine measurable_homogErrorS_of M.nu_pos hR x i
    (fun ω a b ↦ ((continuous_coeffField M.nu L ω).sub continuous_const).matrix_elem a b)
    (fun ω y a b ↦ ?_) (fun _ U hU y hy a b ↦ ?_)
    (fun ω ↦ rootAdjusted_elliptic M.nu_pos hR x i L ω) hs (Annealed.sigmaBar M i).2
  · change (coeffField M.nu L ω y a b - H ω a b) + (coeffField M.nu L ω y b a - H ω b a) = _
    linarith only [coeffField_add_swap M.nu L ω y a b, hHs ω a b]
  · have hsub := closure_mono (Weighted.subset_of_mem_triadicSubcubes (by omega) hU) hy
    rw [compare_rotCube_one] at hsub
    exact (hm L y hsub a b).sub (hHm a b)

/-- `ē_Q` and `E_Q` are measurable for every `σ`-algebra which makes the shells at the points of
`closure (81 Q)` measurable. -/
theorem measurable_locEnergies_factors [NeZero d] (M : ABKModel d)
    {mΩ : MeasurableSpace (ℤ → ShellField d)} (Q : TriadicCube d) {L : ℤ}
    (hQ : Q.scale + 4 ≤ L) (m : ℤ)
    (hgood : MeasurableSet {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω})
    (hshell : ∀ k : ℤ, ∀ y ∈ closure (cube (cubeCenter Q) (Q.scale + 4)), ∀ a b,
      Measurable fun ω : ℤ → ShellField d ↦ ω k y a b) :
    Measurable (fun ω ↦ patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q) ∧
      Measurable fun ω : ℤ → ShellField d ↦ patchSmoothSize M.gamma (fun k ↦
        (shellSize M.gamma k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m := by
  have hcube : ∀ k : ℤ, k ≤ 4 →
      cube (cubeCenter Q) (Q.scale + k) ⊆ cube (cubeCenter Q) (Q.scale + 4) := fun k hk ↦ by
    rw [← dilatedCube_zpow_eq_cube, ← dilatedCube_zpow_eq_cube]
    exact Whitney.dilatedCube_mono Q (zpow_le_zpow_right₀ (by norm_num) hk)
  have herr : ∀ k : ℤ, k ≤ 4 →
      Measurable (TwoLevel.cubeError M (1 / 16) (cubeCenter Q) (Q.scale + k) L) := fun k hk ↦
    energies_measurable_cubeError M (by norm_num) _ (by omega) fun n y hy a b ↦
      measurable_coeffField_entry_of M.nu n y hgood
        (fun j _ a b ↦ hshell j y (closure_mono (hcube k hk) hy) a b) a b
  refine ⟨(herr 2 (by norm_num)).add (herr 4 le_rfl), ?_⟩
  unfold patchSmoothSize shellSum
  refine measurable_const.add ((Finset.measurable_sum _ fun k _ ↦ ?_).const_mul _)
  refine (Measurable.ennreal_toReal ?_).const_mul _
  refine Weighted.measurable_shellSize_of_eval M.gamma k
    (U := cube (cubeCenter Q) (Q.scale + 4)) ?_ (hcube 3 (by norm_num))
    fun y hy a b ↦ hshell k y (subset_closure hy) a b
  rw [← dilatedCube_zpow_eq_cube]
  exact Metric.isOpen_ball

/-- The logarithmic term in the smooth shell size is bounded by a multiple of `√γ`. -/
theorem gamma_mul_sq_abs_log_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ * |Real.log γ| ^ 2 ≤ 16 * √γ := by
  have h := Real.abs_log_mul_self_rpow_lt γ (1 / 4) hγ hγ1 (by norm_num)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ.le _)] at h
  have h2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hγ.le _)) h.le 2
  rw [mul_pow, ← Real.rpow_mul_natCast hγ.le,
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg γ)
  rw [mul_assoc, Real.mul_self_sqrt hγ.le, mul_comm] at h3
  exact h3.trans_eq (by norm_num)

private theorem energies_sum_weights {γ : ℝ} (hγ : γ ≤ 1 / 4) {l m : ℤ} :
    ∑ k ∈ Finset.Ioc l m, (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l)) ≤ 1 := by
  have hhalf : (3 : ℝ) ^ (-(1 - γ)) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ 3 ^ (2 / 3 : ℝ) := by
      refine le_of_pow_le_pow_left₀ three_ne_zero (Real.rpow_nonneg zero_le_three _) ?_
      rw [← Real.rpow_mul_natCast zero_le_three]
      norm_num
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show -(1 - γ) ≤ -(2 / 3) by linarith only [hγ])).trans ?_
    rw [Real.rpow_neg zero_le_three, one_div]
    exact inv_anti₀ two_pos h2
  have key : ∀ n : ℕ, ∑ k ∈ Finset.Ioc l (l + n),
      (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l)) ≤ 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hins : Finset.Ioc l (l + (n + 1 : ℕ)) =
          insert (l + (n + 1 : ℕ)) (Finset.Ioc l (l + n)) := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_Ioc]
        omega
      rw [hins, Finset.sum_insert (by simp)]
      have he : ((l + (n + 1 : ℕ) : ℤ) : ℝ) - l = ((n + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [he, Real.rpow_mul_natCast zero_le_three]
      refine (add_le_add (pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) hhalf _)
        ih).trans_eq ?_
      ring
  rcases le_or_gt l m with hlm | hlm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = l + n := ⟨(m - l).toNat, by omega⟩
    exact (key n).trans (sub_le_self _ (by positivity))
  · rw [Finset.Ioc_eq_empty (not_lt.2 hlm.le), Finset.sum_empty]
    exact zero_le_one

/-- `‖E_Q‖_q ≤ B √(qγ)` uniformly in the order `q`, from `(e.root.shell)`. -/
theorem eLpNorm_patchSmoothSize_le (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (M : ABKModel d) (x : Vec d) (l m : ℤ) (q : ℝ), 1 ≤ q →
      eLpNorm (fun ω : ℤ → ShellField d ↦ ENNReal.ofReal (patchSmoothSize M.gamma
          (fun k ↦ (shellSize M.gamma k (cube x (l + 3)) (ω k)).toReal) l m))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (B * √(q * M.gamma)) := by
  obtain ⟨C₁, hC₁, H⟩ := eLpNorm_shellSize_le
  set A : ℝ := C₁ * (1 + √(Real.log (1 + (3 ^ (d * 2) : ℕ)))) with hA
  have hA0 : 0 ≤ A := mul_nonneg (zero_le_one.trans hC₁) (by positivity)
  refine ⟨16 + A, by linarith only [hA0], fun M x l m q hq ↦ ?_⟩
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ4 : M.gamma ≤ 1 / 4 := M.shellPrefix.gamma_le_quarter
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  set S := cube x (l + 3) with hS
  have hm : ∀ k, Measurable fun ω : ℤ → ShellField d ↦ shellSize M.gamma k S (ω k) := fun k ↦
    (measurable_shellSize _ _ _).comp (measurable_pi_apply k)
  have hshell : ∀ k ∈ Finset.Ioc l m,
      eLpNorm (fun ω : ℤ → ShellField d ↦ shellSize M.gamma k S (ω k)) (ENNReal.ofReal q)
        M.P.toMeasure ≤ ENNReal.ofReal (A * √q) := fun k hk ↦ by
    obtain ⟨z, hz⟩ := exists_countA_cube_cover x (l + 3) k
    refine (H d M k S _ z hz q hq).trans (ENNReal.ofReal_le_ofReal ?_)
    have hk' := (Finset.mem_Ioc.1 hk).1
    have hn : 3 ^ (d * (l + 3 - k).toNat) ≤ 3 ^ (d * 2) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    have hlog : √(Real.log (1 + (3 ^ (d * (l + 3 - k).toNat) : ℕ))) ≤
        √(Real.log (1 + (3 ^ (d * 2) : ℕ))) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.add_le_add_left hn 1))
    rw [hA, mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hlog.trans
        (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 hq))))
      (zero_le_one.trans hC₁)
  set w : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (-(1 - M.gamma) * ((k : ℝ) - l)) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ Real.rpow_nonneg zero_le_three _
  set Z : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ∑ k ∈ Finset.Ioc l m, ENNReal.ofReal (w k) * shellSize M.gamma k S (ω k) with hZ
  have hZm : Measurable Z := Finset.measurable_sum _ fun k _ ↦ (hm k).const_mul _
  have hZq : eLpNorm Z (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (A * √q) := by
    have he : Z = ∑ k ∈ Finset.Ioc l m,
        fun ω ↦ ENNReal.ofReal (w k) * shellSize M.gamma k S (ω k) := by
      funext ω
      rw [Finset.sum_apply]
    rw [he]
    refine (eLpNorm_sum_le hq1).trans ((Finset.sum_le_sum fun k hk ↦
      (rootMoment_const_mul (hm k) hq0 _).trans_le (mul_le_mul' le_rfl (hshell k hk))).trans ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw0 k]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (energies_sum_weights hγ4))
  have hpt : ∀ ω : ℤ → ShellField d, ENNReal.ofReal (patchSmoothSize M.gamma
      (fun k ↦ (shellSize M.gamma k S (ω k)).toReal) l m) ≤
      ENNReal.ofReal (M.gamma * |Real.log M.gamma| ^ 2) +
        ENNReal.ofReal (√M.gamma) * Z ω := fun ω ↦ by
    unfold patchSmoothSize shellSum
    refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_sum_of_nonneg
      fun k _ ↦ mul_nonneg (hw0 k) ENNReal.toReal_nonneg]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
    exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
  have hmE : Measurable fun ω : ℤ → ShellField d ↦ ENNReal.ofReal (patchSmoothSize M.gamma
      (fun k ↦ (shellSize M.gamma k S (ω k)).toReal) l m) := by
    unfold patchSmoothSize shellSum
    exact ENNReal.measurable_ofReal.comp (measurable_const.add
      ((Finset.measurable_sum _ fun k _ ↦ (hm k).ennreal_toReal.const_mul _).const_mul _))
  refine (eLpNorm_mono_enorm (g := fun ω ↦ ENNReal.ofReal (M.gamma * |Real.log M.gamma| ^ 2) +
    ENNReal.ofReal (√M.gamma) * Z ω) hmE.aestronglyMeasurable
    fun ω ↦ by simpa only [enorm_eq_self] using hpt ω).trans ?_
  refine le_trans (eLpNorm_add_le
    (f := fun _ : ℤ → ShellField d ↦ ENNReal.ofReal (M.gamma * |Real.log M.gamma| ^ 2))
    (g := fun ω ↦ ENNReal.ofReal (√M.gamma) * Z ω) hq1) ?_
  rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 hq0).ne' (IsProbabilityMeasure.ne_zero _),
    measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_self, rootMoment_const_mul hZm hq0]
  refine (add_le_add (ENNReal.ofReal_le_ofReal (gamma_mul_sq_abs_log_le hγ0
    (hγ4.trans (by norm_num)))) (mul_le_mul' le_rfl hZq)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsqrt : √M.gamma ≤ √(q * M.gamma) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ0.le hq)
  calc
    16 * √M.gamma + √M.gamma * (A * √q)
        ≤ 16 * √(q * M.gamma) + √M.gamma * (A * √q) :=
      add_le_add (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) le_rfl
    _ = (16 + A) * √(q * M.gamma) := by
      rw [Real.sqrt_mul hq0.le]
      ring

/-- **`12:415`**, the moments: `E p_Q⁴ ≤ C` and `E e_Q⁴ ≤ C γ²` on every cube with
`l_Q + 4 ≤ L`. -/
theorem exists_locEnergies_factor_moments (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar)
    (M₀ : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (Q : TriadicCube d) (L m : ℤ), Q.scale + 4 ≤ L →
      let ebar := fun ω ↦ patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q
      let E := fun ω : ℤ → ShellField d ↦ patchSmoothSize γ (fun k ↦
        (shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
      (∫⁻ ω, ENNReal.ofReal (patchFactor M₀ (ebar ω) (E ω)) ^ 4 ∂M.P.toMeasure) ≤
          ENNReal.ofReal C ∧
        (∫⁻ ω, ENNReal.ofReal (patchError M₀ (ebar ω) (E ω)) ^ 4 ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C * γ ^ 2) := by
  set q : ℕ := 4 * (M₀ + 1) with hq
  have hq4 : 4 ≤ q := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqE : ENNReal.ofReal (q : ℝ) = (q : ℝ≥0∞) := ENNReal.ofReal_natCast q
  obtain ⟨Ce, γe, hCe, hγe, He⟩ := exists_eLpNorm_cubeError_le d hc
  obtain ⟨Bs, hBs, Hs⟩ := eLpNorm_patchSmoothSize_le d
  have hCeq : 0 < Ce * q := mul_pos (zero_lt_one.trans_le hCe) (zero_lt_one.trans_le hq1)
  set B : ℝ := 2 * (Ce * √q) + Bs * √q with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Ce := zero_le_one.trans hCe
    have : 0 ≤ Bs := zero_le_one.trans hBs
    positivity
  set C : ℝ := 2 ^ q * (2 + B ^ 4 + B ^ q) with hC
  refine ⟨C, min γe (min (Ce * q)⁻¹ 1), ?_, lt_min hγe (lt_min (inv_pos.2 hCeq) one_pos), ?_⟩
  · refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) ?_
    have h1 := pow_nonneg hB0 4
    have h2 := pow_nonneg hB0 q
    linarith only [h1, h2]
  intro γ M hM hR hγ Q L m hQL ebar E
  have hγM : M.gamma = γ := hM.1
  have hγ0 : 0 < γ := hγM ▸ M.shellPrefix.gamma_pos
  have hγ1 : γ ≤ 1 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqγ : (q : ℝ) ≤ (Ce * γ)⁻¹ := by
    have h1 : γ ≤ (Ce * q)⁻¹ := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_inv_comm₀ (zero_lt_one.trans_le hq1) (mul_pos (zero_lt_one.trans_le hCe) hγ0)]
    have h2 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hCe)
    rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans_le hCe).ne', one_mul] at h2
  -- measurability
  have hmeas := measurable_locEnergies_factors M Q hQL m (Cutoff.measurableSet_lowerTailGoodSet d)
    fun k y _ a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      ((ShellField.measurable_eval y).comp (measurable_pi_apply k)))
  rw [hγM] at hmeas
  have hebarm : Measurable ebar := hmeas.1
  have hEm : Measurable E := hmeas.2
  have hebar : ∀ ω, 0 ≤ ebar ω := fun ω ↦
    add_nonneg (homogErrorS_nonneg (by norm_num) _ _ _ _ _)
      (homogErrorS_nonneg (by norm_num) _ _ _ _ _)
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω ↦
    add_nonneg (mul_nonneg hγ0.le (sq_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _)
        ENNReal.toReal_nonneg))
  set Y : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (ebar ω) + ENNReal.ofReal (E ω) with hY
  have hYm : Measurable Y := hebarm.ennreal_ofReal.add hEm.ennreal_ofReal
  -- the norm of `ē_Q + E_Q` at the order `q`
  have herr : ∀ i : ℤ, i ≤ Q.scale + 4 →
      eLpNorm (fun ω ↦ ENNReal.ofReal (TwoLevel.cubeError M (1 / 16) (cubeCenter Q) i L ω))
        (q : ℝ≥0∞) M.P.toMeasure ≤ ENNReal.ofReal (Ce * √q * √γ) := fun i hi ↦ by
    have h := He γ M hM hR (hγ.trans (min_le_left _ _)) (cubeCenter Q) i L (hi.trans hQL) q hq1 hqγ
    rw [hqE, Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc] at h
    have hm : Measurable fun ω ↦
        ENNReal.ofReal (TwoLevel.cubeError M (1 / 16) (cubeCenter Q) i L ω) := by
      exact (TwoLevel.two_window_cubeError_measurable M (by norm_num) (cubeCenter Q) i L
        (hi.trans hQL)).ennreal_ofReal
    refine (eLpNorm_mono_enorm hm.aestronglyMeasurable fun ω ↦ ?_).trans h
    rw [enorm_eq_self, Real.enorm_eq_ofReal (show 0 ≤ TwoLevel.cubeError M (1 / 64)
      (cubeCenter Q) i L ω from homogErrorS_nonneg (by norm_num) _ _ _ _ _)]
    exact ENNReal.ofReal_le_ofReal (homogErrorS_antitone (by norm_num) (by norm_num) ..)
  have hYq : eLpNorm Y (q : ℝ≥0∞) M.P.toMeasure ≤ ENNReal.ofReal (B * √γ) := by
    have hq1' : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hsm := Hs M (cubeCenter Q) Q.scale m q hq1
    rw [hqE, hγM, Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc] at hsm
    have h1 := herr (Q.scale + 2) (by omega)
    have h2 := herr (Q.scale + 4) le_rfl
    set Y₁ := fun ω ↦ ENNReal.ofReal
      (TwoLevel.cubeError M (1 / 16) (cubeCenter Q) (Q.scale + 2) L ω)
    set Y₂ := fun ω ↦ ENNReal.ofReal
      (TwoLevel.cubeError M (1 / 16) (cubeCenter Q) (Q.scale + 4) L ω)
    have hle : eLpNorm Y (q : ℝ≥0∞) M.P.toMeasure ≤
        eLpNorm ((Y₁ + Y₂) + fun ω ↦ ENNReal.ofReal (E ω)) (q : ℝ≥0∞) M.P.toMeasure :=
      eLpNorm_mono_enorm hYm.aestronglyMeasurable fun ω ↦ by
        simp only [enorm_eq_self, Pi.add_apply]
        exact add_le_add ENNReal.ofReal_add_le le_rfl
    refine hle.trans ((eLpNorm_add_le hq1').trans
      ((add_le_add ((eLpNorm_add_le hq1').trans (add_le_add h1 h2)) hsm).trans_eq ?_))
    have h0 : 0 ≤ Ce * √q * √γ := by
      have : 0 ≤ Ce := zero_le_one.trans hCe
      positivity
    rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (add_nonneg h0 h0)
      (by positivity : 0 ≤ Bs * √q * √γ), hB]
    congr 1
    ring
  -- the moments of the orders `4` and `q`
  have hpow : ∀ n : ℕ, n ≠ 0 → n ≤ q →
      ∫⁻ ω, Y ω ^ n ∂M.P.toMeasure ≤ ENNReal.ofReal (B ^ n * γ ^ 2) ∨ n < 4 := by
    intro n hn hnq
    rcases lt_or_ge n 4 with h4 | h4
    · exact Or.inr h4
    refine Or.inl ?_
    have h := (eLpNorm_le_eLpNorm_of_exponent_le (μ := M.P.toMeasure) (f := Y)
      (p := (n : ℝ≥0∞)) (q := (q : ℝ≥0∞)) (by exact_mod_cast hnq)).trans hYq
    have he : ∫⁻ ω, Y ω ^ n ∂M.P.toMeasure = eLpNorm Y (n : ℝ≥0∞) M.P.toMeasure ^ n := by
      have h' := eLpNorm_nnreal_pow_eq_lintegral (μ := M.P.toMeasure) (f := Y) (p := (n : NNReal))
        (Nat.cast_ne_zero.2 hn) hYm.aestronglyMeasurable
      simpa only [enorm_eq_self, NNReal.coe_natCast, ENNReal.coe_natCast,
        ENNReal.rpow_natCast] using h'.symm
    rw [he]
    refine (pow_le_pow_left' h n).trans ?_
    rw [← ENNReal.ofReal_pow (mul_nonneg hB0 (Real.sqrt_nonneg _)), mul_pow]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB0 _))
    have hs : √γ ≤ 1 := Real.sqrt_le_one.2 hγ1
    refine (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hs h4).trans_eq ?_
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hγ0.le]
  have h4 : ∫⁻ ω, Y ω ^ 4 ∂M.P.toMeasure ≤ ENNReal.ofReal (B ^ 4 * γ ^ 2) :=
    (hpow 4 (by norm_num) hq4).resolve_right (lt_irrefl _)
  have hQq : ∫⁻ ω, Y ω ^ q ∂M.P.toMeasure ≤ ENNReal.ofReal (B ^ q * γ ^ 2) :=
    (hpow q (by omega) le_rfl).resolve_right (not_lt.2 hq4)
  have hfac : ∀ ω, ENNReal.ofReal (patchFactor M₀ (ebar ω) (E ω)) = (1 + Y ω) ^ M₀ := fun ω ↦ by
    unfold patchFactor
    rw [ENNReal.ofReal_pow (add_nonneg (add_nonneg zero_le_one (hebar ω)) (hE0 ω)),
      ENNReal.ofReal_add (add_nonneg zero_le_one (hebar ω)) (hE0 ω),
      ENNReal.ofReal_add zero_le_one (hebar ω), ENNReal.ofReal_one, add_assoc]
  have herror : ∀ ω, ENNReal.ofReal (patchError M₀ (ebar ω) (E ω)) = (1 + Y ω) ^ M₀ * Y ω :=
    fun ω ↦ by
      have h0 : 0 ≤ patchFactor M₀ (ebar ω) (E ω) :=
        pow_nonneg (add_nonneg (add_nonneg zero_le_one (hebar ω)) (hE0 ω)) _
      rw [patchError, ENNReal.ofReal_mul h0, hfac, ENNReal.ofReal_add (hebar ω) (hE0 ω)]
  have h2q : ∀ (a : ℝ≥0∞) (n : ℕ), n ≤ q → (1 + a) ^ n ≤ 2 ^ q * (1 + a ^ n) := fun a n hn ↦ by
    have h1 : 1 + a ≤ 2 * max 1 a := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    refine (pow_le_pow_left' h1 n).trans ?_
    rw [mul_pow]
    refine mul_le_mul' (pow_le_pow_right₀ one_le_two hn) ?_
    rcases le_total a 1 with h | h
    · rw [max_eq_left h, one_pow]
      exact le_self_add
    · rw [max_eq_right h]
      exact le_add_self
  have h2ne : (2 : ℝ≥0∞) ^ q = ENNReal.ofReal (2 ^ q) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hγ2 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ0.le hγ1
  constructor
  · have hpt : ∀ ω, ENNReal.ofReal (patchFactor M₀ (ebar ω) (E ω)) ^ 4 ≤
        2 ^ q * (1 + Y ω ^ q) := fun ω ↦ by
      rw [hfac, ← pow_mul]
      exact (pow_le_pow_right₀ le_self_add (by omega : M₀ * 4 ≤ q)).trans (h2q _ q le_rfl)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    refine (mul_le_mul' le_rfl (add_le_add le_rfl (hQq.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (pow_nonneg hB0 _) hγ2))))).trans ?_
    rw [h2ne, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (pow_nonneg hB0 _),
      ← ENNReal.ofReal_mul (by positivity), hC]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := pow_nonneg hB0 4
    linarith only [this]
  · have hpt : ∀ ω, ENNReal.ofReal (patchError M₀ (ebar ω) (E ω)) ^ 4 ≤
        2 ^ q * (Y ω ^ 4 + Y ω ^ q) := fun ω ↦ by
      rw [herror, mul_pow, ← pow_mul]
      refine (mul_le_mul' (h2q _ (M₀ * 4) (by omega)) le_rfl).trans_eq ?_
      rw [mul_assoc, add_mul, one_mul, ← pow_add, show M₀ * 4 + 4 = q by omega]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
      lintegral_add_left (hYm.pow_const 4)]
    refine (mul_le_mul' le_rfl (add_le_add h4 hQq)).trans ?_
    rw [h2ne, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hC]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
    linarith only

end AnomalousScaling.LocalStability
