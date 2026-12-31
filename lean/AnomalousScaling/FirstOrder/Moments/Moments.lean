module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Model.Core.Model
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.IdentDistrib
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.FirstOrder.Moments.Above
import AnomalousScaling.FirstOrder.Moments.Below
import AnomalousScaling.FirstOrder.Moments.Error
import AnomalousScaling.FirstOrder.Moments.Family
import AnomalousScaling.FirstOrder.Moments.Law
import AnomalousScaling.FirstOrder.Moments.Response
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Moments of the errors

AZ Lemma `l.fo.moments` (`sections/13-first-order.tex:230-258`). The hypothesis that the
restriction of `η` to `Q` has the law of the restriction of `a_{L''}` is stated for the
restrictions `ηQ`, `aQ` as random elements of `C(closure Q, ℝ^{d×d})`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Section3
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The two sums of `13:256-257`, for the ratio `r = 3^{-2s'}`. -/
private theorem foSum_le {r q : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hq : 1 ≤ q) (N : ℕ) :
    ∑ n ∈ Finset.range N, r ^ n * (q + n) ≤
        q * (1 - r)⁻¹ + ∑' n : ℕ, (n : ℝ) * r ^ n ∧
      (N : ℝ) * r ^ N ≤ ∑' n : ℕ, (n : ℝ) * r ^ n := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) * r ^ n := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 : ∀ n : ℕ, 0 ≤ (n : ℝ) * r ^ n := fun n ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
  refine ⟨?_, h1.le_tsum N fun n _ ↦ h0 n⟩
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left q
  have heq : ∑ n ∈ Finset.range N, r ^ n * (q + n) =
      ∑ n ∈ Finset.range N, q * r ^ n + ∑ n ∈ Finset.range N, (n : ℝ) * r ^ n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [heq]
  exact add_le_add (sum_le_hasSum _ (fun n _ ↦ mul_nonneg (zero_le_one.trans hq)
    (pow_nonneg hr0 _)) hg) (h1.sum_le_tsum _ fun n _ ↦ h0 n)

/-- From the moment of `ℰ²` of order `p/2` to the error with the other comparator. -/
private theorem foTransfer_le [NeZero d] (M : ABKModel d) (L : ℤ) (x : Vec d) (l : ℤ)
    {t σ σ' ϑ q p B : ℝ} (ht : 0 < t) (hσ : 0 < σ) (hσ' : 0 < σ') (hϑ : |σ' / σ - 1| ≤ ϑ)
    (hϑ' : ϑ ≤ 1 / 4) (hq : 1 ≤ q) (hqp : q ≤ p) (hB : 0 ≤ B)
    (hmom : eLpNorm (fun ω ↦ ENNReal.ofReal
          (homogErrorS t 1 x l (coeffField M.nu L ω).toFun σ ^ 2))
        (ENNReal.ofReal (p / 2)) M.P.toMeasure ≤ ENNReal.ofReal B)
    (hm : Measurable fun ω ↦ foError t σ' x l (coeffField M.nu L ω).toFun) :
    eLpNorm (fun ω ↦ foError t σ' x l (coeffField M.nu L ω).toFun) (ENNReal.ofReal q)
        M.P.toMeasure ≤ ENNReal.ofReal (Real.sqrt 5 * Real.sqrt B + 2 * ϑ) := by
  set μ := M.P.toMeasure
  set F : (ℤ → ShellField d) → ℝ := fun ω ↦
    homogErrorS t 1 x l (coeffField M.nu L ω).toFun σ with hF
  have hFm : Measurable F := foMeasurable_homogErrorS M L x l ht hσ
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω ↦ homogErrorS_nonneg ht ..
  have hp0 : 0 < p := zero_lt_one.trans_le (hq.trans hqp)
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  have hFnorm : eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Real.sqrt B) := by
    have heq : (fun ω ↦ ENNReal.ofReal (F ω ^ 2)) = fun ω ↦ ‖F ω‖ₑ ^ (2 : ℝ) := by
      funext ω
      rw [Real.enorm_of_nonneg (hF0 ω), ENNReal.rpow_two, ENNReal.ofReal_pow (hF0 ω)]
    rw [heq, eLpNorm_enorm_rpow _ hFm.aestronglyMeasurable two_pos,
      ← ENNReal.ofReal_mul (half_pos hp0).le, div_mul_cancel₀ p two_ne_zero] at hmom
    refine (ENNReal.rpow_le_rpow_iff two_pos).1 (hmom.trans_eq ?_)
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hB]
  have hell : ∀ ω, IsUniformlyElliptic (cube x l) (coeffField M.nu L ω).toFun := fun ω ↦
    coeffField_isUniformlyElliptic M.nu_pos L ω
      (compare_cube_domain x l).1.isBoundedDomain.isBounded
  have hpt : ∀ ω, foError t σ' x l (coeffField M.nu L ω).toFun ≤ Real.sqrt 5 * F ω + 2 * ϑ := by
    intro ω
    have h := foError_le ht σ' x l (coeffField M.nu L ω).toFun (H := 0)
      (by rw [neg_zero]; exact Matrix.transpose_zero)
    simp only [sub_zero] at h
    exact h.trans (foHomogErrorS_comparator_le (hell ω) ht hσ hσ' hϑ hϑ')
  have hϑ0 : 0 ≤ ϑ := (abs_nonneg _).trans hϑ
  have h1 : eLpNorm (fun ω ↦ foError t σ' x l (coeffField M.nu L ω).toFun) (ENNReal.ofReal q) μ ≤
      eLpNorm ((fun ω ↦ Real.sqrt 5 * F ω) + fun _ ↦ 2 * ϑ) (ENNReal.ofReal q) μ := by
    refine eLpNorm_mono_real hm.aestronglyMeasurable fun ω ↦ ?_
    rw [Real.norm_of_nonneg (foError_nonneg ht ..)]
    exact hpt ω
  refine h1.trans ((eLpNorm_add_le hq1).trans ?_)
  rw [ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg zero_le_two hϑ0)]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [show (fun ω ↦ Real.sqrt 5 * F ω) = Real.sqrt 5 • F from rfl, eLpNorm_const_smul,
      Real.enorm_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul' le_rfl ((eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal hqp)).trans hFnorm)
  · rw [eLpNorm_const _ (zero_lt_one.trans_le hq1).ne' (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_of_nonneg (mul_nonneg zero_le_two hϑ0)]

/-- **AZ `l.fo.moments`** (`13:230-258`, moments of the errors). Here `σ = σ̄_{L'}`,
`ε = foError (s/8) σ`, `ε♭ = foError (1/16) σ`, `s = s_f` and `c_H = (2 C_hom log 3)⁻¹`. -/
theorem fo_moments (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom →
      ∀ κ : ℝ, 2 / 3 < κ → κ < 1 → ∀ (Nstar : ℕ) (s : ℝ), 0 < s → s ≤ 1 / 4 →
        ∃ C c γ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ₀ ∧
          ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
            γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ → ∀ q : ℝ, 1 ≤ q → q ≤ c / γ →
              ∀ (L' L'' l : ℤ) (x : Vec d), |l - L'| ≤ Nstar * h → |L'' - L'| ≤ Nstar * h →
                ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (η : Ω' → CoeffField d)
                  (ηQ : Ω' → C(closure (cube x l), Mat d))
                  (aQ : (ℤ → ShellField d) → C(closure (cube x l), Mat d)),
                  (∀ ω y, aQ ω y = (coeffField M.nu L'' ω).toFun y) →
                  IdentDistrib ηQ aQ P' M.P.toMeasure →
                  (∀ᵐ ω' ∂P', ∀ y : closure (cube x l), η ω' y = ηQ ω' y) →
                    eLpNorm (fun ω' ↦ foError (s / 8) (sigmaBar M L') x l (η ω'))
                        (ENNReal.ofReal q) P' ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) ∧
                      (L'' < l →
                        eLpNorm (fun ω' ↦ foError (1 / 16) (sigmaBar M L') x l (η ω'))
                            (ENNReal.ofReal q) P' ≤
                          ENNReal.ofReal
                            (C * Real.sqrt ((q + ((l : ℝ) - L'')) * γ) *
                                ((1 + ((l : ℝ) - L'')) ^ (1 / 2 : ℝ) *
                                    (3 : ℝ) ^ (-(2 * Chom * Real.log 3)⁻¹ * ((l : ℝ) - L'')) +
                                  Real.sqrt γ) +
                              C * γ * (h : ℝ) ^ 2)) := by
  obtain ⟨Chom₀, hChom₀, hbelow⟩ := foBelow_eLpNorm_le d cstar hcstar
  refine ⟨Chom₀, hChom₀, fun Chom hChom κ hκ hκ1 Nstar s hs hs4 ↦ ?_⟩
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos,
      fun γ M _ _ _ ↦ absurd M.shellPrefix.dimension hd⟩
  have hChom8 : 8 ≤ Chom := hChom₀.trans hChom
  have hChom0 : 0 < Chom := by linarith only [hChom8]
  obtain ⟨Cin, γin, hCin, hγin, hin⟩ := fo_input d hcstar hκ hκ1 Nstar
  obtain ⟨Ca, Cha, γa, hCa, hCha, hγa, habove⟩ := foAbove_eLpNorm_le d hd cstar hcstar (2 * Cin)
    (by positivity) (s / 8) (by positivity) (by linarith only [hs4])
  obtain ⟨C1, Ch1, γ1, hC1, hCh1, hγ1, hb1⟩ :=
    hbelow Chom hChom (s / 8) (by positivity) (by linarith only [hs4])
  obtain ⟨C2, Ch2, γ2, hC2, hCh2, hγ2, hb2⟩ :=
    hbelow Chom hChom (1 / 16) (by norm_num) (by norm_num)
  obtain ⟨γh, hγh, hγh256, hblock⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 0
    (a := 1 / 2) (by norm_num) 2 one_pos
  set Ch := max (max Cha Ch1) Ch2 with hCh
  have hCha' : Cha ≤ Ch := (le_max_left _ _).trans (le_max_left _ _)
  have hCh1' : Ch1 ≤ Ch := (le_max_right _ _).trans (le_max_left _ _)
  have hCh2' : Ch2 ≤ Ch := le_max_right _ _
  have hCh1le : 1 ≤ Ch := hCha.trans hCha'
  have hCh0 : 0 < Ch := zero_lt_one.trans_le hCh1le
  -- the geometric sums
  set r : ℝ := (3 : ℝ) ^ (-(2 * (s / 8))) with hr
  set ρ : ℝ := (3 : ℝ) ^ (-(2 * (1 / 16 : ℝ))) with hρ
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_three _
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg zero_le_three _
  have hr1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set S₁ : ℝ := ∑' n : ℕ, (n : ℝ) * r ^ n with hS₁
  set T₁ : ℝ := ∑' n : ℕ, (n : ℝ) * ρ ^ n with hT₁
  have hS₁0 : 0 ≤ S₁ := tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
  have hT₁0 : 0 ≤ T₁ := tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _)
  have hS₀0 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hr1.le)
  have hT₀0 : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hρ1.le)
  set D₁ : ℝ := 1 + 3 * S₁ + 2 * (1 - r)⁻¹ with hD₁
  set D₂ : ℝ := 1 + (1 - ρ)⁻¹ + T₁ with hD₂
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₂0 : 0 ≤ D₂ := by positivity
  set A₁ : ℝ := Real.sqrt 5 * Real.sqrt (2 * C1 * D₁) + 4 * Cin with hA₁
  set A₂ : ℝ := Real.sqrt 5 * Real.sqrt (2 * C2 * D₂) with hA₂
  set C := max (max Ca A₁) (max A₂ (4 * Cin)) with hC
  have hCa' : Ca ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hA₁' : A₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hA₂' : A₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCin' : 4 * Cin ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 < C := hCa.trans_le hCa'
  set γs : ℝ := min (((8 * Cin)⁻¹) ^ 2) (((8 * d * Nstar * Ch + 1)⁻¹) ^ 2) with hγs
  have hγs0 : 0 < γs := lt_min (by positivity) (by positivity)
  set γ₀ : ℝ := min (min (min γin γa) (min γ1 γ2)) (min (min γh γs) (8 * Ch)⁻¹) with hγ₀
  have hγ₀0 : 0 < γ₀ := lt_min (lt_min (lt_min hγin hγa) (lt_min hγ1 hγ2))
    (lt_min (lt_min hγh hγs0) (by positivity))
  refine ⟨C, (8 * Ch)⁻¹, γ₀, hC0, by positivity, hγ₀0,
    fun γ M hM hrot hγ h hh q hq hqc L' L'' l x hlL hLL Ω' _ P' η ηQ aQ haQ hlaw hη ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  simp only [hγ₀, hγs, le_min_iff] at hγ
  obtain ⟨⟨⟨hγin', hγa'⟩, hγ1', hγ2'⟩, ⟨hγh', hγC, hγN⟩, hγCh⟩ := hγ
  have hγ1le : γ ≤ 1 := hγh'.trans (hγh256.trans (by norm_num))
  have hsγ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  -- the block length
  have hγh2 : γ * (h : ℝ) ^ 2 ≤ Real.sqrt γ := by
    have h1 := (hblock γ hγ0 hγh' h hh).2
    rw [← Real.sqrt_eq_rpow, Real.rpow_two] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hsγ0
    rwa [← mul_assoc, Real.mul_self_sqrt hγ0.le, mul_one] at h2
  have hsCin : Real.sqrt γ ≤ (8 * Cin)⁻¹ := (Real.sqrt_le_left (by positivity)).2 hγC
  have hsN : Real.sqrt γ ≤ (8 * d * Nstar * Ch + 1)⁻¹ :=
    (Real.sqrt_le_left (by positivity)).2 hγN
  have hin' : ∀ k : ℤ, |k - L'| ≤ Nstar * h → ∀ (S : Set (Vec d)) (j : ShellField d),
      ENNReal.ofReal (sigmaBar M L')⁻¹ * Root.shellSize 0 k S j ≤
        ENNReal.ofReal (2 * Cin * Real.sqrt γ) * Root.shellSize M.gamma k S j := by
    intro k hk S j
    have h1 := (hin M hM.2.1 (hM.1 ▸ hγin') h (hM.1 ▸ hh) L' k hk).2.2.2 S j
    refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    rw [hM.1]
    exact mul_le_mul_of_nonneg_right (by linarith only [hCin]) hsγ0
  set ϑ : ℝ := 2 * Cin * γ * (h : ℝ) ^ 2 with hϑdef
  have hϑs : ϑ ≤ 2 * Cin * Real.sqrt γ := by
    have h1 := mul_le_mul_of_nonneg_left hγh2 (show 0 ≤ 2 * Cin by positivity)
    rw [hϑdef]
    linear_combination h1
  have hϑ4 : ϑ ≤ 1 / 4 := by
    refine hϑs.trans ((mul_le_mul_of_nonneg_left hsCin (by positivity)).trans_eq ?_)
    field_simp
    norm_num
  have hσ : ∀ k, 0 < sigmaBar M k := fun k ↦ (Annealed.sigmaBar M k).2
  have hratio : ∀ k : ℤ, |k - L'| ≤ Nstar * h → |sigmaBar M L' / sigmaBar M k - 1| ≤ ϑ := by
    intro k hk
    have h1 := (hin M hM.2.1 (hM.1 ▸ hγin') h (hM.1 ▸ hh) L' k hk).2.1
    rw [hM.1] at h1
    have hδ : Cin * γ * (h : ℝ) ^ 2 ≤ 1 / 8 := by
      have h2 : Cin * γ * (h : ℝ) ^ 2 = ϑ / 2 := by
        rw [hϑdef]
        ring
      linarith only [h2, hϑ4]
    set u := sigmaBar M k / sigmaBar M L' with hu
    have hu2 : 1 / 2 ≤ u := by linarith only [(abs_le.1 (h1.trans hδ)).1]
    have hu0 : 0 < u := by linarith only [hu2]
    have hinv : sigmaBar M L' / sigmaBar M k = u⁻¹ := by rw [hu, inv_div]
    have heq : u⁻¹ - 1 = (1 - u) * u⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hu0.ne']
    have h2 : u⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hu0 two_pos]
      linarith only [hu2]
    rw [hinv, heq, abs_mul, abs_of_pos (inv_pos.2 hu0), abs_sub_comm]
    refine (mul_le_mul h1 h2 (inv_nonneg.2 hu0.le) (by positivity)).trans_eq ?_
    rw [hϑdef]
    ring
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hqCh : q ≤ (8 * Ch * γ)⁻¹ := by
    rw [mul_inv, ← div_eq_mul_inv]
    exact hqc
  -- only the law of the restriction matters
  have hell : ∀ (ω : ℤ → ShellField d),
      IsUniformlyElliptic (cube x l) (coeffField M.nu L'' ω).toFun := fun ω ↦
    coeffField_isUniformlyElliptic M.nu_pos L'' ω
      (compare_cube_domain x l).1.isBoundedDomain.isBounded
  have hm : ∀ t : ℝ, 0 < t → Measurable fun ω ↦
      foError t (sigmaBar M L') x l (coeffField M.nu L'' ω).toFun := fun t ht ↦
    measurable_foError M.nu_pos
      (fun ω i j ↦ (continuous_coeffField M.nu L'' ω).matrix_elem i j)
      (fun ω y i j ↦ coeffField_add_swap M.nu L'' ω y i j)
      (fun y i j ↦ (measurable_apply_entry y i j).comp (measurable_coeffField M.nu L''))
      hell ht (hσ L')
  have htrans : ∀ t : ℝ, 0 < t →
      eLpNorm (fun ω' ↦ foError t (sigmaBar M L') x l (η ω')) (ENNReal.ofReal q) P' =
        eLpNorm (fun ω ↦ foError t (sigmaBar M L') x l (coeffField M.nu L'' ω).toFun)
          (ENNReal.ofReal q) M.P.toMeasure := fun t ht ↦
    foLaw_eLpNorm_eq M L'' x l ht (hσ L') haQ hlaw hη _
  rw [htrans (s / 8) (by positivity), htrans (1 / 16) (by norm_num)]
  rcases le_or_gt l L'' with hlL'' | hLl
  · refine ⟨?_, fun h ↦ absurd h (not_lt.2 hlL'')⟩
    refine (habove γ M hM hrot hγa' L' L'' l x hlL'' ϑ (hratio l hlL) hϑ4 hϑs
      (fun k hk S j ↦ hin' k ?_ S j) q hq (hqCh.trans ?_)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCa' (Real.sqrt_nonneg _)))
    · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hk
      rw [abs_le] at hlL hLL ⊢
      exact ⟨by linarith only [h1, hlL.1], by linarith only [h2, hLL.2]⟩
    · refine inv_anti₀ (mul_pos (zero_lt_one.trans_le hCha) hγ0)
        (mul_le_mul_of_nonneg_right ?_ hγ0.le)
      linarith only [hCha', hCh0]
  -- the cube lies above the cutoff
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hLl.le)
  have hNR : (l : ℝ) - L'' = N := by exact_mod_cast hN
  set p : ℝ := max q 2 with hp
  have hp2 : 2 ≤ p := le_max_right _ _
  have hqp : q ≤ p := le_max_left _ _
  have hp1 : 1 ≤ p := hq.trans hqp
  have hp2q : p ≤ 2 * q := max_le (by linarith only [hq0]) (by linarith only [hq])
  have hNh : N ≤ 2 * (Nstar * h) := by
    rw [abs_le] at hlL hLL
    have h1 : (N : ℤ) ≤ 2 * ((Nstar : ℤ) * h) := by lia
    exact_mod_cast h1
  have hpN : p + 2 * d * N ≤ (Ch * γ)⁻¹ := by
    have hhh : (h : ℝ) ≤ (h : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero h
    have hγh1 : γ * h ≤ Real.sqrt γ := (mul_le_mul_of_nonneg_left hhh hγ0.le).trans hγh2
    set X := (Ch * γ)⁻¹ with hX
    have hX0 : 0 < X := inv_pos.2 (mul_pos hCh0 hγ0)
    have h8X : (8 * Ch * γ)⁻¹ = X / 8 := by
      rw [hX, mul_assoc, mul_inv, div_eq_inv_mul]
    have h2X : 2 ≤ X / 4 := by
      have h1 : 8 ≤ X := by
        rw [hX, le_inv_comm₀ (by norm_num) (mul_pos hCh0 hγ0)]
        have h2 := mul_le_mul_of_nonneg_left hγCh hCh0.le
        refine h2.trans_eq ?_
        field_simp
      linarith only [h1]
    have hpX : p ≤ X / 4 := max_le (by linarith only [hqCh, h8X, hX0]) h2X
    have hdN : 2 * (d : ℝ) * N ≤ X / 2 := by
      have h1 : (N : ℝ) ≤ 2 * (Nstar * h) := by exact_mod_cast hNh
      have h2 : 8 * (d : ℝ) * Nstar * Ch * Real.sqrt γ ≤ 1 := by
        have h3 : (0 : ℝ) < 8 * d * Nstar * Ch + 1 := by positivity
        have h4 := mul_le_mul_of_nonneg_left hsN h3.le
        rw [mul_inv_cancel₀ h3.ne'] at h4
        linarith only [h4, hsγ0]
      have h5 : 2 * (d : ℝ) * N * (Ch * γ) ≤ 1 / 2 := by
        have h6 := mul_le_mul_of_nonneg_left h1
          (show 0 ≤ 2 * (d : ℝ) * (Ch * γ) by positivity)
        have h7 := mul_le_mul_of_nonneg_left hγh1
          (show 0 ≤ 4 * (d : ℝ) * Nstar * Ch by positivity)
        linear_combination h6 + h7 + (1 / 2 : ℝ) * h2
      have h8 := mul_le_mul_of_nonneg_right h5 hX0.le
      rw [hX, mul_inv_cancel_right₀ (mul_pos hCh0 hγ0).ne'] at h8
      rw [hX]
      linear_combination h8
    linarith only [hpX, hdN, hX0]
  have hmono : ∀ Ch' : ℝ, 1 ≤ Ch' → Ch' ≤ Ch → p + 2 * d * N ≤ (Ch' * γ)⁻¹ := fun Ch' h1 h2 ↦
    hpN.trans (inv_anti₀ (mul_pos (zero_lt_one.trans_le h1) hγ0)
      (mul_le_mul_of_nonneg_right h2 hγ0.le))
  have hexpN : ∀ (t : ℝ) (n : ℕ), (3 : ℝ) ^ (-(2 * t) * n) = ((3 : ℝ) ^ (-(2 * t))) ^ n :=
    fun t n ↦ Real.rpow_mul_natCast zero_le_three _ _
  have h4ϑ : 2 * ϑ = 4 * Cin * γ * (h : ℝ) ^ 2 := by
    rw [hϑdef]
    ring
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hpN0 : 0 ≤ p + N := add_nonneg (zero_le_one.trans hp1) hN0
  have hexp0 : ∀ n : ℕ, 0 ≤ Real.exp (-(((N : ℝ) - n) / Chom)) := fun n ↦ (Real.exp_pos _).le
  constructor
  · set Q₁ : ℝ := (p + N) * (3 : ℝ) ^ (-(2 * (s / 8)) * N) +
      ∑ n ∈ Finset.range N, (3 : ℝ) ^ (-(2 * (s / 8)) * n) * (p + n) *
        (Real.exp (-(((N : ℝ) - n) / Chom)) + γ) with hQ
    have hQ0 : 0 ≤ Q₁ := add_nonneg (mul_nonneg hpN0 (Real.rpow_nonneg zero_le_three _))
      (Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_three _)
        (add_nonneg (zero_le_one.trans hp1) (Nat.cast_nonneg _)))
        (add_nonneg (hexp0 n) hγ0.le))
    have hQle : Q₁ ≤ D₁ * p := by
      obtain ⟨hsum, hNr⟩ := foSum_le hr0 hr1 hp1 N
      have hrN : r ^ N ≤ 1 := pow_le_one₀ hr0 hr1.le
      have hfirst : (p + N) * r ^ N ≤ p + S₁ := by
        rw [add_mul]
        exact add_le_add (mul_le_of_le_one_right (zero_le_one.trans hp1) hrN) hNr
      have hsecond : ∑ n ∈ Finset.range N, r ^ n * (p + n) *
          (Real.exp (-(((N : ℝ) - n) / Chom)) + γ) ≤
          2 * (p * (1 - r)⁻¹ + S₁) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum zero_le_two)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn' : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hn).le
        have he : Real.exp (-(((N : ℝ) - n) / Chom)) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]
          exact div_nonneg (sub_nonneg.2 hn') hChom0.le
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith only [he, hγ1le])
          (mul_nonneg (pow_nonneg hr0 _) (add_nonneg (zero_le_one.trans hp1) (Nat.cast_nonneg _)))
      have hS : S₁ ≤ S₁ * p := le_mul_of_one_le_right hS₁0 hp1
      simp only [hQ, hexpN, ← hr]
      refine (add_le_add hfirst hsecond).trans ?_
      rw [hD₁]
      linear_combination 3 * hS
    have hmom := hb1 γ M hM hrot hγ1' L'' l x N hN.symm p hp2 (hmono Ch1 hCh1 hCh1')
    rw [← hQ] at hmom
    refine (foTransfer_le M L'' x l (by positivity) (hσ L'') (hσ L') (hratio L'' hLL) hϑ4 hq hqp
      (mul_nonneg (mul_nonneg hC1.le hγ0.le) hQ0) hmom (hm (s / 8) (by positivity))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hB : C1 * γ * Q₁ ≤ (2 * C1 * D₁) * (q * γ) := by
      have h1 := mul_le_mul_of_nonneg_left (hQle.trans (mul_le_mul_of_nonneg_left hp2q hD₁0))
        (mul_nonneg hC1.le hγ0.le)
      linear_combination h1
    have hsB := Real.sqrt_le_sqrt hB
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * C1 * D₁)] at hsB
    have hγq : Real.sqrt γ ≤ Real.sqrt (q * γ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ0.le hq)
    have h2 : 2 * ϑ ≤ 4 * Cin * Real.sqrt (q * γ) := by
      have h3 := mul_le_mul_of_nonneg_left (hγh2.trans hγq) (show 0 ≤ 4 * Cin by positivity)
      rw [h4ϑ]
      linear_combination h3
    refine (add_le_add (mul_le_mul_of_nonneg_left hsB (Real.sqrt_nonneg _)) h2).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hA₁' (Real.sqrt_nonneg _))
    rw [hA₁]
    ring
  · intro _
    set e : ℝ := (3 : ℝ) ^ (-(2 * Chom * Real.log 3)⁻¹ * N) with he
    have he0 : 0 ≤ e := Real.rpow_nonneg zero_le_three _
    set ε : ℝ := Real.exp (-(1 / Chom)) with hε
    have hε0 : 0 ≤ ε := (Real.exp_pos _).le
    have hlog : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le three_pos]
      exact Real.exp_one_lt_three.le
    have hlog0 : 0 < Real.log 3 := zero_lt_one.trans_le hlog
    have hεexp : ∀ n : ℕ, n ≤ N → Real.exp (-(((N : ℝ) - n) / Chom)) = ε ^ (N - n) := by
      intro n hn
      rw [hε, ← Real.exp_nat_mul, Nat.cast_sub hn]
      congr 1
      ring
    have hρε : ρ ≤ ε := by
      rw [hρ, hε, Real.rpow_def_of_pos three_pos, Real.exp_le_exp]
      have h1 : 1 / Chom ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hChom8
      linarith only [h1, hlog]
    have hee : e ^ 2 = ε ^ N := by
      rw [he, hε, Real.rpow_def_of_pos three_pos, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    set Q₂ : ℝ := (p + N) * (3 : ℝ) ^ (-(2 * (1 / 16 : ℝ)) * N) +
      ∑ n ∈ Finset.range N, (3 : ℝ) ^ (-(2 * (1 / 16 : ℝ)) * n) * (p + n) *
        (Real.exp (-(((N : ℝ) - n) / Chom)) + γ) with hQ
    have hQ0 : 0 ≤ Q₂ := add_nonneg (mul_nonneg hpN0 (Real.rpow_nonneg zero_le_three _))
      (Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_three _)
        (add_nonneg (zero_le_one.trans hp1) (Nat.cast_nonneg _)))
        (add_nonneg (hexp0 n) hγ0.le))
    have hQle : Q₂ ≤ D₂ * (p + N) * ((1 + N) * ε ^ N + γ) := by
      obtain ⟨hsum, -⟩ := foSum_le hρ0 hρ1 hp1 N
      have hεN : 0 ≤ ε ^ N := pow_nonneg hε0 _
      have hfirst : (p + N) * ρ ^ N ≤ (p + N) * ε ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρε N) hpN0
      have hterm : ∀ n ∈ Finset.range N, ρ ^ n * (p + n) *
          (Real.exp (-(((N : ℝ) - n) / Chom)) + γ) ≤
          (p + N) * ε ^ N + γ * (ρ ^ n * (p + n)) := by
        intro n hn
        have hnN : n ≤ N := (Finset.mem_range.1 hn).le
        have hn' : (n : ℝ) ≤ N := by exact_mod_cast hnN
        have hpn : 0 ≤ p + n := add_nonneg (zero_le_one.trans hp1) (Nat.cast_nonneg _)
        have h1 : ρ ^ n * ε ^ (N - n) ≤ ε ^ N := by
          refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0 hρε n)
            (pow_nonneg hε0 _)).trans_eq ?_
          rw [← pow_add, Nat.add_sub_cancel' hnN]
        have h2 := mul_le_mul (show p + n ≤ p + N by linarith only [hn']) h1
          (mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg hε0 _)) hpN0
        rw [hεexp n hnN]
        linear_combination h2
      have hsecond := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum] at hsecond
      have hS : p * (1 - ρ)⁻¹ + T₁ ≤ ((1 - ρ)⁻¹ + T₁) * (p + N) := by
        have h1 := mul_le_mul_of_nonneg_left (show p ≤ p + N by linarith only [hN0]) hT₀0
        have h2 := le_mul_of_one_le_right hT₁0 (show 1 ≤ p + N by linarith only [hN0, hp1])
        linear_combination h1 + h2
      have hrest := mul_le_mul_of_nonneg_left (hsum.trans hS) hγ0.le
      simp only [hQ, hexpN, ← hρ]
      refine (add_le_add hfirst (hsecond.trans (add_le_add le_rfl hrest))).trans ?_
      have hX : 0 ≤ (p + N) * ((1 + N) * ε ^ N) :=
        mul_nonneg hpN0 (mul_nonneg (by positivity) hεN)
      have h1 := mul_nonneg (add_nonneg hT₀0 hT₁0) hX
      have h2 := mul_nonneg hpN0 hγ0.le
      rw [hD₂]
      linear_combination h1 + h2
    have hmom := hb2 γ M hM hrot hγ2' L'' l x N hN.symm p hp2 (hmono Ch2 hCh2 hCh2')
    rw [← hQ] at hmom
    refine (foTransfer_le M L'' x l (by norm_num) (hσ L'') (hσ L') (hratio L'' hLL) hϑ4 hq hqp
      (mul_nonneg (mul_nonneg hC2.le hγ0.le) hQ0) hmom (hm (1 / 16) (by norm_num))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    set Y : ℝ := (q + N) * γ with hY
    have hY0 : 0 ≤ Y := mul_nonneg (add_nonneg hq0.le hN0) hγ0.le
    set Z : ℝ := (1 + N) * ε ^ N + γ with hZ
    have hZ0 : 0 ≤ Z := add_nonneg (mul_nonneg (by positivity) (pow_nonneg hε0 _)) hγ0.le
    have hB : C2 * γ * Q₂ ≤ (2 * C2 * D₂) * Y * Z := by
      have h1 := mul_le_mul_of_nonneg_left hQle (mul_nonneg hC2.le hγ0.le)
      have h2 : p + N ≤ 2 * (q + N) := by linarith only [hp2q, hN0]
      have h3 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (mul_nonneg (mul_nonneg hC2.le hγ0.le) hD₂0) hZ0)
      rw [hY]
      linear_combination h1 + h3
    have hsZ : Real.sqrt Z ≤ Real.sqrt (1 + N) * e + Real.sqrt γ := by
      have h1 : 0 ≤ Real.sqrt (1 + N) * e := mul_nonneg (Real.sqrt_nonneg _) he0
      rw [Real.sqrt_le_left (add_nonneg h1 hsγ0), add_sq, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + N), Real.sq_sqrt hγ0.le, hee, hZ]
      have h2 := mul_nonneg h1 hsγ0
      linarith only [h2]
    have hsB := Real.sqrt_le_sqrt hB
    rw [Real.sqrt_mul (mul_nonneg (by positivity) hY0),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * C2 * D₂)] at hsB
    have hmain : Real.sqrt 5 * Real.sqrt (C2 * γ * Q₂) ≤
        C * Real.sqrt Y * (Real.sqrt (1 + N) * e + Real.sqrt γ) := by
      refine (mul_le_mul_of_nonneg_left (hsB.trans (mul_le_mul_of_nonneg_left hsZ
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (Real.sqrt_nonneg _)).trans ?_
      have h1 : 0 ≤ Real.sqrt Y * (Real.sqrt (1 + N) * e + Real.sqrt γ) :=
        mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) he0) hsγ0)
      have h2 := mul_le_mul_of_nonneg_right hA₂' h1
      rw [hA₂] at h2
      linear_combination h2
    have hlast : 2 * ϑ ≤ C * γ * (h : ℝ) ^ 2 := by
      rw [h4ϑ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCin' hγ0.le) (sq_nonneg _)
    rw [hNR, ← Real.sqrt_eq_rpow]
    exact add_le_add hmain hlast

end AnomalousScaling.FirstOrder
