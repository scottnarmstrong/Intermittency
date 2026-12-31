module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.normalizedSize
public import AZCondensed.Model.Law.Completion
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Maximal.Order.Small
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Oscillation on the common cube of two lower-cutoff comparisons. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay DivergenceFormProcess.Form
open scoped ENNReal NNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem shellComparisonRemainder_memLp (M : ABKModel d)
    (z : Vec d) (m : ℤ) (gap : ℕ) (ω : ℤ → ShellField d) (η ξ : Vec d) :
    MemLp (shellComparisonRemainder M z m gap ω η ξ) 2 (volume.restrict (cube z m)) := by
  let : NeZero d := neZero_of_model M
  let W := cube z m
  have hW : IsOpen W ∧ Bornology.IsBounded W :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let u := solutionZeroTrace W hW (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hW.2) η 0
  let v := freshSolutionZeroTrace M z m gap ω ξ
  have heq : shellComparisonRemainder M z m gap ω η ξ =
      fun x ↦ ZeroTraceSobolev.toL2 u x - ZeroTraceSobolev.toL2 v x :=
    shellComparisonRemainder_eq_sub_corrections M z m gap ω η ξ
  rw [heq]
  exact (Lp.memLp (ZeroTraceSobolev.toL2 u)).sub (Lp.memLp (ZeroTraceSobolev.toL2 v))

private theorem shellB_oscillation_sub_le {S : Set (Vec d)}
    [IsFiniteMeasure (volume.restrict S)] (j : ℤ) {u v : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict S)) (hv : MemLp v 2 (volume.restrict S)) :
    oscillationScaled j S (fun x ↦ u x - v x) ≤ oscillationScaled j S u + oscillationScaled j S v := by
  rw [oscillationScaled, oscillationScaled, oscillationScaled, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (oscillation_sub_le (hu.integrable (by norm_num)) (hv.integrable (by norm_num))
      (hu.sub (memLp_const _)) (hv.sub (memLp_const _)).neg) (by positivity)

private theorem shellB_weighted_minkowski {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ζ F G H : Ω → ℝ≥0∞}
    (hζ : AEMeasurable ζ μ) (hG : AEMeasurable G μ) (hH : AEMeasurable H μ)
    (h : ∀ ω, F ω ≤ G ω + H ω) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ω, ζ ω * F ω ^ q ∂μ) ^ (1 / q) ≤
      (∫⁻ ω, ζ ω * G ω ^ q ∂μ) ^ (1 / q) + (∫⁻ ω, ζ ω * H ω ^ q ∂μ) ^ (1 / q) := by
  let ν := μ.withDensity ζ
  have htilt (Y : Ω → ℝ≥0∞) (hY : AEMeasurable Y μ) :
      ∫⁻ ω, ζ ω * Y ω ^ q ∂μ = ∫⁻ ω, Y ω ^ q ∂ν := by
    simpa only [ν, Pi.mul_apply] using
      (lintegral_withDensity_eq_lintegral_mul₀ hζ (hY.pow_const q)).symm
  have hmon : (∫⁻ ω, ζ ω * F ω ^ q ∂μ) ^ (1 / q) ≤
      (∫⁻ ω, ζ ω * (G ω + H ω) ^ q ∂μ) ^ (1 / q) :=
    ENNReal.rpow_le_rpow
      (lintegral_mono fun ω ↦ mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (h ω) (by linarith)))
      (by positivity)
  rw [htilt (fun ω ↦ G ω + H ω) (hG.add hH)] at hmon
  rw [htilt G hG, htilt H hH]
  exact hmon.trans (ENNReal.lintegral_Lp_add_le
    (hG.mono_ac (withDensity_absolutelyContinuous μ ζ))
    (hH.mono_ac (withDensity_absolutelyContinuous μ ζ)) hq)

private theorem shellB_geometric_decay {γ p : ℝ} (hγ : 0 < γ) (hγmax : γ ≤ 1 / 4)
    (hp : 2 ≤ p) (hrange : p ^ 2 * γ * blockLength γ ≤ 1)
    (γ₁ : ℝ)
    (hsmall : ∀ γ' : ℝ, 0 < γ' → γ' ≤ min γ₁ (1 / 4) →
      ∀ p' : ℝ, 2 ≤ p' → p' ≤ (γ' * (blockLength γ' : ℝ)) ^ (-1 / 2 : ℝ) →
        (3 : ℝ) ^ (-blockLength γ') ≤ Real.sqrt γ' ∧
        (blockLength γ' : ℝ) ^ 4 * Real.sqrt (p' * γ') ≤ 1)
    (hγ₁ : γ ≤ γ₁) :
    (3 : ℝ) ^ (-blockLength γ) ≤ Real.sqrt γ ∧ 1 ≤ (blockLength γ : ℝ) := by
  have hlog := Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ (by linarith)
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ from Int.ceil_pos.mpr
      (mul_pos (by norm_num) (abs_pos.mpr hlog.ne)))
  have hbase : 0 < γ * (blockLength γ : ℝ) := mul_pos hγ (zero_lt_one.trans_le hh)
  have hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hbase.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, Real.le_sqrt (by linarith)]
    rw [← one_div, le_div_iff₀ hbase]
    · simpa only [mul_assoc] using hrange
    · exact inv_nonneg.mpr hbase.le
  exact ⟨(hsmall γ hγ (le_min hγ₁ hγmax) p hp hp').1, hh⟩

/-- Equation (7.28). The oscillation moment of the difference on a common cube at least one cutoff
block above the lower cutoff is bounded by the nonlinear error scale. -/
theorem local_two_comparisons_oscillation_le_of_inputs
    (d : ℕ) (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (A Cη : ℝ) (_hA : 1 ≤ A) (Cζ : ℝ≥0) (_hCζ : 1 ≤ Cζ)
    (e_local_fresh_sum :
      ∃ D C₀ γ₀ : ℝ, 0 < D ∧ max 256 (3 * (J : ℝ)) ≤ C₀ ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
        p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
      ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
        (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
        (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
      ∀ (z x : Vec d) (m j : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
        ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
        ((x ∈ cube z (m - 2) ∧ L ≤ j ∧ j < m) ∨ (x = z ∧ j = m)) →
      ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
      ∀ ξ : Vec d, euclideanNorm ξ = 1 →
        (∫⁻ ω, (ENNReal.ofReal (euclideanNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
          (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
      let Y := fun ω ↦ ENNReal.ofReal (oscillationScaled j (cube x j)
        (shellComparisonRemainder M z m (m - L).toNat ω (η ω) ξ))
      AEMeasurable Y M.P.toMeasure ∧
        (∫⁻ ω, ζ ω * Y ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (D * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / (J : ℝ)) +
            D * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q))) :
    ∃ C C₀ γ₀ : ℝ, 0 < C ∧ max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
      p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
      (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
    ∀ (x : Vec d) (j : ℤ), (J : ℤ) * blockLength γ ≤ j - L →
      ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
    ∀ (z : Fin 2 → Vec d) (m : Fin 2 → ℤ),
      (∀ a, 1 ≤ m a - L ∧ m a - L ≤ 3 * (J : ℤ) * blockLength γ) →
      (∀ a, (x ∈ cube (z a) (m a - 2) ∧ L ≤ j ∧ j < m a) ∨ (x = z a ∧ j = m a)) →
    ∀ (η : Fin 2 → (ℤ → ShellField d) → Vec d), (∀ a, AEMeasurable (η a) M.P.toMeasure) →
    ∀ ξ : Vec d, euclideanNorm ξ = 1 →
      (∀ a, (∫⁻ ω, (ENNReal.ofReal (euclideanNorm (η a ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ))) →
    let w := fun a ω ↦ shellComparisonRemainder M (z a) (m a) (m a - L).toNat ω (η a ω) ξ
    (∫⁻ ω, ζ ω * (ENNReal.ofReal (oscillationScaled j (cube x j)
      (fun y ↦ w 0 ω y - w 1 ω y))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q)) := by
  obtain ⟨D, C₀, δ, hD, hC₀, hδ, hδ', H⟩ := e_local_fresh_sum
  obtain ⟨δ₁, hδ₁, H₁⟩ := Maximal.order_small_bounds 1 zero_lt_one
  refine ⟨4 * D, C₀, min δ δ₁, by positivity, hC₀, lt_min hδ hδ₁,
    (min_le_left _ _).trans hδ', ?_⟩
  intro γ hγ hγ₀ p hp hrange M hs hr L q t hq hqt ht ζ hζ hmass hmoment x j hj hshort z m
    hm hx η hη ξ hξ hslope w
  have hC₀' := (le_max_left 256 (3 * (J : ℝ))).trans hC₀
  have hsmall := inv_anti₀ (by norm_num : (0 : ℝ) < 256) hC₀'
  have hγmax : γ ≤ 1 / 4 :=
    ((hγ₀.trans (min_le_left _ _)).trans (hδ'.trans hsmall)).trans (by norm_num)
  obtain ⟨hdec, hh⟩ := shellB_geometric_decay hγ hγmax hp
    (hrange.trans (hsmall.trans (by norm_num))) δ₁ H₁ (hγ₀.trans (min_le_right _ _))
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hge : (blockLength γ : ℝ) ≤ ((j - L : ℤ) : ℝ) / J := by
    rw [le_div_iff₀ hJpos, mul_comm, ← Int.cast_natCast, ← Int.cast_mul]
    exact_mod_cast hj
  have hdecay : (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / (J : ℝ)) ≤ Real.sqrt γ := by
    calc
      _ ≤ (3 : ℝ) ^ (-(blockLength γ : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [neg_div]; linarith)
      _ = (3 : ℝ) ^ (-blockLength γ) := by rw [← Real.rpow_intCast, Int.cast_neg]
      _ ≤ _ := hdec
  let Y (a : Fin 2) := fun ω ↦ ENNReal.ofReal (oscillationScaled j (cube x j) (w a ω))
  have hY (a : Fin 2) := H γ hγ (hγ₀.trans (min_le_left _ _)) p hp hrange M hs hr
    L q t hq hqt ht ζ hζ hmass hmoment (z a) x (m a) j (hm a).1 (hm a).2 hshort
      (hx a) (η a) (hη a) ξ hξ (hslope a)
  have hζae := aemeasurable_lowerShell_weight M L hζ
  have hsub (a : Fin 2) : cube x j ⊆ cube (z a) (m a) := by
    rcases hx a with h | ⟨hxa, hja⟩
    · exact cube_subset_of_mem_inner_two h.1 h.2.2
    · rw [hxa, hja]
  have : IsFiniteMeasure (volume.restrict (cube x j)) :=
    isFiniteMeasure_restrict.2 ((Model.cube_isDomain x j).2.1.measure_lt_top).ne
  have hL2 (a : Fin 2) (ω : ℤ → ShellField d) :
      MemLp (w a ω) 2 (volume.restrict (cube x j)) :=
    (shellComparisonRemainder_memLp M (z a) (m a) (m a - L).toNat ω (η a ω) ξ).mono_measure
      (Measure.restrict_mono_set _ (hsub a))
  have hpoint ω : ENNReal.ofReal (oscillationScaled j (cube x j) (fun y ↦ w 0 ω y - w 1 ω y)) ≤
      Y 0 ω + Y 1 ω := by
    rw [← ENNReal.ofReal_add (oscillationScaled_nonneg _ _ _) (oscillationScaled_nonneg _ _ _)]
    exact ENNReal.ofReal_le_ofReal (shellB_oscillation_sub_le j (hL2 0 ω) (hL2 1 ω))
  let err := (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q)
  have hlead : Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / (J : ℝ)) ≤ err := by
    calc
      _ ≤ Real.sqrt (t * γ) * Real.sqrt γ :=
        mul_le_mul_of_nonneg_left hdecay (Real.sqrt_nonneg _)
      _ = γ * Real.sqrt t := by
        rw [Real.sqrt_mul (by linarith : 0 ≤ t), mul_assoc, Real.mul_self_sqrt hγ.le, mul_comm]
      _ ≤ err := by
        dsimp only [err]
        rw [mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by linarith) hq)) hγ.le)
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hh))
  have hbound (a : Fin 2) : (∫⁻ ω, ζ ω * Y a ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (2 * D * err) := by
    refine (hY a).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h₁ : D * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / (J : ℝ)) ≤ D * err := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlead hD.le
    have h₂ : D * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q) = D * err := by
      simp only [err, mul_assoc]
    rw [h₂, two_mul, add_mul]
    exact add_le_add h₁ le_rfl
  refine (shellB_weighted_minkowski hζae (hY 0).1 (hY 1).1 hpoint hq).trans ?_
  refine (add_le_add (hbound 0) (hbound 1)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [err]
  ring

end AZCondensed.Local
