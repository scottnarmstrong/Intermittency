module

public import AZCondensed.Fresh.Shell.Decorrelation
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Cutoff.Symmetry
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Decorrelation of square-integrable full-shell observables -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology

namespace AZCondensed.Fresh.Sums

private theorem lpNorm_condExp_sub_tendsto_zero
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℕ m) {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (hfm : AEStronglyMeasurable[⨆ n, F n] f μ) :
    Tendsto (fun n ↦ lpNorm (μ[f | F n] - f) 2 μ) atTop (𝓝 0) := by
  have hsq : Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ)) μ := by
    simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have hunif := (hsq.uniformIntegrable_condExp F.le).1
  have hu : UnifIntegrable (fun n ↦ μ[f | F n]) 2 μ := by
    rw [unifIntegrable_iff] at hunif ⊢
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hunif (ε ^ (2 : ℝ)) (by positivity)
    refine ⟨δ, hδ, fun n s hs ↦ ?_⟩
    have hm : AEStronglyMeasurable (μ[f | F n]) (μ.restrict s) :=
      (hf.condExp (by norm_num)).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hj := Integrable.norm_condExp_rpow_le (m := F n) (by norm_num : (1 : ℝ) ≤ 2) hsq
    have hle : eLpNorm (fun ω ↦ ‖μ[f | F n] ω‖ ^ (2 : ℝ)) 1 (μ.restrict s) ≤
        eLpNorm (μ[(fun ω ↦ ‖f ω‖ ^ (2 : ℝ)) | F n]) 1 (μ.restrict s) := by
      apply eLpNorm_mono_ae_real
      · exact (hm.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
      · filter_upwards [ae_restrict_of_ae hj] with ω hω
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hω
    rw [eLpNorm_norm_rpow _ hm (by norm_num), one_mul, ENNReal.ofReal_ofNat] at hle
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 (hle.trans (hbound n s hs))
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[f | F n] ω) atTop (𝓝 (f ω)) := by
    filter_upwards [MeasureTheory.tendsto_ae_condExp (ℱ := F) (μ := μ) f,
      condExp_of_aestronglyMeasurable' (iSup_le F.le) hfm (hf.integrable (by norm_num))] with ω hω heq
    simpa only [heq] using hω
  have h := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)
    (fun n ↦ (hf.condExp (by norm_num) : MemLp (μ[f | F n]) 2 μ).aestronglyMeasurable)
    hf hu hlim
  simpa only [Function.comp_def, toReal_eLpNorm, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp h

private theorem abs_integral_mul_le_lpNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have hconj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_norm_le_Lp_mul_Lq hconj
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  have hnorm : |∫ ω, f ω * g ω ∂μ| ≤ ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      (norm_integral_le_integral_norm (μ := μ) (fun ω ↦ f ω * g ω))
  exact hnorm.trans h

variable {d : ℕ}

private theorem cube_filtration (y : Vec d) : ∃ n : ℕ, y ∈ cube 0 (n : ℤ) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually_gt_atTop (2 * ‖y‖))
  refine ⟨n, Prelim.mem_cube_iff_coord.2 fun i ↦ ?_⟩
  simp only [Pi.zero_apply, sub_zero, zpow_natCast]
  have hi : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
  linarith only [hi, hn n le_rfl]

/-- Equation (4.25). Centred square-integrable full-zero-shell observables have covariance tending
to zero at spatial infinity. Measurability in the point-evaluation sigma algebra is taken up to null
sets. -/
theorem tendsto_integral_mul_translate_zero (M : ABKModel d) (hrange : PointRangeDependence M)
    (f g : ShellField d → ℝ)
    (hf : MemLp (fun ω : ℤ → ShellField d ↦ f (ω 0)) 2 M.P.toMeasure)
    (hg : MemLp (fun ω : ℤ → ShellField d ↦ g (ω 0)) 2 M.P.toMeasure)
    (hfm : AEStronglyMeasurable[⨆ y : Vec d,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance]
      (fun ω ↦ f (ω 0)) M.P.toMeasure)
    (hgm : AEStronglyMeasurable[⨆ y : Vec d,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance]
      (fun ω ↦ g (ω 0)) M.P.toMeasure)
    (hf₀ : ∫ ω, f (ω 0) ∂M.P.toMeasure = 0)
    (hg₀ : ∫ ω, g (ω 0) ∂M.P.toMeasure = 0) :
    Tendsto (fun x : Vec d ↦ ∫ ω, f (ω 0) * g (ShellField.translateSequence x ω 0)
      ∂M.P.toMeasure) (Bornology.cobounded (Vec d)) (𝓝 0) := by
  let μ := M.P.toMeasure
  let G (U : Set (Vec d)) := ⨆ y ∈ U,
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance
  let F : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℤ → ShellField d)) := {
    seq := fun n ↦ G (cube 0 (n : ℤ))
    mono' := by
      intro n m hnm
      refine iSup₂_le fun y hy ↦ le_iSup₂_of_le y ?_ le_rfl
      refine Prelim.mem_cube_iff_coord.2 fun i ↦ (Prelim.mem_cube_iff_coord.1 hy i).trans_le ?_
      gcongr
      norm_num
    le' := fun n ↦ iSup₂_le fun y _ ↦ Measurable.comap_le
      ((ShellField.continuous_eval y).measurable.comp (measurable_pi_apply 0)) }
  have hG : (⨆ n, F n) = ⨆ y : Vec d,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance := by
    apply le_antisymm
    · exact iSup_le fun n ↦ iSup₂_le fun y _ ↦ le_iSup (fun y : Vec d ↦
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance) y
    · refine iSup_le fun y ↦ ?_
      obtain ⟨n, hn⟩ := cube_filtration y
      exact le_iSup_of_le n (le_iSup₂_of_le y hn le_rfl)
  let a := fun ω : ℤ → ShellField d ↦ f (ω 0)
  let b := fun ω : ℤ → ShellField d ↦ g (ω 0)
  let am := fun m ↦ μ[a | F m]
  let bm := fun m ↦ μ[b | F m]
  have ha (m : ℕ) : MemLp (am m) 2 μ := hf.condExp (by norm_num)
  have hb (m : ℕ) : MemLp (bm m) 2 μ := hg.condExp (by norm_num)
  have hfa := lpNorm_condExp_sub_tendsto_zero F hf (hG ▸ hfm)
  have hgb := lpNorm_condExp_sub_tendsto_zero F hg (hG ▸ hgm)
  have hlim : Tendsto (fun m ↦ lpNorm (am m - a) 2 μ * lpNorm b 2 μ +
      lpNorm a 2 μ * lpNorm (bm m - b) 2 μ) atTop (𝓝 0) := by
    simpa using (hfa.mul_const (lpNorm b 2 μ)).add (hgb.const_mul (lpNorm a 2 μ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hlim ε hε))
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop ((3 : ℝ) ^ m + Real.sqrt d)] with x hx
  have hp : MeasurePreserving (ShellField.translateSequence x) μ μ :=
    ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
  let T := ShellField.translateSequence x
  have hzero : (∫ ω, am m ω * bm m (T ω) ∂μ) = 0 :=
    (Shell.integral_condExp_mul_translate_eq_zero M hrange f g hf hg hf₀ hg₀ m x hx).2.2
  have h₁ := abs_integral_mul_le_lpNorm (hf.sub (ha m)) (hg.comp_measurePreserving hp)
  have h₂ := abs_integral_mul_le_lpNorm (ha m) ((hg.sub (hb m)).comp_measurePreserving hp)
  have hpres {v : (ℤ → ShellField d) → ℝ} (hv : MemLp v 2 μ) :
      lpNorm (v ∘ T) 2 μ = lpNorm v 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hp]
  change |∫ ω, (a - am m) ω * (b ∘ T) ω ∂μ| ≤
    lpNorm (a - am m) 2 μ * lpNorm (b ∘ T) 2 μ at h₁
  change |∫ ω, am m ω * ((b - bm m) ∘ T) ω ∂μ| ≤
    lpNorm (am m) 2 μ * lpNorm ((b - bm m) ∘ T) 2 μ at h₂
  rw [hpres hg, lpNorm_sub_comm] at h₁
  rw [hpres (hg.sub (hb m)), lpNorm_sub_comm b] at h₂
  have hab : lpNorm (am m) 2 μ ≤ lpNorm a 2 μ := hf.lpNorm_condExp_le_lpNorm (by norm_num)
  let u := fun ω ↦ (a - am m) ω * (b ∘ T) ω
  let v := fun ω ↦ am m ω * ((b - bm m) ∘ T) ω
  let w := fun ω ↦ am m ω * bm m (T ω)
  have hu : Integrable u μ := (hf.sub (ha m)).integrable_mul (hg.comp_measurePreserving hp)
  have hv : Integrable v μ := (ha m).integrable_mul ((hg.sub (hb m)).comp_measurePreserving hp)
  have hw : Integrable w μ := (ha m).integrable_mul ((hb m).comp_measurePreserving hp)
  have hdecomp : (∫ ω, a ω * b (T ω) ∂μ) = (∫ ω, u ω ∂μ) + (∫ ω, v ω ∂μ) := by
    have hsum : (fun ω ↦ a ω * b (T ω)) = (u + v) + w := by
      funext ω
      simp only [u, v, w, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
      ring
    rw [hsum]
    change (∫ ω, (u ω + v ω) + w ω ∂μ) = _
    rw [integral_add (show Integrable (fun ω ↦ u ω + v ω) μ from hu.add hv) hw, integral_add hu hv]
    change (∫ ω, u ω ∂μ) + (∫ ω, v ω ∂μ) + (∫ ω, am m ω * bm m (T ω) ∂μ) = _
    rw [hzero, add_zero]
  change dist (∫ ω, a ω * b (T ω) ∂μ) 0 < ε
  rw [Real.dist_eq, sub_zero, hdecomp]
  refine (abs_add_le ..).trans_lt ((add_le_add h₁ (h₂.trans
    (mul_le_mul_of_nonneg_right hab lpNorm_nonneg))).trans_lt ?_)
  exact lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.dist_eq, sub_zero] using hm m le_rfl)

end AZCondensed.Fresh.Sums
