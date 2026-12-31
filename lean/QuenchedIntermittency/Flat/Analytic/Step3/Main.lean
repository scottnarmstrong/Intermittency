module

public import QuenchedIntermittency.Flat.Analytic.Step1.Operator
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Inviscid.PreA.Parameters
import QuenchedIntermittency.Flat.Analytic.Step3.Energy
import QuenchedIntermittency.Flat.Analytic.Step3.Equation
import QuenchedIntermittency.Flat.Analytic.Step3.Gauge
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import IntermittentField.Second.Frac.Energy
import AnomalousScaling.Prelim.Perturb.SmoothGauge
import IntermittentField.Inviscid.Bridge.Diffusivity
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Proposition 9.2, Step 3: the limit perturbation has trivial fixed points

With the forcing of the perturbed equation tending to zero, the uniform coarse
ellipticity bound gives convergence to zero in `L²(D)`. The strong operator limit
gives the same limit as the continuous representative of the fixed point. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_eq_toReal_eLpNorm_div)
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

private theorem qiflatS3_eq_zero_of_l2_decay
    {v : ℕ → qiLittleHolder d} {z : qiLittleHolder d}
    (ht : Tendsto v atTop (𝓝 z))
    (hdecay : Tendsto (fun k ↦ normalizedL2On (cube (0 : Vec d) 0)
      (fun x ↦ v k (qiflatS1_clamp x))) atTop (𝓝 0)) : z = 0 := by
  let D := cube (0 : Vec d) 0
  let μ := volume.restrict D
  have hμ : μ Set.univ = 1 := (Measure.restrict_apply_univ _).trans IntermittentField.sofrac_volume_cube
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
  let f (u : qiLittleHolder d) (x : Vec d) := u (qiflatS1_clamp x)
  have hc (u : qiLittleHolder d) : Continuous (f u) :=
    (qiholder_toBCF u.1).continuous.comp qiflatS1_continuous_clamp
  have hb (u : qiLittleHolder d) (x : Vec d) : ‖f u x‖ ≤ ‖u‖ :=
    (Real.norm_eq_abs _).trans_le (qiholder_abs_le u.1 _)
  have hm (u : qiLittleHolder d) : MemLp (f u) 2 μ :=
    MemLp.of_bound (hc u).aestronglyMeasurable ‖u‖ (.of_forall (hb u))
  let J (u : qiLittleHolder d) : Lp ℝ 2 μ := (hm u).toLp (f u)
  have hJ (u : qiLittleHolder d) : ‖J u‖ ≤ ‖u‖ := by
    have H := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (hc u).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb u) : ∀ᵐ x ∂μ, ‖f u x‖ ≤ ‖u‖)
    rw [hμ, ENNReal.one_rpow, one_mul] at H
    change ‖(hm u).toLp (f u)‖ ≤ _
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) H
  have hJsub (u w : qiLittleHolder d) : J u - J w = J (u - w) :=
    ((hm u).toLp_sub (hm w)).symm
  have hjl : LipschitzWith 1 J := lipschitzWith_iff_dist_le_mul.2 fun u w ↦ by
    rw [dist_eq_norm, dist_eq_norm, hJsub, NNReal.coe_one, one_mul]
    exact hJ (u - w)
  have hjc := hjl.continuous
  have hlim : Tendsto (fun k ↦ ‖J (v k)‖) atTop (𝓝 ‖J z‖) :=
    ((hjc.tendsto z).comp ht).norm
  have he (u : qiLittleHolder d) : ‖J u‖ = normalizedL2On D (f u) := by
    change ‖(hm u).toLp (f u)‖ = normalizedL2On (cube (0 : Vec d) 0) (f u)
    rw [Lp.norm_toLp, normalizedL2On_eq_toReal_eLpNorm_div (hm u)]
    change _ = _ / Real.sqrt ((volume (cube (0 : Vec d) 0)).toReal)
    simp only [IntermittentField.sofrac_volume_cube, ENNReal.toReal_one, Real.sqrt_one, div_one]
    rfl
  have hzero : Tendsto (fun k ↦ ‖J (v k)‖) atTop (𝓝 0) := by
    simpa only [he] using hdecay
  have hz : J z = 0 := norm_eq_zero.mp (tendsto_nhds_unique hlim hzero)
  have hzae : f z =ᵐ[μ] 0 := by
    have h := (hm z).coeFn_toLp
    change ⇑(J z) =ᵐ[μ] f z at h
    rw [hz] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 μ)
  have hpoint := qiflatS1_eqOn_closure (hc z).continuousOn continuousOn_const hzae
  apply qiflatA_ext
  intro x
  have hmem : (x : Vec d) ∈ closure D := by
    change (x : Vec d) ∈ closure (cube (0 : Vec d) 0)
    rw [qiflatS1_closure_cube]
    exact x.2
  have heval := hpoint hmem
  have hx : qiflatS1_clamp (x : Vec d) = x := Subtype.ext (qiflatS1_clamp_of_mem x.2)
  change z (qiflatS1_clamp (x : Vec d)) = 0 at heval
  change z x = 0
  simpa only [hx] using heval

/-- **Step 3 of Proposition 9.2.** On a sequence of positive viscosities with bounded `R_ν`,
if the Step 1 solution operators converge strongly to `R₀`, then `T₀(h)` has no nonzero
fixed point for any `h ∈ 𝓑`. The positive diffusivity lower bound is supplied by *The intermittent
field*. -/
theorem qiflatS3_no_fixed_point (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (ω : ℤ → ShellField d) (ν : ℕ → {v : ℝ // 0 < v}) (lam C θ : ℝ),
      (∀ k, ivpre_R M (ν k) ω ≤ lam) →
      let a := fun k ↦ coeffField (ν k).1 0 ω
      let ha := fun k ↦ coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1
      ∀ (R : ℕ → (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d)
        (R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d),
        (∀ k g, ∃ v, QIS1Rep (a k) (ha k) C θ g v ∧ ∀ x : qiholder_Dbar d, R k g x = v x) →
        (∀ g, Tendsto (fun k ↦ R k g) atTop (𝓝 (R₀ g))) →
        ∀ (h : SkewC2 d) z, qiflatA_T R₀ h z = z → z = 0 := by
  obtain ⟨γA, hγA, Hσ⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  obtain ⟨CE, hCE, HE⟩ := qiflatS3_exists_l2_le d
  obtain ⟨CH, hCH, HH⟩ := qiflatS3_perturbed_gauge hd
  refine ⟨γA, hγA, ?_⟩
  intro γ hγ hsmall M hM ω ν lam C θ hRν a ha R R₀ hrep hR h z hz
  obtain ⟨_, _, hσ⟩ := Hσ γ hγ hsmall M hM
  obtain ⟨H, hH, hderiv⟩ := qiflatS3_exists_unit_skew h
  let σ₀ := 1 / 2 * Real.sqrt (cstar / γ)
  have hσ₀ : 0 < σ₀ := mul_pos (by norm_num) (Real.sqrt_pos.2 (div_pos hc hγ))
  let B := 2 * lam ^ 2 / σ₀
  let B' := 6 * (1 + CH * H.gradientW1Infinity * B) ^ (1 / 3 : ℝ) * B
  have hgauge : ∀ k,
      IsUniformlyElliptic (cube (0 : Vec d) 0)
        (fun x ↦ a k x + (extendCube h.1.1 x : Mat d)) ∧
      (lowerEllipticity (1 / 8) (.finite 2) 1 0 0
        (fun x ↦ a k x + (extendCube h.1.1 x : Mat d)))⁻¹ ≤ B' := by
    intro k
    obtain ⟨hb, hL, hbound⟩ := HH h H hH (a k) (ha k)
    refine ⟨hb, hbound.trans ?_⟩
    let L := (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 (a k))⁻¹
    change 0 < L at hL
    have hbase := qiflatS3_base_gauge M (ν k) ω
    have hsig := (hσ 0 (ν k)).2.2.2.1
    have hR₁ : 0 ≤ ivpre_R M (ν k) ω := zero_le_one.trans (ivpre_one_le_R M (ν k) ω)
    have hLB : L ≤ B := (le_div_iff₀ hσ₀).2 (by
      rw [mul_comm]
      exact ((mul_le_mul_of_nonneg_right hsig hL.le).trans hbase).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁ (hRν k) 2) zero_le_two))
    have hH₀ : 0 ≤ H.gradientW1Infinity := by
      unfold Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.gradientW1Infinity
      exact ENNReal.toReal_nonneg.trans (le_max_left _ _)
    change 6 * (1 + CH * H.gradientW1Infinity * L) ^ (1 / 3 : ℝ) * L ≤ B'
    dsimp only [B']
    gcongr
  let zk k := qiflatA_T (R k) h z
  let gk k := qiflatA_mulDiv d h (z - zk k)
  have ht : Tendsto zk atTop (𝓝 z) := hz ▸ qiflatA_tendsto_T hR h z
  have hgk : Tendsto gk atTop (𝓝 0) := by
    have hh := (continuous_const.sub continuous_id : Continuous (fun w : qiLittleHolder d ↦ z - w))
    have hsub : Tendsto (fun k ↦ z - zk k) atTop (𝓝 (z - z)) := (hh.tendsto z).comp ht
    rw [sub_self] at hsub
    have H : Tendsto gk atTop (𝓝 (qiflatA_mulDiv d h 0)) :=
      ((qiflatA_mulDiv d h).continuous.tendsto (0 : qiLittleHolder d)).comp hsub
    rwa [map_zero] at H
  have hdecay : Tendsto (fun k ↦ normalizedL2On (cube (0 : Vec d) 0)
      (fun x ↦ zk k (qiflatS1_clamp x))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _)
      (g := fun k ↦ CE * B' * ‖gk k‖) ?_ ?_
    · intro k
      obtain ⟨w, hw, hwEq⟩ := qiflatS3_exists_perturbed_solution (hrep k) h H hH hderiv z
      have he : normalizedL2On (cube (0 : Vec d) 0) (fun x ↦ zk k (qiflatS1_clamp x)) =
          normalizedL2On (cube (0 : Vec d) 0) w.toFun := by
        unfold normalizedL2On volumeAverage
        rw [integral_congr_ae (hw.mono fun x hx ↦ congrArg (fun r : ℝ ↦ r ^ 2) hx.symm)]
      rw [he]
      exact (HE _ (hgauge k).1 _ w hwEq).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgauge k).2 hCE.le) (norm_nonneg _))
    · simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hgk.norm
  exact qiflatS3_eq_zero_of_l2_decay ht hdecay

end QuenchedIntermittency.Flat
