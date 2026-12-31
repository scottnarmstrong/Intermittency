module

public import SpontaneousStochasticity.Omit.BaseEnergy
public import SpontaneousStochasticity.Diffstat.Viscosity
import SpontaneousStochasticity.Diffstat.Continuity
import SpontaneousStochasticity.Omit.BoxAverage
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The mixed forward–adjoint pairing at the base cutoff -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Grad Diffstat Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem omission_full_inner_integral (e q : Vec d) (F H : ShellGradientL2 P) :
    ⟪stationaryFullGradient P e F, stationaryFullGradient P q H⟫_ℝ =
      ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec q + H ω⟫_ℝ ∂P.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_stationaryFullGradient_apply e F, ae_stationaryFullGradient_apply q H]
    with ω hF hH
  exact congrArg₂ (inner ℝ) hF hH

private theorem omission_orthogonal_flux_test
    (J H : ShellGradientL2 P) (q : Vec d)
    (hJ : J ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ)
    (hH : H ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    (∫ ω, ⟪J ω, HilbertVec.ofVec q + H ω⟫_ℝ ∂P.toMeasure) =
      ⟪∫ ω, J ω ∂P.toMeasure, HilbertVec.ofVec q⟫_ℝ := by
  have hI := (Lp.memLp J).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hJH : Integrable (fun ω => ⟪J ω, H ω⟫_ℝ) P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 (Lp.memLp J) (Lp.memLp H))
  have hz : (∫ ω, ⟪J ω, H ω⟫_ℝ ∂P.toMeasure) = 0 := by
    rw [← L2.inner_def]
    exact Submodule.inner_left_of_mem_orthogonal hH hJ
  simp_rw [inner_add_right]
  rw [integral_add (hI.inner_const _) hJH, hz, add_zero, real_inner_comm]
  rw [← integral_inner hI]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => real_inner_comm _ _

private theorem omission_cutoff_mixed_secant (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν₁ ν₂ : {v : ℝ // 0 < v}) (e q : Vec d)
    (he : vecNormSq e = 1) (hq : vecNormSq q = 1) :
    let κ := fun ω x => Blocks.retainedShellSum m ∅ ∅ ω x
    let hk := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hk ν₂ e
    let H := stationaryCorrection hP (stationarySkewField_neg hk) ν₁ q
    let G := fun ω => HilbertVec.ofVec e + F ω
    let Q := fun ω => HilbertVec.ofVec q + H ω
    let Φ := shellSkewFlux ν₂.1 κ G
    let Ψ := shellSkewFlux ν₁.1 (fun ω x => -κ ω x) Q
    ∀ J Jt : ShellGradientL2 P,
      (J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] Φ →
      (Jt : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] Ψ →
      J ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ →
      Jt ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ →
      ((effectiveDiffusivity P hP m ν₂ : ℝ) - (effectiveDiffusivity P hP m ν₁ : ℝ)) * vecDot e q =
        (ν₂.1 - ν₁.1) * ⟪stationaryFullGradient P e F, stationaryFullGradient P q H⟫_ℝ := by
  intro κ hk F H G Q Φ Ψ J Jt hJ hJt hJorth hJtorth
  have hF := stationaryCorrection_spec hP hk ν₂ e
  have hH := stationaryCorrection_spec hP (stationarySkewField_neg hk) ν₁ q
  have hPhi : (∫ ω, J ω ∂P.toMeasure) =
      (effectiveDiffusivity P hP m ν₂ : ℝ) • HilbertVec.ofVec e :=
    (integral_congr_ae hJ).trans (cutoff_stationary_flux_energy hP m ν₂ e he).1
  have hPsi : (∫ ω, Jt ω ∂P.toMeasure) =
      (effectiveDiffusivity P hP m ν₁ : ℝ) • HilbertVec.ofVec q :=
    (integral_congr_ae hJt).trans (cutoff_stationary_flux_energy hP m ν₁ q hq).2.1
  have hflux : (∫ ω, ⟪J ω, Q ω⟫_ℝ ∂P.toMeasure) =
      (effectiveDiffusivity P hP m ν₂ : ℝ) * vecDot e q := by
    rw [omission_orthogonal_flux_test J H q hJorth hH.1, hPhi, real_inner_smul_left,
      HilbertVec.inner_def, HilbertVec.toVec_ofVec, HilbertVec.toVec_ofVec]
  have hfluxt : (∫ ω, ⟪Jt ω, G ω⟫_ℝ ∂P.toMeasure) =
      (effectiveDiffusivity P hP m ν₁ : ℝ) * vecDot e q := by
    rw [omission_orthogonal_flux_test Jt F e hJtorth hF.1, hPsi, real_inner_smul_left,
      real_inner_comm (HilbertVec.ofVec e) (HilbertVec.ofVec q), HilbertVec.inner_def,
      HilbertVec.toVec_ofVec, HilbertVec.toVec_ofVec]
  have hG : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hQ : MemLp Q 2 P.toMeasure := (memLp_const (HilbertVec.ofVec q)).add (Lp.memLp H)
  have hi : Integrable (fun ω => ⟪J ω, Q ω⟫_ℝ) P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 (Lp.memLp J) hQ)
  have hit : Integrable (fun ω => ⟪Jt ω, G ω⟫_ℝ) P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 (Lp.memLp Jt) hG)
  rw [sub_mul, ← hflux, ← hfluxt, ← integral_sub hi hit, omission_full_inner_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hJ, hJt] with ω hω hωt
  change ⟪J ω, Q ω⟫_ℝ - ⟪Jt ω, G ω⟫_ℝ = _
  rw [hω, hωt]
  have hp (v w : HilbertVec d) :
      ⟪shellSkewOperator κ ω v, w⟫_ℝ + ⟪shellSkewOperator κ ω w, v⟫_ℝ = 0 := by
    have hz := inner_shellSkewOperator_self_eq_zero hk ω (v + w)
    change ⟪shellSkewOperator κ ω (v + w), v + w⟫_ℝ = 0 at hz
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_shellSkewOperator_self_eq_zero hk ω v, inner_shellSkewOperator_self_eq_zero hk ω w,
      zero_add, add_zero] at hz
    exact hz
  have hz := hp (G ω) (Q ω)
  have hop : shellSkewOperator (fun ω x => -κ ω x) ω = -shellSkewOperator κ ω := by
    unfold shellSkewOperator
    exact (matToHilbertOperator d).map_neg _
  change ⟪ν₂.1 • G ω + shellSkewOperator κ ω (G ω), Q ω⟫_ℝ -
    ⟪ν₁.1 • Q ω + shellSkewOperator (fun ω x => -κ ω x) ω (Q ω), G ω⟫_ℝ = _
  rw [hop, neg_apply, inner_add_left, inner_add_left, inner_neg_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm (G ω) (Q ω)]
  linarith only [hz]

/-- At the base cutoff the mixed forward–adjoint pairing is scalar, with
coefficient the viscosity derivative of the effective diffusivity. This
includes distinct basis slopes and the two orders used in
sections/05-contraction.tex:242–246. -/
theorem exists_omission_mixed_cutoff_pairing (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (m : ℤ) (ν : {v : ℝ // 0 < v}) (e q : Vec d), vecNormSq e = 1 → vecNormSq q = 1 →
        let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
        let hk := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
        let F := stationaryCorrection hP hk ν e
        let H := stationaryCorrection hP (stationarySkewField_neg hk) ν q
        (∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec q + H ω⟫_ℝ ∂P.toMeasure) =
          deriv S ν * vecDot e q := by
  obtain ⟨g, K, hg, hg₃₂, _, henergy⟩ := exists_omission_cutoff_energy d cstar hcstar
  refine ⟨g, hg, hg₃₂, ?_⟩
  intro γ hγ hsmall P hP m ν e q he hq S hk F H
  let G (t : {v : ℝ // 0 < v}) := stationaryFullGradient P e (stationaryCorrection hP hk t e)
  let W := stationaryFullGradient P q H
  let k := vecDot e q
  let U := fun t => S t * k
  let f (t : ℝ) := if ht : 0 < t then ⟪G ⟨t, ht⟩, W⟫_ℝ else 0
  have hG : Continuous G := stationaryFullGradient_viscosity_continuous hP hk e
  have hf : ContinuousOn f (Set.Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : {v : ℝ // 0 < v} => f t.1)
    have hEq : (fun t : {v : ℝ // 0 < v} => f t.1) = fun t => ⟪G t, W⟫_ℝ :=
      funext fun t => dite_eq_left t.property
    rw [hEq]
    exact hG.inner continuous_const
  have hop : HasDerivAt U ⟪G ν, W⟫_ℝ ν.1 := by
    apply hasDerivAt_iff_tendsto_slope.2
    have hc := (hf ν.1 ν.2).continuousAt (isOpen_Ioi.mem_nhds ν.2)
    have ht : Tendsto f (𝓝[≠] ν.1) (𝓝 ⟪G ν, W⟫_ℝ) := by
      simpa only [f, dite_eq_left ν.2] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ t in 𝓝[≠] ν.1, 0 < t :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ν.2)
    apply ht.congr'
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht htne
    let τ : {v : ℝ // 0 < v} := ⟨t, ht⟩
    let Fτ := stationaryCorrection hP hk τ e
    have hFτ := stationaryCorrection_spec hP hk τ e
    have hH := stationaryCorrection_spec hP (stationarySkewField_neg hk) ν q
    have hστ : 0 < (effectiveDiffusivity P hP m τ : ℝ) := (effectiveDiffusivity P hP m τ).2
    have hσν : 0 < (effectiveDiffusivity P hP m ν : ℝ) := (effectiveDiffusivity P hP m ν).2
    obtain ⟨J, hJ, hJorth⟩ := exists_omission_stationary_flux hP hk τ.1 _ τ.2 hστ e Fτ m hFτ
      (henergy γ hγ hsmall P hP τ m m le_rfl e he).1.1
    obtain ⟨Jt, hJt, hJtorth⟩ := exists_omission_stationary_flux hP (stationarySkewField_neg hk) ν.1 _
      ν.2 hσν q H m hH (henergy γ hγ hsmall P hP ν m m le_rfl q hq).2.1
    have hh := omission_cutoff_mixed_secant hP m ν τ e q he hq J Jt hJ hJt hJorth hJtorth
    change f t = slope U ν.1 t
    unfold f
    rw [dite_eq_left ht, slope_def_field]
    dsimp only [U, S]
    rw [dite_eq_left ht, dite_eq_left ν.2, ← sub_mul, hh,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr fun h => htne (Set.mem_singleton_iff.mpr h))]
  have hs := ((effectiveDiffusivity_hasDerivAt_energy hP m ν e he).1).differentiableAt.hasDerivAt
  have hh : HasDerivAt U (deriv S ν.1 * k) ν.1 := hs.mul_const k
  rw [← omission_full_inner_integral]
  exact hop.unique hh

end SpontaneousStochasticity.Omit
