module

public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import Mathlib.Topology.Algebra.Order.Field

/-! # Covariance of the weak limit laws -/

public section

namespace SpontaneousStochasticity.Event

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory Set
open Interfaces.Event Scale
open scoped Topology

private theorem event_tendsto_viscosity_mul {b : ℝ} (hb : 0 < b) :
    let F := comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))
    Tendsto (fun nu : {v : ℝ // 0 < v} => (⟨b * nu.1, mul_pos hb nu.2⟩ : {v : ℝ // 0 < v})) F F := by
  intro F
  apply tendsto_comap_iff.mpr
  change Tendsto ((fun x : ℝ => b * x) ∘ (Subtype.val : {v : ℝ // 0 < v} → ℝ)) F _
  apply tendsto_comap_iff.mp
  rw [comap_mulLeft_nhdsGT_zero hb]
  exact tendsto_comap

/-- Dilation of the viscous path laws passes to the selected laws after rescaling viscosity. -/
theorem limitCovarianceBStmt_cond : limitCovarianceBStmt := by
  intro d hd gamma a hg occ S D star hreg L hL j m x
  have hm : Shell.dilate gamma m j.1 ∈ star := by
    change j.1 ∈ Shell.dilate gamma m ⁻¹' star
    rw [limitCovarianceAStmt_cond gamma a occ S D m]
    exact j.2
  refine ⟨hm, ?_⟩
  let j' : star := ⟨Shell.dilate gamma m j.1, hm⟩
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  let y : Vec d := (3 : ℝ) ^ (-m) • x
  let s : ℝ := (3 : ℝ) ^ m
  let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (m : ℝ))
  have hs : s • y = x := by
    dsimp only [s, y]
    rw [smul_smul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num)), one_smul]
  let b : ℝ := (3 : ℝ) ^ (-gamma * (m : ℝ))
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  let rescale (nu : {v : ℝ // 0 < v}) : {v : ℝ // 0 < v} := ⟨b * nu.1, mul_pos hb nu.2⟩
  have : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hL j x)
    (continuous_affinePullbackPath 0 s t.toNNReal)
  have hscaled := (hL j' y).comp (event_tendsto_viscosity_mul hb)
  change Tendsto (fun nu => Viscous.livePathLawFor hd hg (Gauge.dilateOmegaReg m sample)
    (rescale nu) y) _ (𝓝 (L j' y)) at hscaled
  have hc (nu : {v : ℝ // 0 < v}) :
      (Viscous.livePathLawFor hd hg sample nu x).map (affinePullbackPath 0 s t.toNNReal) =
        Viscous.livePathLawFor hd hg (Gauge.dilateOmegaReg m sample) (rescale nu) y := by
    have h := Viscous.viscousPathLaw_dilate hd hg sample nu m y
    change (Viscous.livePathLawFor hd hg sample nu (s • y)).map
      (affinePullbackPath 0 s t.toNNReal) = _ at h
    rw [hs] at h
    exact h
  exact tendsto_nhds_unique hpush (hscaled.congr fun nu => (hc nu).symm)

/-- Translation of the viscous laws passes to the weak limits at the two admissible samples. -/
theorem limitCovarianceCStmt_cond : limitCovarianceCStmt := by
  intro d hd gamma a hg occ S D star hreg L hL j z hz x
  let j' : star := ⟨ShellField.translateSequence z j.1, hz⟩
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  have : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hL j (x + z))
    (continuous_affinePullbackPath z 1 1)
  have htranslated := hL j' x
  change Tendsto (fun nu => Viscous.livePathLawFor hd hg (Gauge.translateOmegaReg z sample) nu x)
    _ (𝓝 (L j' x)) at htranslated
  exact tendsto_nhds_unique hpush
    (htranslated.congr fun nu => (Viscous.viscousPathLaw_translate hd hg sample nu z x).symm)

end SpontaneousStochasticity.Event
