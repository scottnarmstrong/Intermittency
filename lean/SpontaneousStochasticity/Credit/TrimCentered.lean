module

public import SpontaneousStochasticity.Interfaces.Exitlimit
import SpontaneousStochasticity.Exitlimit.Centered
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Centered exit bounds on a supplied inviscid family -/

public section

namespace SpontaneousStochasticity.Exitlimit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Exitlimit
open scoped ENNReal NNReal Topology

private theorem dyadic_tendsto_zero :
    Tendsto (fun l : ℕ+ => (Cellprob.cellDyadicViscosity l.val).1) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
      tendsto_PNat_val_atTop_atTop)

private theorem isOpen_centered_displacement {d : ℕ} (x : Vec d) (r : ℝ) (t : ℝ≥0) :
    IsOpen {w : ContinuousPath (Vec d) | ∃ s : ℝ≥0, s ≤ t ∧ r < euclideanNorm (w s - x)} := by
  have hn : Continuous (euclideanNorm : Vec d → ℝ) := by
    rw [show (euclideanNorm : Vec d → ℝ) =
      fun v => ‖(HilbertVec.continuousLinearEquivVec d).symm v‖ from
        funext euclideanNorm_eq_norm_ofVec]
    exact (HilbertVec.continuousLinearEquivVec d).symm.continuous.norm
  rw [show {w : ContinuousPath (Vec d) | ∃ s : ℝ≥0, s ≤ t ∧ r < euclideanNorm (w s - x)} =
      ⋃ s : Iic t, {w | r < euclideanNorm (w s.val - x)} by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨s, hs, hw⟩ => ⟨⟨s, hs⟩, hw⟩, fun ⟨s, hw⟩ => ⟨s, s.2, hw⟩⟩]
  exact isOpen_iUnion fun s =>
    isOpen_lt continuous_const (hn.comp ((ContinuousPath.continuous_eval s.val).sub continuous_const))

private theorem tendsto_centered_viscous_laws {d : ℕ} {gamma : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    {A : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P viscous A hAreg L) (j : A) (x : Vec d) :
    Tendsto (fun l : ℕ+ => viscous ⟨j.1, hAreg j.2⟩ (Cellprob.cellDyadicViscosity l.val) x)
      atTop (𝓝 (L j x)) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  have hDist : Tendsto (fun l : ℕ+ => LevyProkhorov.ofMeasure
      (viscous ⟨j.1, hAreg j.2⟩ (Cellprob.cellDyadicViscosity l.val) x))
      atTop (𝓝 (LevyProkhorov.ofMeasure (L j x))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hL.2.2.2 j {x} isCompact_singleton ε hε
    filter_upwards [dyadic_tendsto_zero.eventually_lt_const hδ] with l hl
    exact h (Cellprob.cellDyadicViscosity l.val) hl x (mem_singleton x)
  exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hDist

/-- Centered exit bounds on the carrier of a supplied inviscid limit family. -/
theorem tailsIiiStmt_holds : tailsIiiStmt := by
  intro d hd cstar hcstar
  refine ⟨⟨1 / 32, by norm_num, le_rfl⟩, ?_⟩
  intro gamma hgamma P hP hg viscous hvisc A hAreg L hL delta Creg C0 ep c hc S D hD hAD j m t ht b hb x hx
    negative j'
  have hf := frequently_centered_dyadic_exit hd hg hD (hAD j.2) (hAreg j.2) m ht hb
  obtain ⟨ls, hls, hl⟩ := exists_seq_forall_of_frequently hf
  let G : Set (ContinuousPath (Vec d)) :=
    {w | ∃ s : ℝ≥0, s ≤ t ∧ Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - x)}
  let Q : ℕ → PathLaw d :=
    fun n => viscous ⟨j'.1, hAreg j'.2⟩ (Cellprob.cellDyadicViscosity (ls n).val) x
  have hQ : Tendsto Q atTop (𝓝 (L j' x)) :=
    (tendsto_centered_viscous_laws hL j' x).comp hls
  have hbound (n : ℕ) : (Q n).toMeasure G ≤ ENNReal.ofReal (Real.exp (-c * b)) := by
    have he := Viscous.isViscousPathFamily_unique hd (hvisc ⟨j'.1, hAreg j'.2⟩ _)
      (Viscous.livePathLawFor_isViscousPathFamily hd hg ⟨j'.1, hAreg j'.2⟩
        (Cellprob.cellDyadicViscosity (ls n).val))
    change (viscous ⟨j'.1, hAreg j'.2⟩ (Cellprob.cellDyadicViscosity (ls n).val) x).toMeasure G ≤ _
    rw [he]
    cases negative
    · exact ((hl n).2.2 false x hx).2
    · exact ((hl n).2.2 true x hx).2
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ
    (isOpen_centered_displacement x _ t)).trans ?_
  simpa only [liminf_const] using
    (liminf_le_liminf (Eventually.of_forall hbound) :
      liminf (fun n => (Q n).toMeasure G) atTop ≤
        liminf (fun _ : ℕ => ENNReal.ofReal (Real.exp (-c * b))) atTop)

end SpontaneousStochasticity.Exitlimit
