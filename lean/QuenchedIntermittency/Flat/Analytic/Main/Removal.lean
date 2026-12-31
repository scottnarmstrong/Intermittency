module

public import QuenchedIntermittency.Flat.Analytic.Step1.Data
public import QuenchedIntermittency.Frozen.Defs.topShellSum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import AnomalousScaling.Frozen.Defs.cube
import IntermittentField.Second.Frac.Energy
import QuenchedIntermittency.Flat.Gram.Cube
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import IntermittentField.Inviscid.Measure.Total

/-! # The shell-removal estimate passes to the limit

In Proposition 9.2(b)(iii), the (L^2(D)) distances to the coordinate functions
converge along the subsequence given by Step 5. The volume of (D) is one.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Frozen.Assumptions Filter Topology
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

private theorem qiflatC_tendsto_coord_distance (a : Fin d)
    {w : ℕ → qiLittleHolder d} {w₀ : qiLittleHolder d} (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ w k (qiflatS1_clamp x) - x a) 2
      (volume.restrict (cube (0 : Vec d) 0))) atTop
      (𝓝 (eLpNorm (fun x ↦ w₀ (qiflatS1_clamp x) - x a) 2
      (volume.restrict (cube (0 : Vec d) 0)))) := by
  let μ := volume.restrict (cube (0 : Vec d) 0)
  have hμ : μ Set.univ = 1 := (Measure.restrict_apply_univ _).trans IntermittentField.sofrac_volume_cube
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
  let f (z : qiLittleHolder d) (x : Vec d) := z (qiflatS1_clamp x) - x a
  have hc (z : qiLittleHolder d) :
      Continuous (fun x ↦ z (qiflatS1_clamp x)) :=
    (qiholder_toBCF z.1).continuous.comp qiflatS1_continuous_clamp
  have hcoord : MemLp (fun x : Vec d ↦ x a) 2 μ := by
    simpa only [μ, IntermittentField.ivmeasA_cube_zero] using qigram_cube_memLp (0 : Vec d)
      (show (0 : ℝ) < 1 / 2 by norm_num) a
  have hf (z : qiLittleHolder d) : MemLp (f z) 2 μ :=
    (MemLp.of_bound (hc z).aestronglyMeasurable ‖z‖
      (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (qiholder_abs_le z.1 _))).sub hcoord
  have hd : Tendsto (fun k ↦ eLpNorm (f (w k) - f w₀) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun k ↦ ENNReal.ofReal ‖w k - w₀‖) ?_ (fun _ ↦ zero_le) ?_
    · have h : Tendsto (fun k ↦ ENNReal.ofReal ‖w k - w₀‖) atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_iff_norm_sub_tendsto_zero.1 hw)
      simpa only [ENNReal.ofReal_zero] using h
    · intro k
      have h := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
        ((hf (w k)).sub (hf w₀)).aestronglyMeasurable
        (show ∀ᵐ x ∂μ, ‖(f (w k) - f w₀) x‖ ≤ ‖w k - w₀‖ from .of_forall fun x ↦ by
          have he : (f (w k) - f w₀) x = (w k - w₀) (qiflatS1_clamp x) := by
            change (w k (qiflatS1_clamp x) - x a) - (w₀ (qiflatS1_clamp x) - x a) =
              w k (qiflatS1_clamp x) - w₀ (qiflatS1_clamp x)
            ring
          rw [he, Real.norm_eq_abs]
          exact qiholder_abs_le (w k - w₀).1 _)
      rwa [hμ, ENNReal.one_rpow, one_mul] at h
  have hlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k ↦ f (w k)) (fun k ↦ hf (w k))
    (f w₀) (hf w₀)).2 hd
  have h : Tendsto (fun k ↦ ENNReal.ofReal ‖(hf (w k)).toLp (f (w k))‖) atTop
      (𝓝 (ENNReal.ofReal ‖(hf w₀).toLp (f w₀)‖)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlp.norm
  have he (z : qiLittleHolder d) : ENNReal.ofReal ‖(hf z).toLp (f z)‖ = eLpNorm (f z) 2 μ := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hf z).eLpNorm_ne_top]
  simpa only [he] using h

/-- Step 6(iii). The finite-viscosity estimate at the negative top-shell sum is
preserved by convergence in the product of little Hölder spaces. -/
theorem qiflatC_removal_bound {ω : ℤ → ShellField d} {L : ℕ} {lam varsigma : ℝ}
    {w : ℕ → Fin d → qiLittleHolder d} {Φ : SkewC2 d → Fin d → qiLittleHolder d}
    (ht : ∀ a, Tendsto (fun k ↦ w k a) atTop (𝓝 (Φ (-topShellSum L ω) a)))
    (hb : ∀ k, ∑ a, eLpNorm (fun x ↦ w k a (qiflatS1_clamp x) - x a) 2
      (volume.restrict (cube (0 : Vec d) 0)) ≤ ENNReal.ofReal (lam * (3 : ℝ) ^ (-varsigma * (L : ℝ)))) :
    ∑ a, eLpNorm (fun x ↦ Φ (-topShellSum L ω) a (qiflatS1_clamp x) - x a) 2
      (volume.restrict (cube (0 : Vec d) 0)) ≤ ENNReal.ofReal (lam * (3 : ℝ) ^ (-varsigma * (L : ℝ))) :=
  le_of_tendsto (tendsto_finsetSum Finset.univ fun a _ ↦ qiflatC_tendsto_coord_distance a (ht a))
    (.of_forall hb)

end QuenchedIntermittency.Flat
