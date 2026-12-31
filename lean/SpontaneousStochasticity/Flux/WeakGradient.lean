module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Homogenization.Sobolev.L2Ambient
import Homogenization.Sobolev.PotentialSolenoidalL2
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Weak convergence of rescaled gradients

The uniform Hilbert-space bound extends the convergence of the continuous
test pairings to every square-integrable test.
-/

public section

namespace SpontaneousStochasticity.Flux

open Filter Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ}

local notation "Q₀" => openCube (0 : Vec d) 1

private theorem exists_flux_continuous_approx (v : HilbertVectorL2 Q₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : Vec d → Vec d) (hg : MemVectorL2 Q₀ g), Continuous g ∧ HasCompactSupport g ∧
      ‖v - toHilbertVectorL2OfVecField hg‖ ≤ δ := by
  let μ := volumeMeasureOn Q₀
  let : μ.Regular := Measure.Regular.restrict_of_measure_ne_top (by
    rw [Classical.volume_openCube_side _ zero_lt_one]
    exact ENNReal.ofReal_ne_top)
  obtain ⟨g, hgc, hdist, hcont, hmem⟩ :=
    (Lp.memLp v).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (ε := ENNReal.ofReal δ) (by exact (ENNReal.ofReal_pos.mpr hδ).ne')
  let T := HilbertVec.continuousLinearEquivVec d
  let g' : Vec d → Vec d := T ∘ g
  have hg' : MemVectorL2 Q₀ g' := T.toContinuousLinearMap.comp_memLp' hmem
  have hback : hilbertifyVecField g' = g := by
    funext x
    exact T.symm_apply_apply (g x)
  have heq : toHilbertVectorL2OfVecField hg' = hmem.toLp g := by
    apply Lp.ext
    filter_upwards [coeFn_toHilbertVectorL2OfVecField hg', MemLp.coeFn_toLp hmem] with x hx hy
    rw [hx, hy, hback]
  refine ⟨g', hg', T.continuous.comp hcont, hgc.comp_left T.map_zero, ?_⟩
  rw [heq, ← dist_eq_norm]
  have h : edist v (hmem.toLp g) ≤ ENNReal.ofReal δ := by
    simpa only [← Lp.edist_toLp_toLp _ _ (Lp.memLp v) hmem, Lp.toLp_coeFn] using hdist
  exact (edist_le_ofReal hδ.le).mp h

/-- An eventually (L²)-bounded family with vanishing continuous weighted
averages for each component converges weakly to zero in vector (L²). -/
theorem tendsto_flux_weakGradient {G : ℝ → Vec d → Vec d}
    (hG : ∀ R, MemVectorL2 Q₀ (G R)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᶠ R in atTop, ‖toHilbertVectorL2OfVecField (hG R)‖ ≤ M)
    (hw : ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
      Tendsto (fun R => ∫ x in Q₀, χ x • G R x) atTop (nhds 0)) :
    ∀ L : HilbertVectorL2 Q₀ →L[ℝ] ℝ,
      Tendsto (fun R => L (toHilbertVectorL2OfVecField (hG R))) atTop (nhds 0) := by
  intro L
  let : IsFiniteMeasure (volumeMeasureOn Q₀) :=
    ⟨by
      change volume.restrict Q₀ Set.univ < ∞
      rw [Measure.restrict_apply_univ, Classical.volume_openCube_side _ zero_lt_one]
      exact ENNReal.ofReal_lt_top⟩
  let v := (InnerProductSpace.toDual ℝ (HilbertVectorL2 Q₀)).symm L
  have hL (w : HilbertVectorL2 Q₀) : L w = inner ℝ w v := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply.symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : 0 < ε / (2 * (M + 1)) := by positivity
  obtain ⟨g, hg, hgc, hgs, hvg⟩ := exists_flux_continuous_approx v hd
  let w := toHilbertVectorL2OfVecField hg
  have htest (i : Fin d) : Tendsto (fun R => ∫ x in Q₀, g x i * G R x i) atTop (nhds 0) := by
    let P : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hc := (P.continuous.tendsto 0).comp
      (hw (fun x => g x i) (P.continuous.comp hgc) (hgs.comp_left P.map_zero))
    rw [map_zero] at hc
    apply hc.congr
    intro R
    exact (P.integral_comp_comm (by
      have hχ : MemLp (fun x => g x i) ∞ (volumeMeasureOn Q₀) :=
        (P.continuous.comp hgc).memLp_top_of_hasCompactSupport (hgs.comp_left P.map_zero) _
      exact (hχ.smul (r := 2) (hG R)).integrable (by norm_num))).symm
  have hp : Tendsto (fun R => inner ℝ (toHilbertVectorL2OfVecField (hG R)) w) atTop (nhds 0) := by
    have hsum := tendsto_finsetSum Finset.univ (fun i _ => htest i)
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr fun R => ?_
    rw [inner_toHilbertVectorL2OfVecField_eq_integral, ← integral_finsetSum]
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => Finset.sum_congr rfl fun i _ => mul_comm _ _
    · intro i _
      let P : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
      exact (P.comp_memLp' hg).integrable_mul (P.comp_memLp' (hG R))
  have hs := (Metric.tendsto_nhds.mp hp) (ε / 2) (by positivity)
  filter_upwards [hb, hs] with R hR hsmall
  rw [hL, Real.dist_eq, sub_zero]
  have he : |inner ℝ (toHilbertVectorL2OfVecField (hG R)) (v - w)| ≤ ε / 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul hR hvg (norm_nonneg _) hM).trans ?_
    calc
      M * (ε / (2 * (M + 1))) ≤ (M + 1) * (ε / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
  rw [Real.dist_eq, sub_zero] at hsmall
  calc
    |inner ℝ (toHilbertVectorL2OfVecField (hG R)) v| ≤
        |inner ℝ (toHilbertVectorL2OfVecField (hG R)) (v - w)| +
        |inner ℝ (toHilbertVectorL2OfVecField (hG R)) w| := by
      convert abs_add_le (inner ℝ (toHilbertVectorL2OfVecField (hG R)) (v - w))
        (inner ℝ (toHilbertVectorL2OfVecField (hG R)) w) using 1
      rw [← inner_add_right, sub_add_cancel]
    _ < ε := by linarith only [he, hsmall]

end SpontaneousStochasticity.Flux
