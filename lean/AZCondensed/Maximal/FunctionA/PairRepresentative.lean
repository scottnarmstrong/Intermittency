module

public import AZCondensed.Frozen.Defs.maximalAverage
import AZCondensed.Frozen.neZero_of_model
import AZCondensed.Model.Measurability.PointValues
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section5.Support.SolutionScaling
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # The interior representative of a normalized solution pair -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem child_holder_finite_hilbert {U : Set (Vec d)} (hU : IsOpen U)
    (g : VectorL2 U) (hg : holderHalfSeminorm U g < ⊤)
    (G : HilbertVectorL2 U)
    (hG : (G : Vec d → HilbertVec d) =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (g x)) :
    Model.holderHalfSeminorm G < ⊤ := by
  obtain ⟨f, hf⟩ := iInf_lt_iff.mp hg
  obtain ⟨hfg, hfin⟩ := iInf_lt_iff.mp hf
  let S : ℝ≥0∞ := ⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y,
    ENNReal.ofReal (vecNorm (f x - f y) / vecNorm (x - y) ^ (1 / 2 : ℝ))
  have hs : S < ⊤ := hfin
  refine ((Model.holderHalfSeminorm_le_iff hU G S.toNNReal).2 ⟨fun x ↦ HilbertVec.ofVec (f x),
    (hfg.fun_comp HilbertVec.ofVec).trans hG.symm, ?_⟩).trans_lt ENNReal.coe_lt_top
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  have hn : vecNorm (f x - f y) = ‖HilbertVec.ofVec (f x) - HilbertVec.ofVec (f y)‖ := by
    rw [← HilbertVec.ofVecL_apply, ← HilbertVec.ofVecL_apply, ← map_sub, HilbertVec.ofVecL_apply]
    apply (sq_eq_sq₀ (vecNorm_nonneg _) (norm_nonneg _)).mp
    rw [vecNorm_sq_eq_vecNormSq, HilbertVec.norm_sq_ofVec]
    rfl
  have hpos : 0 < Real.sqrt (vecNorm (x - y)) :=
    Real.sqrt_pos.2 (norm_pos_iff.mpr (fun he ↦ hxy (sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp he))))
  have hb : ENNReal.ofReal (vecNorm (f x - f y) / vecNorm (x - y) ^ (1 / 2 : ℝ)) ≤ S :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  have hb' := ENNReal.toReal_mono hs.ne hb
  rw [ENNReal.toReal_ofReal (div_nonneg (vecNorm_nonneg _) (Real.rpow_nonneg (vecNorm_nonneg _) _)),
    ← Real.sqrt_eq_rpow, hn] at hb'
  exact (div_le_iff₀ hpos).1 hb'

/-- The canonical point values of a normalized cutoff solution give its
interior continuous representative. -/
theorem child_normalized_pair_representative (M : ABKModel d) (z : Vec d) (i : ℤ)
    (ω : Cutoff.CutoffSample d) (u : H1Function (cube z i)) (g : VectorL2 (cube z i))
    (h : IsNormalizedPair M i (cube z i) (coeffField M.nu i ω.1) u g) :
    ContinuousOn (shrinkingAverageLimit u.toFun) (cube z i) ∧
      shrinkingAverageLimit u.toFun =ᵐ[volume.restrict (cube z i)] u.toFun := by
  let _ : NeZero d := neZero_of_model M
  let U := cube z i
  obtain ⟨hU, hb, hne⟩ := Model.cube_isDomain z i
  have hσ : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
  have hg : holderHalfSeminorm U g < ⊤ := by
    have hg : sizeDelta M i U g ≤ 1 := (le_add_self : sizeDelta M i U g ≤ normalizedSize M i U u g).trans h.2
    have hc : ENNReal.ofReal ((sigmaBar M i)⁻¹ * (3 : ℝ) ^ ((i : ℝ) / 2)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    by_contra! htop
    rw [sizeDelta, top_unique htop, ENNReal.mul_top hc] at hg
    exact (not_le_of_gt ENNReal.one_lt_top) hg
  let f (x : Vec d) := HilbertVec.ofVec (g x)
  have hf : MemLp f 2 (volume.restrict U) := (HilbertVec.ofVecL d).comp_memLp' (Lp.memLp g)
  let G := hf.toLp f
  have hG : (G : Vec d → HilbertVec d) =ᵐ[volume.restrict U] f := hf.coeFn_toLp
  have hG' : (fun x ↦ (G x).toVec) =ᵐ[volume.restrict U] g :=
    hG.mono fun x hx ↦ by
      change (G x).toVec = g x
      rw [hx]
  let a := (coeffField M.nu i ω.1 : CoeffField d)
  have ha (x : Vec d) : a x = Cutoff.coefficientCutoff M.nu i ω x := by
    classical
    unfold a coeffField
    rw [dite_eq_left ω.2]
  have hsym (x : Vec d) : symmPart (a x) = M.nu • (1 : Mat d) :=
    (congrArg symmPart (ha x)).trans (Cutoff.symmPart_coefficientCutoff M.nu i ω x)
  have hcont : Continuous a := by
    rw [show a = (fun x ↦ Cutoff.coefficientCutoff M.nu i ω x) from funext ha]
    refine continuous_matrix fun l k ↦ ?_
    simp only [Cutoff.coefficientCutoff_apply, Matrix.add_apply]
    exact continuous_const.add (Cutoff.continuous_cutoff_entry i ω l k)
  have hw : IsMatrixDivFormWeakSolutionZerothOrderOn a U u 0 (fun x ↦ (G x).toVec) := by
    have hweak := (isDivFormWeakSolutionOn_congr_ae hG'.symm).1 h.1
    intro φ
    simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] using hweak φ
  obtain ⟨v, _, hrep⟩ := Model.exists_measurable_continuousRepresentative M.shellPrefix.dimension
    (Measure.dirac ()) hU hb hne M.nu_pos (fun _ : Unit ↦ a) (fun _ ↦ u) (fun _ ↦ G)
    stronglyMeasurable_const (ae_of_all _ fun _ ↦ ⟨hsym, hcont.continuousOn⟩)
    (ae_of_all _ fun _ ↦ child_holder_finite_hilbert hU g hg G hG) (ae_of_all _ fun _ ↦ hw)
  rw [ae_dirac_eq] at hrep
  obtain ⟨hvc, hva, _⟩ := Filter.eventually_pure.1 hrep
  have he : Set.EqOn (shrinkingAverageLimit u.toFun) (v ()) U := by
    intro x hx
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.1 hU x hx
    have hball : euclideanBall x s ⊆ U := fun _ h ↦ hsub (euclideanBall_subset_metricBall hs h)
    exact shrinkingAverageLimit_eq_of_local hs (hvc.mono hball)
      (ae_restrict_of_ae_restrict_of_subset hball hva)
  refine ⟨hvc.congr he, ?_⟩
  filter_upwards [hva, ae_restrict_mem hU.measurableSet] with x hx hxU
  exact (he hxU).trans hx

end AZCondensed.Maximal
