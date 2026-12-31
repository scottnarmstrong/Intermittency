module

public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import AZCondensed.Model.Basic.Domains
import AZCondensed.Model.Measurability.PointValues
import Algsuperdiff.Section5.Support.SolutionScaling
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Interior point values of normalized pairs. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem localized_holder_hilbert {U : Set (Vec d)} (hU : IsOpen U)
    (g : VectorL2 U) (hg : AZCondensed.holderHalfSeminorm U g < ⊤)
    (G : HilbertVectorL2 U)
    (hG : (G : Vec d → HilbertVec d) =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (g x)) :
    Model.holderHalfSeminorm G < ⊤ := by
  unfold AZCondensed.holderHalfSeminorm at hg
  obtain ⟨f, hf⟩ := iInf_lt_iff.mp hg
  obtain ⟨hfg, hf⟩ := iInf_lt_iff.mp hf
  let S : ℝ≥0∞ := ⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y,
    ENNReal.ofReal (Book.Ch02.vecNorm (f x - f y) / Book.Ch02.vecNorm (x - y) ^ (1 / 2 : ℝ))
  have hS : S < ⊤ := hf
  refine ((Model.holderHalfSeminorm_le_iff hU G S.toNNReal).2 ⟨fun x ↦ HilbertVec.ofVec (f x),
    ?_, ?_⟩).trans_lt ENNReal.coe_lt_top
  · filter_upwards [hfg, hG] with x hx hx'
    exact (congrArg HilbertVec.ofVec hx).trans hx'.symm
  · intro x hx y hy
    by_cases hxy : x = y
    · subst y
      rw [sub_self, norm_zero]
      exact mul_nonneg S.toNNReal.coe_nonneg (Real.sqrt_nonneg _)
    have h : ENNReal.ofReal (Book.Ch02.vecNorm (f x - f y) /
        Book.Ch02.vecNorm (x - y) ^ (1 / 2 : ℝ)) ≤ S :=
      le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
    have hnorm (w : Vec d) : Book.Ch02.vecNorm w = ‖HilbertVec.ofVec w‖ := by
      apply (sq_eq_sq₀ (Book.Ch02.vecNorm_nonneg _) (norm_nonneg _)).mp
      rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, HilbertVec.norm_sq_ofVec]
      rfl
    have hn : Book.Ch02.vecNorm (f x - f y) = ‖HilbertVec.ofVec (f x) - HilbertVec.ofVec (f y)‖ := by
      rw [hnorm, ← HilbertVec.ofVecL_apply, map_sub, HilbertVec.ofVecL_apply, HilbertVec.ofVecL_apply]
    have hp : 0 < Real.sqrt (Book.Ch02.vecNorm (x - y)) := by
      rw [hnorm]
      apply Real.sqrt_pos.2 (norm_pos_iff.2 ?_)
      intro hz
      have hh := congrArg HilbertVec.toVec hz
      change (HilbertVec.ofVec (x - y)).toVec = (0 : Vec d) at hh
      rw [HilbertVec.toVec_ofVec, sub_eq_zero] at hh
      exact hxy hh
    have hr := ENNReal.toReal_mono hS.ne h
    rw [ENNReal.toReal_ofReal (div_nonneg (Book.Ch02.vecNorm_nonneg _)
      (Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _)), ← Real.sqrt_eq_rpow, hn] at hr
    exact (div_le_iff₀ hp).1 hr

/-- The canonical point values of a normalized cutoff solution give its
interior continuous representative. -/
theorem localized_normalizedPair_representative (hd : 2 ≤ d) (M : ABKModel d)
    (z : Vec d) (k L : ℤ) (ω : Cutoff.CutoffSample d)
    (u : H1Function (cube z k)) (g : VectorL2 (cube z k))
    (hpair : IsNormalizedPair M k (cube z k) (coeffField M.nu L ω.1) u g) :
    ContinuousOn (shrinkingAverageLimit u.toFun) (cube z k) ∧
      shrinkingAverageLimit u.toFun =ᵐ[volume.restrict (cube z k)] u.toFun := by
  classical
  let : NeZero d := ⟨by omega⟩
  let U := cube z k
  obtain ⟨hU, hb, hne⟩ := Model.cube_isDomain z k
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hforcing : sizeDelta M k U g < ⊤ :=
    ((le_add_self : sizeDelta M k U g ≤ normalizedSize M k U u g).trans hpair.2).trans_lt
      ENNReal.one_lt_top
  have hg : AZCondensed.holderHalfSeminorm U g < ⊤ := by
    by_contra! h
    have hpos : 0 < ENNReal.ofReal ((sigmaBar M k)⁻¹ * (3 : ℝ) ^ ((k : ℝ) / 2)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    rw [sizeDelta, top_unique h, ENNReal.mul_top hpos.ne'] at hforcing
    exact lt_irrefl _ hforcing
  let f (x : Vec d) := HilbertVec.ofVec (g x)
  have hf : MemLp f 2 (volume.restrict U) := (HilbertVec.ofVecL d).comp_memLp' (Lp.memLp g)
  let G : HilbertVectorL2 U := hf.toLp f
  have hG : (G : Vec d → HilbertVec d) =ᵐ[volume.restrict U] f := hf.coeFn_toLp
  have hGa : (fun x ↦ (G x).toVec) =ᵐ[volume.restrict U] g :=
    hG.mono fun x hx ↦ by
      change (G x).toVec = g x
      rw [hx]
  let a : CoeffField d := coeffField M.nu L ω.1
  have ha (x : Vec d) : a x = Cutoff.coefficientCutoff M.nu L ω x := by
    unfold a coeffField
    rw [dite_eq_left ω.2]
  have hsym (x : Vec d) : symmPart (a x) = M.nu • (1 : Mat d) :=
    (congrArg symmPart (ha x)).trans (Cutoff.symmPart_coefficientCutoff M.nu L ω x)
  have hcont : Continuous a := by
    simp_rw [show a = (fun x ↦ Cutoff.coefficientCutoff M.nu L ω x) from funext ha]
    refine continuous_matrix fun i j ↦ ?_
    simp only [Cutoff.coefficientCutoff_apply, Matrix.add_apply]
    exact continuous_const.add (Cutoff.continuous_cutoff_entry L ω i j)
  have hw : IsMatrixDivFormWeakSolutionZerothOrderOn a U u 0 (fun x ↦ (G x).toVec) := by
    have h := (isDivFormWeakSolutionOn_congr_ae hGa.symm).1 hpair.1
    intro φ
    simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] using h φ
  obtain ⟨v, _, hrep⟩ := Model.exists_measurable_continuousRepresentative hd (Measure.dirac ())
    hU hb hne M.nu_pos (fun _ : Unit ↦ a) (fun _ ↦ u) (fun _ ↦ G)
    stronglyMeasurable_const (ae_of_all _ fun _ ↦ ⟨hsym, hcont.continuousOn⟩)
    (ae_of_all _ fun _ ↦ localized_holder_hilbert hU g hg G hG) (ae_of_all _ fun _ ↦ hw)
  rw [ae_dirac_eq] at hrep
  obtain ⟨hvc, hva, _⟩ := Filter.eventually_pure.1 hrep
  have heq : Set.EqOn (shrinkingAverageLimit u.toFun) (v ()) U := by
    intro x hx
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.1 hU x hx
    have hball : euclideanBall x s ⊆ U := fun _ hy ↦ hsub (euclideanBall_subset_metricBall hs hy)
    exact shrinkingAverageLimit_eq_of_local hs (hvc.mono hball)
      (ae_restrict_of_ae_restrict_of_subset hball hva)
  refine ⟨hvc.congr fun x hx ↦ heq hx, ?_⟩
  filter_upwards [hva, ae_restrict_mem hU.measurableSet] with x hx hxU
  exact (heq hxU).trans hx

end AZCondensed.Local
