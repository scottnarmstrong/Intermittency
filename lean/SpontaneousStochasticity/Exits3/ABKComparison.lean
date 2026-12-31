module

public import SpontaneousStochasticity.Frozen.Defs.AnchoredStream
public import SpontaneousStochasticity.Frozen.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Gauge.Cutoff
public import Algsuperdiff.Section5.Provider.StoppedMomentsDatum
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section5.Provider.HomogenizationCorrector
import SpontaneousStochasticity.ABKHomogenization.CanonicalCutoff
import SpontaneousStochasticity.ABKHomogenization.Gauge
import SpontaneousStochasticity.ABKLawTransfer.Sample
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Shell.Actions

/-! # Signed affine and quadratic comparisons with one canonical error -/

public section

namespace SpontaneousStochasticity.Exits3

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder Algsuperdiff.Section5.Field
open Algsuperdiff.Section5.Provider Algsuperdiff.Section5.Support
open DivergenceFormProcess.Form Homogenization MeasureTheory Set
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

private theorem unit_direction_norms {d : ℕ} (e : Vec d) (he : vecDot e e = 1) :
    ‖e‖ ≤ 1 ∧ vecCoordSum e ≤ d := by
  have hcoord (i : Fin d) : |e i| ≤ 1 := by
    have hs : e i * e i ≤ vecDot e e := Finset.single_le_sum
      (f := fun j : Fin d => e j * e j) (fun j _ => mul_self_nonneg (e j)) (Finset.mem_univ i)
    rw [he] at hs
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, pow_two, one_pow]
    exact hs
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Real.norm_eq_abs _).trans_le (hcoord i), ?_⟩
  calc
    vecCoordSum e ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
    _ = d := by simp

private theorem dirichlet_error_for_continuous_rep {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) {u v trace : Vec d → ℝ} {D : ℝ} (htrace : Continuous trace)
    (h : ∀ᵐ x ∂volume.restrict U, |u x - trace x| ≤ D)
    (hv : ContinuousOn v U) (huv : u =ᵐ[volume.restrict U] v) :
    ∀ x ∈ U, |v x - trace x| ≤ D := by
  refine le_of_ae_le_of_continuousOn hU ?_
    (continuous_abs.comp_continuousOn (hv.sub htrace.continuousOn)) continuousOn_const
  filter_upwards [h, huv] with x hx hux
  rwa [← hux]

/-- The same error controls both Dirichlet comparisons, simultaneously in
the direction and on the common regular event across signs and integer scales.
The bounds hold almost everywhere on the Sobolev classes and pointwise on
every continuous representative. -/
theorem signed_canonical_dirichlet_error (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ g0 C : ℝ, 0 < g0 ∧ g0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ g0 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {v : ℝ // 0 < v}),
        ∃ E : Bool → ℤ → ShellSequence d → ℝ,
          (∀ s m j, 0 ≤ E s m j) ∧ (∀ s m, Measurable (E s m)) ∧
          (∀ (s : Bool) (m : ℤ) (q : ℝ), 1 ≤ q → q ≤ C⁻¹ * gamma⁻¹ * |Real.log gamma|⁻¹ →
            (∫⁻ j, ENNReal.ofReal (E s m j) ^ q ∂P.toMeasure) ^ q⁻¹ ≤
              ENNReal.ofReal (C * (Real.sqrt q + Real.sqrt |Real.log gamma|) *
                Real.sqrt gamma * |Real.log gamma| ^ (3 : ℕ))) ∧
          ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d gamma,
            ∀ (s : Bool) (m : ℤ) (e : Vec d), vecDot e e = 1 →
              let j' := if s then Gauge.negateOmegaReg ⟨j, hj⟩ else (⟨j, hj⟩ : OmegaReg d gamma)
              let U := cubeSetAt (0 : Vec d) m
              let a := fun x => nu.1 • (1 : Mat d) + anchoredStream hg j' x
              let sigma := (effectiveDiffusivity P hP m nu : ℝ)
              let r := (3 : ℝ) ^ m
              (∀ u : H1Function U, HasZeroTraceDifferenceOn U u (affineH1 0 m e) →
                IsDivFormWeakSolutionOn a U u (fun _ => 0) →
                (∀ᵐ x ∂volume.restrict U, |u.toFun x - affineObservable e x| ≤ C * r * E s m j) ∧
                (∀ v : Vec d → ℝ, ContinuousOn v U → u.toFun =ᵐ[volume.restrict U] v →
                  ∀ x ∈ U, |v x - affineObservable e x| ≤ C * r * E s m j)) ∧
              (∀ u : H1Function U, HasZeroTraceDifferenceOn U u (quadraticH1 0 m e) →
                IsDivFormWeakSolutionOn a U u (quadraticForcing sigma e) →
                (∀ᵐ x ∂volume.restrict U,
                  |u.toFun x - quadraticObservable e x| ≤ C * r ^ (2 : ℕ) * E s m j) ∧
                (∀ v : Vec d → ℝ, ContinuousOn v U → u.toFun =ᵐ[volume.restrict U] v →
                  ∀ x ∈ U, |v x - quadraticObservable e x| ≤ C * r ^ (2 : ℕ) * E s m j)) := by
  obtain ⟨g, B, hg, hB, hcut⟩ := ABKHomogenization.abk_canonicalCutoff_comparison d cstar hcstar
  let C := max B (1 + 5 * d)
  have hBC : B ≤ C := le_max_left _ _
  have hC : 0 < C := hB.trans_le hBC
  have h1C : 1 ≤ C := (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
  have hdC : 5 * (d : ℝ) ≤ C := (le_add_of_nonneg_left zero_le_one).trans (le_max_right _ _)
  refine ⟨min g (1 / 32), C, lt_min hg (by norm_num), min_le_right _ _, hC, ?_⟩
  intro gamma hgamma hsmall P hP nu
  let M := cutoffABKModel P hP nu
  choose EB hEB0 hEBm hEBmom hEBae using fun m =>
    hcut M (cutoffABKModel_cstar P hP nu) (hsmall.trans (min_le_left _ _)) m
  let val : FullSample d M.gamma → ShellSequence d := fun ω => ω.1.1
  let Epos (m : ℤ) := Function.extend val (fun ω => EB m ω.1) (fun _ => 0)
  have he : MeasurableEmbedding val := ABKLawTransfer.abkFullSample_measurableEmbedding
  have hmap : Measure.map val (fullSampleLaw M).toMeasure = P.toMeasure :=
    ABKLawTransfer.abkFullSample_map M
  have heval (m : ℤ) (ω : FullSample d M.gamma) : Epos m (val ω) = EB m ω.1 :=
    he.injective.extend_apply _ _ _
  have hE0 (m : ℤ) (j : ShellSequence d) : 0 ≤ Epos m j := by
    by_cases hj : ∃ ω, val ω = j
    · obtain ⟨ω, rfl⟩ := hj
      rw [heval]
      exact hEB0 m _
    · exact le_of_eq (Function.extend_apply' (fun ω : FullSample d M.gamma => EB m ω.1)
        (fun _ => (0 : ℝ)) j hj).symm
  have hEm (m : ℤ) : Measurable (Epos m) :=
    he.measurable_extend ((hEBm m).comp measurable_subtype_coe) measurable_const
  have hneg := Shell.measurePreserving_negate hP
  let E := fun (s : Bool) m j => if s then Epos m (ShellField.negateSequence j) else Epos m j
  refine ⟨E, fun s m j => by cases s <;> exact hE0 m _, fun s m => ?_, ?_, ?_⟩
  · cases s
    · exact hEm m
    · exact (hEm m).comp hneg.measurable
  · intro s m q hq hqr
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hqr' : q ≤ B⁻¹ * gamma⁻¹ * |Real.log gamma|⁻¹ := hqr.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (inv_anti₀ hB hBC) (inv_nonneg.mpr hgamma.1.le))
        (inv_nonneg.mpr (abs_nonneg _)))
    have hpos : (∫⁻ j, ENNReal.ofReal (Epos m j) ^ q ∂P.toMeasure) ^ q⁻¹ ≤
        ENNReal.ofReal (C * (Real.sqrt q + Real.sqrt |Real.log gamma|) *
          Real.sqrt gamma * |Real.log gamma| ^ (3 : ℕ)) := by
      rw [ENNReal.rpow_inv_le_iff hq0, ← hmap, he.lintegral_map]
      simp_rw [heval]
      have hval : MeasurableEmbedding (Subtype.val : FullSample d M.gamma → CutoffSample d) :=
        MeasurableEmbedding.subtype_coe (measurableSet_fullTailGood d M.gamma)
      rw [← hval.lintegral_map (fun j => ENNReal.ofReal (EB m j) ^ q), map_fullSampleLaw_val]
      refine (hEBmom m q hq hqr').trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq0.le)
      change B * (Real.sqrt q + Real.sqrt |Real.log gamma|) * Real.sqrt gamma *
        |Real.log gamma| ^ (3 : ℕ) ≤
          C * (Real.sqrt q + Real.sqrt |Real.log gamma|) * Real.sqrt gamma *
            |Real.log gamma| ^ (3 : ℕ)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
        (pow_nonneg (abs_nonneg _) _)
    cases s
    · exact hpos
    · change (∫⁻ j, ENNReal.ofReal (Epos m (ShellField.negateSequence j)) ^ q ∂P.toMeasure) ^ q⁻¹ ≤ _
      rw [hneg.lintegral_comp (f := fun j => ENNReal.ofReal (Epos m j) ^ q)
        ((ENNReal.measurable_ofReal.comp (hEm m)).pow_const q)]
      exact hpos
  · let Pos (j : ShellSequence d) : Prop := ∃ hj : j ∈ OmegaReg d gamma,
      ∀ (m : ℤ) (e : Vec d), vecDot e e = 1 →
        let U := cubeSetAt (0 : Vec d) m
        let a := fun x => nu.1 • (1 : Mat d) + anchoredStream hgamma ⟨j, hj⟩ x
        let sigma := (effectiveDiffusivity P hP m nu : ℝ)
        let r := (3 : ℝ) ^ m
        (∀ u : H1Function U, HasZeroTraceDifferenceOn U u (affineH1 0 m e) →
          IsDivFormWeakSolutionOn a U u (fun _ => 0) →
          (∀ᵐ x ∂volume.restrict U, |u.toFun x - affineObservable e x| ≤ C * r * Epos m j) ∧
          (∀ v : Vec d → ℝ, ContinuousOn v U → u.toFun =ᵐ[volume.restrict U] v →
            ∀ x ∈ U, |v x - affineObservable e x| ≤ C * r * Epos m j)) ∧
        (∀ u : H1Function U, HasZeroTraceDifferenceOn U u (quadraticH1 0 m e) →
          IsDivFormWeakSolutionOn a U u (quadraticForcing sigma e) →
          (∀ᵐ x ∂volume.restrict U,
            |u.toFun x - quadraticObservable e x| ≤ C * r ^ (2 : ℕ) * Epos m j) ∧
          (∀ v : Vec d → ℝ, ContinuousOn v U → u.toFun =ᵐ[volume.restrict U] v →
            ∀ x ∈ U, |v x - quadraticObservable e x| ≤ C * r ^ (2 : ℕ) * Epos m j))
    have hpos : ∀ᵐ j ∂P.toMeasure, Pos j := by
      have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr
        (Model.omegaReg_measure_eq_one P hP)
      rw [← hmap] at hreg ⊢
      apply he.ae_map_iff.mpr
      have hcut' := ae_all_iff.mpr fun m => ae_of_ae_map (μ := (fullSampleLaw M).toMeasure)
        measurable_subtype_coe.aemeasurable (by rw [map_fullSampleLaw_val]; exact hEBae m)
      filter_upwards [he.ae_map_iff.mp hreg, hcut'] with ω hω hcutω
      refine ⟨hω, fun m e hunit => ?_⟩
      dsimp only
      rw [heval, effectiveDiffusivity_eq_sigmaBar P hP m nu]
      have hren L hL u v h g Kg Kh KhInf hu hv hKg hKh hKinf hgrad :=
        (hcutω m L hL u v h g Kg Kh KhInf hu hv hKg hKh hKinf hgrad).1
      obtain ⟨heNorm, heSum⟩ := unit_direction_norms e hunit
      have hr : 0 ≤ (3 : ℝ) ^ m := by positivity
      have hE : 0 ≤ EB m ω.1 := hEB0 m _
      have hU := (isOpenBoundedConvexDomain_cubeSetAt (0 : Vec d) m).isOpen
      constructor
      · intro u ht hu
        suffices hae : ∀ᵐ x ∂volume.restrict (cubeSetAt (0 : Vec d) m),
            |u.toFun x - affineObservable e x| ≤ C * (3 : ℝ) ^ m * EB m ω.1 from
          ⟨hae, fun _ hv huv =>
            dirichlet_error_for_continuous_rep hU (continuous_affineObservable e) hae hv huv⟩
        have hweak := (ABKHomogenization.anchoredStream_weakSolution_iff_abk
          hgamma ω hω nu.1 u (fun _ => 0)).mp hu
        filter_upwards [ae_abs_sub_affineObservable_le_stream M ω m (sigmaBarM := Annealed.sigmaBar M m)
          hren e ht hweak] with x hx
        refine hx.trans ?_
        calc
          _ ≤ (3 : ℝ) ^ m * (EB m ω.1 * 1) := by gcongr
          _ ≤ C * (3 : ℝ) ^ m * EB m ω.1 := by
            rw [mul_one, ← one_mul ((3 : ℝ) ^ m * EB m ω.1), mul_assoc]
            exact mul_le_mul_of_nonneg_right h1C (mul_nonneg hr hE)
      · intro u ht hu
        suffices hae : ∀ᵐ x ∂volume.restrict (cubeSetAt (0 : Vec d) m),
            |u.toFun x - quadraticObservable e x| ≤ C * ((3 : ℝ) ^ m) ^ (2 : ℕ) * EB m ω.1 from
          ⟨hae, fun _ hv huv =>
            dirichlet_error_for_continuous_rep hU (continuous_quadraticObservable e) hae hv huv⟩
        have hweak := (ABKHomogenization.anchoredStream_weakSolution_iff_abk
          hgamma ω hω nu.1 u _).mp hu
        have hsum : 0 ≤ vecCoordSum e := vecCoordSum_nonneg e
        have hbound : 5 * (‖e‖ * vecCoordSum e) ≤ C := calc
          _ ≤ 5 * (1 * (d : ℝ)) := by gcongr
          _ ≤ C := by simpa only [one_mul] using hdC
        filter_upwards [ae_abs_sub_quadraticObservable_le_stream M ω m
          (Annealed.sigmaBar M m).2 hren e ht hweak] with x hx
        refine hx.trans ?_
        calc
          _ = (5 * (‖e‖ * vecCoordSum e)) * (((3 : ℝ) ^ m) ^ (2 : ℕ) * EB m ω.1) := by ring
          _ ≤ C * (((3 : ℝ) ^ m) ^ (2 : ℕ) * EB m ω.1) :=
            mul_le_mul_of_nonneg_right hbound (mul_nonneg (sq_nonneg _) hE)
          _ = _ := (mul_assoc _ _ _).symm
    filter_upwards [hpos, hneg.quasiMeasurePreserving.ae hpos] with j hj hjneg
    obtain ⟨hreg, hplus⟩ := hj
    obtain ⟨_, hminus⟩ := hjneg
    refine ⟨hreg, fun s m e hu => ?_⟩
    cases s
    · exact hplus m e hu
    · exact hminus m e hu

end SpontaneousStochasticity.Exits3
