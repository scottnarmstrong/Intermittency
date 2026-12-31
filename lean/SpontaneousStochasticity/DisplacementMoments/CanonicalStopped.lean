module

public import SpontaneousStochasticity.DisplacementMoments.StoppedComparison
public import SpontaneousStochasticity.Frozen.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Gauge.Cutoff
public import Algsuperdiff.Section5.Provider.StoppedMomentsDatum
import Algsuperdiff.Section5.Provider.HomogenizationCorrectorPointwise
import SpontaneousStochasticity.ABKHomogenization.CanonicalCutoff
import SpontaneousStochasticity.ABKHomogenization.Gauge
import SpontaneousStochasticity.ABKLawTransfer.Sample
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Shell.Actions

/-! # The common canonical Dirichlet error for the two stopped tests -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.Section5.Field Algsuperdiff.Section5.Provider Algsuperdiff.Section5.Support
open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory Set
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

private theorem confinement_stopped_on_fullSample {d : ℕ} (hd : 2 ≤ d) (M : ABKModel d)
    (omega : FullSample d M.gamma) (m : ℤ)
    (hg : 0 < M.gamma ∧ M.gamma ≤ (1 : ℝ) / 32)
    (hreg : omega.1.1 ∈ OmegaReg d M.gamma)
    {sigmaBarM EBm : ℝ} (hsigma : 0 < sigmaBarM) (hEB : 0 ≤ EBm)
    (hren : ∀ L : ℤ, m ≤ L →
      ∀ (u v h : H1Function (openCubeSet (originCube d m))) (g : Vec d → Vec d)
        (Kg Kh KhInf : ℝ),
        IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu L omega.1).toCoeffField
          (originCube d m) u h g →
        IsDirichletSolutionOn (fun _ : Vec d => sigmaBarM • (1 : Mat d)) (originCube d m) v h g →
        HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kg g →
        HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kh h.grad →
        (∀ x ∈ openCubeSet (originCube d m), ‖h.grad x‖ ≤ KhInf) →
        HasGradientOn (openCubeSet (originCube d m)) h.toFun h.grad →
        ∀ᵐ x ∂(volume.restrict (openCubeSet (originCube d m))),
          Real.rpow 3 (-(m : ℝ)) * |u.toFun x - v.toFun x| ≤
            EBm * (sigmaBarM⁻¹ * Real.rpow 3 ((m : ℝ) / 2) * Kg +
              (KhInf + Real.rpow 3 ((m : ℝ) / 2) * Kh)))
    {F : Vec d → PathLaw d}
    (hF : IsViscousPathFamily hg ⟨omega.1.1, hreg⟩ ⟨M.nu, M.nu_pos⟩ F)
    (e : Vec d) (he : vecDot e e = 1) (t : NNReal) :
    let r : ℝ := (3 : ℝ) ^ m
    let T := ContinuousPath.exitTimeTrunc (openCube (0 : Vec d) r) t
    |∫ w, affineObservable e (w (T w)) ∂(F 0).toMeasure| ≤ 2 * r * EBm * ‖e‖ ∧
    |(∫ w, quadraticObservable e (w (T w)) ∂(F 0).toMeasure) -
      2 * sigmaBarM * (∫ w, (T w : ℝ) ∂(F 0).toMeasure)| ≤
        10 * r ^ (2 : ℕ) * EBm * (‖e‖ * vecCoordSum e) := by
  intro r T
  have : NeZero d := ⟨by omega⟩
  let Q := cubeSetAt (0 : Vec d) m
  have hQ := isOpenBoundedConvexDomain_cubeSetAt (0 : Vec d) m
  have hne := cubeSetAt_nonempty (0 : Vec d) m
  have hQeq : Q = openCube (0 : Vec d) r := Gridholder.gridholder_cubeSetAt_eq_openCube 0 m
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨Lam, hEll⟩ := exists_isEllipticFieldOn_streamCoefficient M.nu_pos omega 0 m
  let nu : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let a := fun x => M.nu • (1 : Mat d) + anchoredStream hg ⟨omega.1.1, hreg⟩ x
  have hSolve (h : H1Function Q) (g : Vec d → Vec d) (hgl : MemVectorL2 Q g) :
      ∃ w : H10Function Q,
        IsDivFormWeakSolutionOn (streamCoefficient M.nu omega) Q (h + w.toH1Function) g ∧
        IsDivFormWeakSolutionOn a Q (h + w.toH1Function) g := by
    obtain ⟨w, hw⟩ := exists_h10_isDivFormWeakSolutionOn_add hQ hne hEll h hgl
    exact ⟨w, hw, (ABKHomogenization.anchoredStream_weakSolution_iff_abk hg omega hreg M.nu _ _).mpr hw⟩
  have hApply (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0)
      (h : H1Function Q) (hh : h.toFun = ψ) (w : H10Function Q) (b B : ℝ) (hB : 0 ≤ B)
      (hw : IsScalarForcedWeakSolution a Q (fun _ => b) (h + w.toH1Function))
      (hnear : ∀ᵐ x ∂volume.restrict Q, |(h + w.toH1Function).toFun x - ψ x| ≤ B) :
      |(∫ p, ψ (p (T p)) ∂(F 0).toMeasure) + b * (∫ p, (T p : ℝ) ∂(F 0).toMeasure)| ≤
        2 * B := by
    have H (U : Set (Vec d)) (h : H1Function U) (hh : h.toFun = ψ) (w : H10Function U)
        (hw : IsScalarForcedWeakSolution a U (fun _ => b) (h + w.toH1Function))
        (hnear : ∀ᵐ x ∂volume.restrict U, |(h + w.toH1Function).toFun x - ψ x| ≤ B)
        (hU : U = openCube (0 : Vec d) r) :
        |(∫ p, ψ (p (T p)) ∂(F 0).toMeasure) + b * (∫ p, (T p : ℝ) ∂(F 0).toMeasure)| ≤ 2 * B := by
      subst U
      have ht : MemH10 (openCube (0 : Vec d) r)
          (fun x => (h + w.toH1Function).toFun x - ψ x) := by
        refine ⟨w, ?_⟩
        funext x
        rw [H1Function.add_toFun, hh]
        exact (add_sub_cancel_left (ψ x) (w.toFun x)).symm
      exact viscous_stopped_expectation_of_uniform_dirichlet_error hd hF hr hψ hψ0 hB
        (h + w.toH1Function) ht hw hnear t
    exact H Q h hh w hw hnear hQeq
  constructor
  · obtain ⟨w, hw, hwSS⟩ := hSolve (Algsuperdiff.Section5.Provider.affineH1 0 m e) (fun _ => 0) MemLp.zero
    have hnear := ae_abs_sub_affineObservable_le_stream M omega m hren e
      ⟨w, fun _ => rfl, fun _ => rfl⟩ hw
    have hwSc : IsScalarForcedWeakSolution a Q (fun _ => 0) (Algsuperdiff.Section5.Provider.affineH1 0 m e + w.toH1Function) := by
      refine ⟨MemLp.zero, fun v => ?_⟩
      simpa only [vecDot_zero_left, integral_zero, neg_zero, zero_mul] using hwSS v
    have h := hApply (affineObservable e) ((contDiff_affineObservable ⊤ e).of_le le_top)
      (by simp only [affineObservable, vecDot_zero_right]) (Algsuperdiff.Section5.Provider.affineH1 0 m e) rfl w 0 (r * (EBm * ‖e‖))
      (by positivity) hwSc hnear
    simpa only [zero_mul, add_zero, mul_assoc] using h
  · have hForce (x : Vec d) : quadraticForcing sigmaBarM e x =
        (-(2 * sigmaBarM)) • ((vecDot e x) • e) := by
      exact mul_smul (-(2 * sigmaBarM)) (vecDot e x) e
    have hGl : MemVectorL2 Q (quadraticForcing sigmaBarM e) := by
      have heq : quadraticForcing sigmaBarM e = (-sigmaBarM) • (quadraticH1 0 m e).grad := by
        rw [quadraticH1_grad]
        funext x
        rw [hForce, Pi.smul_apply]
        change (-(2 * sigmaBarM)) • ((vecDot e x) • e) =
          (-sigmaBarM) • ((2 * vecDot e x) • e)
        rw [← mul_smul, ← mul_smul]
        congr 1
        ring
      rw [heq]
      exact (quadraticH1 0 m e).grad_memVectorL2.const_smul _
    obtain ⟨w, hw, hwSS⟩ := hSolve (quadraticH1 0 m e) _ hGl
    have hnear := ae_abs_sub_quadraticObservable_le_stream M omega m hsigma hren e
      ⟨w, fun _ => rfl, fun _ => rfl⟩ hw
    have hwSc : IsScalarForcedWeakSolution a Q (fun _ => -(2 * sigmaBarM))
        (quadraticH1 0 m e + w.toH1Function) := by
      refine ⟨memScalarL2_of_continuous_of_isBoundedDomain hQ.isOpen.measurableSet
        hQ.isBoundedDomain continuous_const, fun v => ?_⟩
      have hIBP := integral_vecDot_h10Grad_eq_neg_integral_vecFieldDiv_mul
        hQ.isOpen.measurableSet hQ.isBoundedDomain (contDiff_vecDot_smul_apply e) v
      simp only [vecFieldDiv_vecDot_smul, he, one_mul] at hIBP
      have hweak := hwSS v
      simp_rw [hForce] at hweak
      rw [integral_vecDot_smul_split, hIBP] at hweak
      rw [integral_const_mul, hweak]
      ring
    have h := hApply (quadraticObservable e) ((contDiff_quadraticObservable ⊤ e).of_le le_top)
      (by simp only [quadraticObservable, vecDot_zero_right, zero_mul]) (quadraticH1 0 m e) rfl w (-(2 * sigmaBarM))
      (r ^ (2 : ℕ) * (5 * EBm * (‖e‖ * vecCoordSum e)))
      (by have := vecCoordSum_nonneg e; positivity) hwSc hnear
    rw [neg_mul, ← sub_eq_add_neg] at h
    refine h.trans_eq ?_
    ring

/-- The canonical Theorem B error, read on the original shell space, serves
the linear and quadratic stopped tests in every direction and both signs. -/
theorem viscous_stopped_displacement_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ g0 B : ℝ, 0 < g0 ∧ g0 ≤ 1 / 32 ∧ 0 < B ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ g0 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {v : ℝ // 0 < v}) (m : ℤ),
        ∃ E : Bool → ShellSequence d → ℝ,
          (∀ s j, 0 ≤ E s j) ∧ (∀ s, Measurable (E s)) ∧
          (∀ (s : Bool) (q : ℝ), 1 ≤ q → q ≤ B⁻¹ * gamma⁻¹ * |Real.log gamma|⁻¹ →
            (∫⁻ j, ENNReal.ofReal (E s j) ^ q ∂P.toMeasure) ^ q⁻¹ ≤
              ENNReal.ofReal (B * (Real.sqrt q + Real.sqrt |Real.log gamma|) *
                Real.sqrt gamma * |Real.log gamma| ^ (3 : ℕ))) ∧
          ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d gamma,
            ∀ (s : Bool) (F : Vec d → PathLaw d),
              IsViscousPathFamily hg (if s then Gauge.negateOmegaReg ⟨j, hj⟩ else ⟨j, hj⟩) nu F →
              ∀ (e : Vec d), vecDot e e = 1 → ∀ t : NNReal,
                let r : ℝ := (3 : ℝ) ^ m
                let T := ContinuousPath.exitTimeTrunc (openCube (0 : Vec d) r) t
                let sigma := (effectiveDiffusivity P hP m nu : ℝ)
                |∫ w, affineObservable e (w (T w)) ∂(F 0).toMeasure| ≤ 2 * r * E s j * ‖e‖ ∧
                |(∫ w, quadraticObservable e (w (T w)) ∂(F 0).toMeasure) -
                  2 * sigma * (∫ w, (T w : ℝ) ∂(F 0).toMeasure)| ≤
                    10 * r ^ (2 : ℕ) * E s j * (‖e‖ * vecCoordSum e) := by
  obtain ⟨g, B, hg, hB, hcut⟩ := ABKHomogenization.abk_canonicalCutoff_comparison d cstar hcstar
  refine ⟨min g (1 / 32), B, lt_min hg (by norm_num), min_le_right _ _, hB, ?_⟩
  intro gamma hgamma hsmall P hP nu m
  let M := cutoffABKModel P hP nu
  obtain ⟨EB, hEB0, hEBm, hEBmom, hEBae⟩ :=
    hcut M (cutoffABKModel_cstar P hP nu) (hsmall.trans (min_le_left _ _)) m
  let val : FullSample d M.gamma → ShellSequence d := fun ω => ω.1.1
  let Epos := Function.extend val (fun ω => EB ω.1) (fun _ => 0)
  have he : MeasurableEmbedding val := ABKLawTransfer.abkFullSample_measurableEmbedding
  have hmap : Measure.map val (fullSampleLaw M).toMeasure = P.toMeasure :=
    ABKLawTransfer.abkFullSample_map M
  have heval (ω : FullSample d M.gamma) : Epos (val ω) = EB ω.1 :=
    he.injective.extend_apply _ _ _
  have hE0 (j : ShellSequence d) : 0 ≤ Epos j := by
    by_cases hj : ∃ ω, val ω = j
    · obtain ⟨ω, rfl⟩ := hj
      rw [heval]
      exact hEB0 _
    · exact le_of_eq (Function.extend_apply' (fun ω : FullSample d M.gamma => EB ω.1)
        (fun _ => (0 : ℝ)) j hj).symm
  have hEm : Measurable Epos :=
    he.measurable_extend (hEBm.comp measurable_subtype_coe) measurable_const
  have hneg := Shell.measurePreserving_negate hP
  let E := fun (s : Bool) j => if s then Epos (ShellField.negateSequence j) else Epos j
  refine ⟨E, fun s j => by cases s <;> exact hE0 _, fun s => ?_, ?_, ?_⟩
  · cases s
    · exact hEm
    · exact hEm.comp hneg.measurable
  · intro s q hq hqr
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hpos : (∫⁻ j, ENNReal.ofReal (Epos j) ^ q ∂P.toMeasure) ^ q⁻¹ ≤
        ENNReal.ofReal (B * (Real.sqrt q + Real.sqrt |Real.log gamma|) *
          Real.sqrt gamma * |Real.log gamma| ^ (3 : ℕ)) := by
      rw [ENNReal.rpow_inv_le_iff hq0, ← hmap, he.lintegral_map]
      simp_rw [heval]
      have hval : MeasurableEmbedding (Subtype.val : FullSample d M.gamma → CutoffSample d) :=
        MeasurableEmbedding.subtype_coe (measurableSet_fullTailGood d M.gamma)
      rw [← hval.lintegral_map (fun j => ENNReal.ofReal (EB j) ^ q), map_fullSampleLaw_val]
      exact hEBmom q hq hqr
    cases s
    · exact hpos
    · change (∫⁻ j, ENNReal.ofReal (Epos (ShellField.negateSequence j)) ^ q ∂P.toMeasure) ^ q⁻¹ ≤ _
      rw [hneg.lintegral_comp (f := fun j => ENNReal.ofReal (Epos j) ^ q)
        ((ENNReal.measurable_ofReal.comp hEm).pow_const q)]
      exact hpos
  · let Pos (j : ShellSequence d) : Prop := ∃ hj : j ∈ OmegaReg d gamma,
      ∀ (F : Vec d → PathLaw d), IsViscousPathFamily hgamma ⟨j, hj⟩ nu F →
        ∀ (e : Vec d), vecDot e e = 1 → ∀ t : NNReal,
          let r : ℝ := (3 : ℝ) ^ m
          let T := ContinuousPath.exitTimeTrunc (openCube (0 : Vec d) r) t
          let sigma := (effectiveDiffusivity P hP m nu : ℝ)
          |∫ w, affineObservable e (w (T w)) ∂(F 0).toMeasure| ≤ 2 * r * Epos j * ‖e‖ ∧
          |(∫ w, quadraticObservable e (w (T w)) ∂(F 0).toMeasure) -
            2 * sigma * (∫ w, (T w : ℝ) ∂(F 0).toMeasure)| ≤
              10 * r ^ (2 : ℕ) * Epos j * (‖e‖ * vecCoordSum e)
    have hpos : ∀ᵐ j ∂P.toMeasure, Pos j := by
      have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr
        (Model.omegaReg_measure_eq_one P hP)
      rw [← hmap] at hreg ⊢
      apply he.ae_map_iff.mpr
      have hreg' := he.ae_map_iff.mp hreg
      have hcut' := ae_of_ae_map (μ := (fullSampleLaw M).toMeasure)
        measurable_subtype_coe.aemeasurable (by rw [map_fullSampleLaw_val]; exact hEBae)
      filter_upwards [hreg', hcut'] with ω hω hcutω
      refine ⟨hω, fun F hF e he t => ?_⟩
      rw [heval, effectiveDiffusivity_eq_sigmaBar P hP m nu]
      exact confinement_stopped_on_fullSample hd M ω m hgamma hω (Annealed.sigmaBar M m).2
        (hEB0 _) (fun L hL u v h g Kg Kh KhInf hu hv hKg hKh hKinf hgrad =>
          (hcutω L hL u v h g Kg Kh KhInf hu hv hKg hKh hKinf hgrad).1)
        hF e he t
    filter_upwards [hpos, hneg.quasiMeasurePreserving.ae hpos] with j hj hjneg
    obtain ⟨hreg, hplus⟩ := hj
    obtain ⟨_, hminus⟩ := hjneg
    refine ⟨hreg, fun s F hF e he t => ?_⟩
    cases s
    · exact hplus F hF e he t
    · exact hminus F hF e he t

end SpontaneousStochasticity.DisplacementMoments
