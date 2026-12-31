module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Fresh.Covariance2.LimitComparison
import AZCondensed.Fresh.Covariance2.LimitCentring
import AZCondensed.Fresh.Covariance2.LimitEquations
import AZCondensed.Fresh.Covariance2.StationaryRepresentative
import AZCondensed.Fresh.Covariance.ProjectionMean
import AZCondensed.Fresh.StationaryGradient.StationaryWeakEquations
import AZCondensed.Fresh.StationaryGradient.HarmonicStationary
import AZCondensed.Fresh.StationaryGradient.WeakHarmonic
import AZCondensed.Fresh.AppShell.ShellTensor
import AZCondensed.Fresh.AppShell.Centring
import AZCondensed.Fresh.AppShell.NestedScaling
import AZCondensed.Fresh.AppShell.ValueMoments
import Algsuperdiff.Section3.Cutoff.Symmetry
import Algsuperdiff.Section3.Provider.Corrector.FreshShellCorrectorEnergy
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicGreen
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Identification of the limit field's energy with the normalized shell projection. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02 Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Probability.Stationary Algsuperdiff.Section3.Provider.Corrector
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open AZCondensed.Fresh.Covariance
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

private theorem covariance_zero_shell_preserving (M : ABKModel d) :
    MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0)
      M.P.toMeasure (ShellField.zeroShellLaw M.P).toMeasure :=
  ⟨ShellField.measurable_zeroShellMap, (ProbabilityMeasure.toMeasure_map M.P
    (f := fun ω : ℤ → ShellField d ↦ ω 0)).symm⟩

private theorem covariance_ae_zero_shell (M : ABKModel d) {p : ShellField d → Prop}
    (h : ∀ᵐ ω ∂M.P.toMeasure, p (ω 0)) :
    ∀ᵐ j ∂(ShellField.zeroShellLaw M.P).toMeasure, p j := by
  let Ω := ℤ → ShellField d
  let I := {k : ℤ // k ≠ 0}
  let μ := M.P.toMeasure
  let Z (ω : Ω) := ω 0
  let Y (ω : Ω) (k : I) := ω k
  have hZ : Measurable Z := ShellField.measurable_zeroShellMap
  have hY : Measurable Y := Measurable.of_eval fun k ↦ ShellField.measurable_shellCoordinate k
  have hI : IndepFun Z Y μ := by
    let m (k : ℤ) := MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance
    have hm : iIndep m μ := (iIndepFun_iff_iIndep _ _ _).1 M.shellPrefix.independent
    have hd : Disjoint ({0} : Set ℤ) {k | k ≠ 0} := by simp
    have hi := indep_iSup_of_disjoint
      (m := m) (fun k ↦ (ShellField.measurable_shellCoordinate k).comap_le) hm hd
    rw [iSup_singleton, ← iSup_subtype'' {k | k ≠ 0} m, ← MeasurableSpace.comap_process_pi] at hi
    exact hi
  let e : Ω ≃ᵐ ShellField d × (I → ShellField d) :=
    { toEquiv := Equiv.piSplitAt 0 (fun _ : ℤ ↦ ShellField d)
      measurable_toFun := hZ.prodMk hY
      measurable_invFun := Measurable.of_eval fun k ↦ by
        by_cases hk : k = 0
        · subst k
          exact measurable_fst
        · have hh : (fun a : ShellField d × (I → ShellField d) ↦
              (Equiv.piSplitAt 0 (fun _ : ℤ ↦ ShellField d)).symm a k) = fun a ↦ a.2 ⟨k, hk⟩ := by
              funext a
              simp only [Equiv.piSplitAt_symm_apply, dite_eq_right hk]
          rw [hh]
          exact (measurable_pi_apply _).comp measurable_snd }
  have he : Measure.map e μ = (ShellField.zeroShellLaw M.P).toMeasure.prod (Measure.map Y μ) := by
    change Measure.map (fun ω ↦ (Z ω, Y ω)) μ = _
    rw [hI.map_prod_eq_prod_map_map hZ.aemeasurable hY.aemeasurable, (covariance_zero_shell_preserving M).map_eq]
  have H := (e.measurableEmbedding.ae_map_iff (p := fun a ↦ p a.1)).2 h
  rw [he] at H
  exact (Measure.ae_ae_of_ae_prod H).mono fun _ hj ↦ hj.exists.choose_spec

private theorem covariance_shell_projected_energy (M : ABKModel d) (ξ : Vec d) (hξ : vecNorm ξ = 1) :
    ∃ p : ShellField d → Vec d,
      Measurable p ∧ MemLp p 2 (ShellField.zeroShellLaw M.P).toMeasure ∧
      (∫ j, p j ∂(ShellField.zeroShellLaw M.P).toMeasure) = 0 ∧
      (∫ j, vecNormSq (p j) ∂(ShellField.zeroShellLaw M.P).toMeasure) = Disorder.cstar M * Real.log 3 ∧
      ∀ᵐ j ∂(ShellField.zeroShellLaw M.P).toMeasure,
        let G := fun x ↦ p (ShellField.translate x j)
        (∀ i, LocallyIntegrable (fun x ↦ G x i) volume) ∧
        (∀ (i k : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          (∫ x, G x i * euclideanCoordDeriv k φ x) = ∫ x, G x k * euclideanCoordDeriv i φ x) ∧
        (∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          ∑ i : Fin d, (∫ x, (G x i + matVecMul (j x) ξ i) * euclideanCoordDeriv i φ x) = 0) := by
  let μ := (ShellField.zeroShellLaw M.P).toMeasure
  let ν := (zeroShellValuePathLaw M.P).toMeasure
  let : VAddInvariantMeasure (Vec d) C(Vec d, Mat d) ν := vaddInvariantMeasure_zeroShellValuePathLaw M
  let L := valuePathPotentialCorrector M hξ
  let P := valuePathCorrectorRepr M hξ
  have hP : StronglyMeasurable P := (Lp.aestronglyMeasurable L).stronglyMeasurable_mk
  have hPae : ⇑L =ᵐ[ν] P := (Lp.aestronglyMeasurable L).ae_eq_mk
  have hP₂ : MemLp P 2 ν := (Lp.memLp L).ae_eq hPae
  have hPL : hP₂.toLp P = L := by
    rw [MemLp.toLp_congr hP₂ (Lp.memLp L) hPae.symm, Lp.toLp_coeFn]
  have hpot : L ∈ stationaryPotentialSubspace (μ := ν) (d := d) :=
    Submodule.neg_mem _ (stationaryPotentialProjection_mem _)
  let F := valuePathForcing ξ
  let Q := F + P
  have hQ : StronglyMeasurable Q := (stronglyMeasurable_valuePathForcing ξ).add hP
  have hF₂ := memLp_two_valuePathForcing M hξ
  have hQ₂ : MemLp Q 2 ν := hF₂.add hP₂
  have hsol : hQ₂.toLp Q ∈ stationarySolenoidalSubspace (μ := ν) (d := d) := by
    rw [MemLp.toLp_add hF₂ hP₂, hPL]
    change hF₂.toLp F + -stationaryPotentialProjection (hF₂.toLp F) ∈ _
    rw [← sub_eq_add_neg]
    exact sub_stationaryPotentialProjection_mem_orthogonal (hF₂.toLp F)
  have hmp : MeasurePreserving (ShellField.valuePath (d := d)) μ ν :=
    ⟨ShellField.measurable_valuePath, (zeroShellValuePathLaw_toMeasure_eq_map_valuePath M.P).symm⟩
  let T := HilbertVec.continuousLinearEquivVec d
  let p (j : ShellField d) := T (P (ShellField.valuePath j))
  have hp : Measurable p := T.continuous.measurable.comp (hP.measurable.comp hmp.measurable)
  have hp₂ : MemLp p 2 μ := T.toContinuousLinearMap.comp_memLp' (hP₂.comp_measurePreserving hmp)
  refine ⟨p, hp, hp₂, ?_, ?_, ?_⟩
  · funext i
    let π : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
    change π (∫ j, p j ∂μ) = 0
    rw [← π.integral_comp_comm (hp₂.integrable (by norm_num))]
    let η := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) i
    change (∫ j, η (P (ShellField.valuePath j)) ∂μ) = 0
    have hη : AEStronglyMeasurable (fun a ↦ η (P a)) (Measure.map ShellField.valuePath μ) := by
      rw [hmp.map_eq]
      exact η.continuous.comp_aestronglyMeasurable hP₂.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hη, hmp.map_eq]
    have hc : ⇑(vectorL2Coord (μ := ν) i L) =ᵐ[ν] fun a ↦ η (P a) :=
      (η.coeFn_compLpL L).trans (hPae.mono fun a h ↦ congrArg η h)
    rw [← integral_congr_ae hc]
    exact integral_stationaryPotential_coord_eq_zero hpot i
  · have hmeas : AEStronglyMeasurable (fun a ↦ ‖P a‖ ^ 2)
        (Measure.map ShellField.valuePath μ) := by
      rw [hmp.map_eq]
      exact (hP.norm.pow 2).aestronglyMeasurable
    have hh := integral_map hmp.measurable.aemeasurable hmeas
    rw [hmp.map_eq, integral_normSq_valuePathCorrectorRepr_eq M hξ] at hh
    refine (integral_congr_ae (ae_of_all _ fun j ↦ ?_)).trans hh.symm
    rw [HilbertVec.norm_sq_eq_sum_sq]
    change ∑ i : Fin d, p j i * p j i = _
    simp only [pow_two]
    rfl
  · have hcurl := hmp.quasiMeasurePreserving.ae
      (ae_stationaryPotential_weak_curl hP hP₂ (hPL.symm ▸ hpot))
    have hdiv := hmp.quasiMeasurePreserving.ae (ae_stationarySolenoidal_weak_divergence hQ hQ₂ hsol)
    have hloc := hmp.quasiMeasurePreserving.ae (ae_locallyIntegrable_realize (d := d) hP hP₂)
    filter_upwards [hcurl, hdiv, hloc] with j hjcurl hjdiv hjloc
    have he (x : Vec d) : p (ShellField.translate x j) = (realize P (ShellField.valuePath j) x).toVec := by
      simp only [p, realize, ShellField.valuePath_translate]
      rfl
    dsimp only
    simp_rw [he]
    refine ⟨fun i ↦ ?_, hjcurl, ?_⟩
    · have hloc' : LocallyIntegrable (realize P (ShellField.valuePath j)) volume := hjloc
      let π := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d ↦ ℝ) i
      exact hloc'.mono (π.continuous.comp_aestronglyMeasurable hloc'.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using HilbertVec.abs_apply_le_norm
            (realize P (ShellField.valuePath j) x) i)
    · intro φ hφ hc
      have hh := hjdiv φ hφ hc
      have heq (k : Fin d) (x : Vec d) : (realize Q (ShellField.valuePath j) x).toVec k =
          (realize P (ShellField.valuePath j) x).toVec k + matVecMul (j x) ξ k := by
        change matVecMul ((x +ᵥ ShellField.valuePath j) 0) ξ k +
          (realize P (ShellField.valuePath j) x).toVec k = _
        rw [ShellField.vadd_apply, zero_add]
        exact add_comm _ _
      simp_rw [heq] at hh
      exact hh

private theorem covariance_harmonic_of_curl_div_zero {G : Vec d → Vec d}
    (hG : ∀ i, LocallyIntegrable (fun x ↦ G x i) volume)
    (hcurl : ∀ (i k : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      (∫ x, G x i * euclideanCoordDeriv k φ x) = ∫ x, G x k * euclideanCoordDeriv i φ x)
    (hdiv : ∀ (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ k : Fin d, (∫ x, G x k * euclideanCoordDeriv k φ x) = 0) (i : Fin d) :
    IsWeaklyHarmonicOn univ (fun x ↦ G x i) := by
  intro φ hφ hc _
  rw [Measure.restrict_univ]
  have hD (j : Fin d) := contDiff_euclideanCoordDeriv hφ j
  have hK (j : Fin d) := hasCompactSupport_euclideanCoordDeriv hc j
  simp only [euclideanCoordLaplacian, Finset.mul_sum]
  change (∫ x, ∑ j : Fin d, G x i * euclideanCoordDeriv j (euclideanCoordDeriv j φ) x) = 0
  have hh (j : Fin d) : Integrable (fun x ↦ G x i *
      euclideanCoordDeriv j (euclideanCoordDeriv j φ) x) volume :=
    (hG i).integrable_smul_right_of_hasCompactSupport
      (contDiff_euclideanCoordDeriv (hD j) j).continuous
      (hasCompactSupport_euclideanCoordDeriv (hK j) j)
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hh j)]
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    (hdiv (euclideanCoordDeriv i φ) (hD i) (hK i))
  refine (hcurl i j (euclideanCoordDeriv j φ) (hD j) (hK j)).trans ?_
  exact integral_congr_ae (ae_of_all _ fun x ↦
    congrArg (G x j * ·) (euclideanCoordSecondDeriv_comm hφ j i x))

private theorem covariance_integrable_weak_test {G : Vec d → Vec d}
    (hG : ∀ i, LocallyIntegrable (fun x ↦ G x i) volume)
    (i k : Fin d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun x ↦ G x i * euclideanCoordDeriv k φ x) :=
  (hG i).integrable_smul_right_of_hasCompactSupport
    (contDiff_euclideanCoordDeriv hφ k).continuous (hasCompactSupport_euclideanCoordDeriv hc k)

variable [NeZero d]

/-- Lemma 4.3 (normalization). The energy of the infinite-volume unit-shell field in every unit
direction is the normalization in the shell model. -/
theorem one_shell_limit_directional_energy
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε)
    (ξ : Vec d) (hξ : vecNormSq ξ = 1) :
    (∫ ω, vecNormSq (matVecMul (W ω 0) ξ) ∂M.P.toMeasure) = cstar * Real.log 3 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  let d := m + 1
  let μ := M.P.toMeasure
  let ν := (ShellField.zeroShellLaw M.P).toMeasure
  have hξ' : vecNorm ξ = 1 := (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).1
    ((vecNorm_sq_eq_vecNormSq _).trans (hξ.trans (one_pow _).symm))
  obtain ⟨p, hp, hp₂, hp₀, hpE, hpPDE⟩ := covariance_shell_projected_energy M ξ hξ'
  obtain ⟨h₂, h₀, F, hF, hF₀⟩ :=
    one_shell_limit_centered_measurable_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
      eLpNorm_one_shell_tensor_le one_shell_tensor_at_centered_measurable γ cstar M hM hRot W hW 0
  have hs := one_shell_limit_stationary_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
    γ cstar M hM hRot W hW
  have hpt (x : Vec d) : (fun ω ↦ W ω x) =ᵐ[μ] (fun ω ↦ F (ShellField.translate x (ω 0))) := by
    have mp : MeasurePreserving (ShellField.translateSequence x) μ μ :=
      ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
    filter_upwards [hs x, mp.quasiMeasurePreserving.ae hF₀] with ω hs hf
    exact hs.trans hf
  obtain ⟨H, hH, hpath⟩ := exists_shell_readout_realizing_continuous_paths M hF
    (hW.mono fun _ h ↦ h.1) hpt
  let L : Mat d →L[ℝ] Vec d := (Matrix.mulVecBilin ℝ ℝ |>.flip ξ).toContinuousLinearMap
  let f (j : ShellField d) := L (H j)
  have hf : Measurable f := L.continuous.measurable.comp hH
  have hfe : ∀ᵐ ω ∂μ, ∀ x, f (ShellField.translate x (ω 0)) = matVecMul (W ω x) ξ :=
    hpath.mono fun _ h x ↦ congrArg L (h x)
  have hfe₀ : (fun ω : ℤ → ShellField d ↦ f (ω 0)) =ᵐ[μ] fun ω ↦ matVecMul (W ω 0) ξ := by
    have hz (j : ShellField d) : ShellField.translate 0 j = j := by
      exact ShellField.ext fun x ↦ by rw [ShellField.translate_apply, add_zero]
    exact hfe.mono fun ω h ↦ by simpa only [hz] using h 0
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) μ ν :=
    covariance_zero_shell_preserving M
  have hf₂ : MemLp f 2 ν := by
    rw [← hmp.map_eq, memLp_map_measure_iff hf.aestronglyMeasurable hmp.measurable.aemeasurable]
    apply (L.comp_memLp' h₂).ae_eq hfe₀.symm
  have hf₀ : (∫ j, f j ∂ν) = 0 := by
    have hm : AEStronglyMeasurable f (Measure.map (fun ω : ℤ → ShellField d ↦ ω 0) μ) :=
      hf.aestronglyMeasurable
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm, integral_congr_ae hfe₀]
    exact (L.integral_comp_comm (h₂.integrable (by norm_num))).trans ((congrArg L h₀).trans (map_zero L))
  have hPDE := one_shell_limit_poisson_of_inputs one_shell_tensor_weak M W hW
  have hfPDE : ∀ᵐ j ∂ν,
      let G (x : Vec d) := f (ShellField.translate x j)
      (∀ i, LocallyIntegrable (fun x ↦ G x i) volume) ∧
      (∀ (i k : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, G x i * euclideanCoordDeriv k φ x) = ∫ x, G x k * euclideanCoordDeriv i φ x) ∧
      (∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∑ i : Fin d, (∫ x, (G x i + matVecMul (j x) ξ i) * euclideanCoordDeriv i φ x) = 0) := by
    apply covariance_ae_zero_shell M
    filter_upwards [hfe, hPDE, hW] with ω he hω hc
    obtain ⟨w, _, hw, hdiv⟩ := hω ξ
    let G (x : Vec d) := matVecMul (W ω x) ξ
    let J (x : Vec d) := matVecMul (ω 0 x) ξ
    have hG : Continuous G := hc.1.matrix_mulVec continuous_const
    have hJ : Continuous J := (ω 0).1.1.continuous.matrix_mulVec continuous_const
    have hlG (i : Fin d) : LocallyIntegrable (fun x ↦ G x i) volume :=
      ((continuous_apply i).comp hG).locallyIntegrable
    have hlJ (i : Fin d) : LocallyIntegrable (fun x ↦ J x i) volume :=
      ((continuous_apply i).comp hJ).locallyIntegrable
    dsimp only
    simp_rw [he]
    refine ⟨hlG, fun i k φ hφ hφc ↦ stationary_weakGradient_curl_pairing hw i k hφ hφc,
      fun φ hφ hφc ↦ ?_⟩
    have hpG (i : Fin d) := covariance_integrable_weak_test hlG i i hφ hφc
    have hpJ (i : Fin d) := covariance_integrable_weak_test hlJ i i hφ hφc
    have hh := hdiv φ hφ hφc
    change (∫ x, ∑ i : Fin d, euclideanCoordDeriv i φ x * G x i) =
      -(∫ x, ∑ i : Fin d, euclideanCoordDeriv i φ x * J x i) at hh
    simp_rw [mul_comm (euclideanCoordDeriv _ _ _)] at hh
    rw [integral_finsetSum _ (fun i _ ↦ hpG i), integral_finsetSum _ (fun i _ ↦ hpJ i)] at hh
    change (∑ i : Fin d, ∫ x, (G x i + J x i) * euclideanCoordDeriv i φ x) = 0
    simp only [add_mul]
    simp_rw [fun i ↦ integral_add (hpG i) (hpJ i), Finset.sum_add_distrib, hh, neg_add_cancel]
  let D (j : ShellField d) := f j - p j
  have hD : Measurable D := hf.sub hp
  have hD₂ : MemLp D 2 ν := hf₂.sub hp₂
  have hD₀ : (∫ j, D j ∂ν) = 0 :=
    (integral_sub (hf₂.integrable (by norm_num)) (hp₂.integrable (by norm_num))).trans
      (by rw [hf₀, hp₀, sub_zero])
  have hz (i : Fin d) : ∀ᵐ j ∂ν, D j i = 0 := by
    let π : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
    have hπ : MemLp (fun j ↦ D j i) 2 ν := π.comp_memLp' hD₂
    have hπ₀ : (∫ j, D j i ∂ν) = 0 :=
      (π.integral_comp_comm (hD₂.integrable (by norm_num))).trans
        ((congrArg π hD₀).trans (map_zero π))
    apply harmonic_stationary_shell_ae_zero M.P M.J1 _ ((measurable_pi_apply i).comp hD) hπ hπ₀
    filter_upwards [hfPDE, hpPDE] with j hj hj'
    dsimp only at hj hj'
    let G (x : Vec d) := f (ShellField.translate x j)
    let K (x : Vec d) := p (ShellField.translate x j)
    let J (x : Vec d) := matVecMul (j x) ξ
    have hlo (k : Fin d) : LocallyIntegrable (fun x ↦ (G x - K x) k) volume :=
      (hj.1 k).sub (hj'.1 k)
    have hlJ (k : Fin d) : LocallyIntegrable (fun x ↦ J x k) volume :=
      ((continuous_apply k).comp (j.1.1.continuous.matrix_mulVec continuous_const)).locallyIntegrable
    have hh (a b : Fin d) (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hc : HasCompactSupport φ) :
        (∫ x, (G x - K x) a * euclideanCoordDeriv b φ x) =
          (∫ x, G x a * euclideanCoordDeriv b φ x) - ∫ x, K x a * euclideanCoordDeriv b φ x := by
      simp only [Pi.sub_apply, sub_mul]
      exact integral_sub (covariance_integrable_weak_test hj.1 a b hφ hc)
        (covariance_integrable_weak_test hj'.1 a b hφ hc)
    refine ⟨hlo i, covariance_harmonic_of_curl_div_zero hlo ?_ ?_ i⟩
    · intro a b φ hφ hc
      rw [hh a b φ hφ hc, hh b a φ hφ hc, hj.2.1 a b φ hφ hc, hj'.2.1 a b φ hφ hc]
    · intro φ hφ hc
      have hsum (A : Vec d → Vec d)
          (hA : ∀ i, LocallyIntegrable (fun x ↦ A x i) volume)
          (ha : ∑ i : Fin d, ∫ x, (A x i + J x i) * euclideanCoordDeriv i φ x = 0) :
          (∑ i : Fin d, ∫ x, A x i * euclideanCoordDeriv i φ x) =
            -(∑ i : Fin d, ∫ x, J x i * euclideanCoordDeriv i φ x) := by
        simp only [add_mul] at ha
        simp_rw [fun i ↦ integral_add (covariance_integrable_weak_test hA i i hφ hc)
          (covariance_integrable_weak_test hlJ i i hφ hc), Finset.sum_add_distrib] at ha
        exact eq_neg_of_add_eq_zero_left ha
      simp_rw [fun k ↦ hh k k φ hφ hc, Finset.sum_sub_distrib,
        hsum G hj.1 (hj.2.2 φ hφ hc), hsum K hj'.1 (hj'.2.2 φ hφ hc), sub_self]
  have he : f =ᵐ[ν] p := (ae_all_iff.2 hz).mono fun j hj ↦ funext fun i ↦ sub_eq_zero.mp (hj i)
  have he' := hfe₀.symm.trans (hmp.quasiMeasurePreserving.ae he)
  rw [integral_congr_ae (he'.mono fun _ h ↦ congrArg vecNormSq h)]
  have hm : AEStronglyMeasurable (fun j ↦ vecNormSq (p j))
      (Measure.map (fun ω : ℤ → ShellField d ↦ ω 0) μ) := by
    apply Measurable.aestronglyMeasurable
    exact (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i : Continuous (fun x : Vec d ↦ x i)).mul (continuous_apply i))).measurable.comp hp
  rw [← integral_map hmp.measurable.aemeasurable hm, hmp.map_eq, hpE, hM.2.1]

end AZCondensed
