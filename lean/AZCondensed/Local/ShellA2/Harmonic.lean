module

public import AZCondensed.Local.ShellA2.Replacement
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import AZCondensed.LocalStability.Fresh.Harmonic
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitHarmonic
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import AZCondensed.Maximal.FunctionB.HarmonicCorrection
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderExcess

/-! Derivative estimates for the harmonic replacement on the interior comparison window. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal

namespace AZCondensed.Local

private theorem exists_inner_replacement_affine_derivatives (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i L : ℤ), L ≤ i →
      ∀ (u H : H1Function (cube x (i + 1))), IsWeaklyHarmonicOn (cube x (i + 1)) H →
      ∀ (η ξ : Vec d),
      let Q := cube x (i + 1)
      let S := cube x i
      ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
        (fun y ↦ euclideanGradient v y + (η - ξ)) =ᵐ[volume.restrict S] (fun y ↦ H.grad y - ξ) ∧
        ∀ y ∈ S, euclideanNorm (euclideanGradient v y + (η - ξ)) +
          (3 : ℝ) ^ L * ‖fderiv ℝ (fderiv ℝ
            (v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖ ≤
          euclideanNorm (η - ξ) + C *
            (oscillationScaled (i + 1) Q (fun y ↦ u y - vecDot η y) +
              (3 : ℝ) ^ (-(i + 1)) * normalizedL2On Q (fun y ↦ u y - H y)) := by
  obtain ⟨C, hC, HC⟩ := LocalStability.exists_harmonic_inner_cube_derivatives d
  refine ⟨3 * C, by positivity, ?_⟩
  intro x i L hLi u H hH η ξ Q S
  let hQ := Model.cube_isDomain x (i + 1)
  let : IsFiniteMeasure (volumeMeasureOn Q) := isFiniteMeasure_restrict.2 hQ.2.1.measure_lt_top.ne
  have hD : IsOpenBoundedConvexDomain Q := by
    refine ⟨hQ.1, hQ.2.1.isBoundedDomain, ?_⟩
    change Convex ℝ (cube x (i + 1))
    rw [Prelim.cube_eq_axisCube]
    exact convex_axisCube _ _
  let A : H1Function Q := H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain η
  have hA (y : Vec d) : A y = vecDot η y := H1Function.affineOnIsSobolevRegularDomain_apply _ _ _
  have hAh : IsWeaklyHarmonicOn Q A :=
    isWeaklyHarmonicOn_of_grad_const (H1Function.affineOnIsSobolevRegularDomain_grad _ _)
  obtain ⟨v, hv, _, hvgrad, Hderiv⟩ := HC x i (H - A) (isWeaklyHarmonicOn_sub hH hAh)
  refine ⟨v, hv, ?_, ?_⟩
  · have hAg (y : Vec d) : A.grad y = η := H1Function.affineOnIsSobolevRegularDomain_grad _ _ _
    filter_upwards [hvgrad] with y hy
    simp only [hy, H1Function.sub_grad, hAg]
    abel
  let f := fun y ↦ u y - vecDot η y
  let c := volumeAverage Q f
  let E := oscillationScaled (i + 1) Q f +
    (3 : ℝ) ^ (-(i + 1)) * normalizedL2On Q (fun y ↦ u y - H y)
  have hf : MemLp f 2 (volume.restrict Q) := by
    have hh := u.memL2.sub A.memL2
    simpa only [f, ← hA, Pi.sub_def] using hh
  have hnorm : normalizedL2On Q (fun y ↦ (H - A).toFun y - c) ≤
      normalizedL2On Q (fun y ↦ f y - c) +
        normalizedL2On Q (fun y ↦ u y - H y) := by
    have he : (fun y ↦ (H - A).toFun y - c) = fun y ↦ (f y - c) + (H y - u y) := by
      funext y
      simp only [H1Function.sub_toFun, hA]
      dsimp only [f]
      ring
    rw [he]
    refine (normalizedL2On_add_le (hf.sub (memLp_const c)) (H.memL2.sub u.memL2)).trans_eq ?_
    congr 1
    change normalizedL2On Q (fun y ↦ H y - u y) = _
    rw [show (fun y ↦ H y - u y) = (fun y ↦ -(u y - H y)) by ext y; exact (neg_sub _ _).symm,
      normalizedL2On_neg]
  have hscale : (3 : ℝ) ^ (-i) = 3 * (3 : ℝ) ^ (-(i + 1)) := by
    rw [show -i = 1 + -(i + 1) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  let g y := ‖HilbertVec.ofVec (euclideanGradient v y)‖
  let D y := ‖fderiv ℝ (fderiv ℝ (v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖
  have hbound (y : Vec d) (hy : y ∈ S) : g y + (3 : ℝ) ^ L * D y ≤ 3 * C * E := by
    have hpow : (3 : ℝ) ^ L ≤ (3 : ℝ) ^ i := zpow_le_zpow_right₀ (by norm_num) hLi
    calc
      _ ≤ g y + (3 : ℝ) ^ i * D y :=
        add_le_add_right (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) _
      _ ≤ C * (3 : ℝ) ^ (-i) * normalizedL2On Q (fun y ↦ (H - A).toFun y - c) := Hderiv y hy c
      _ ≤ _ := by
        rw [hscale]
        refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq ?_
        dsimp only [E, oscillationScaled, c]
        ring
  intro y hy
  rw [euclideanNorm_eq_norm_ofVec]
  have htri := norm_add_le (HilbertVec.ofVec (euclideanGradient v y)) (HilbertVec.ofVec (η - ξ))
  change ‖HilbertVec.ofVec (euclideanGradient v y) + HilbertVec.ofVec (η - ξ)‖ + _ ≤ _
  rw [← euclideanNorm_eq_norm_ofVec (η - ξ)] at htri
  have H := hbound y hy
  dsimp only [g, D, E] at H
  linarith only [htri, H]

/-- Equation (7.13). The gradient deviation and the scale-weighted Hessian of the harmonic
replacement are bounded by the comparison error, including on the top cube. -/
theorem fresh_comparison_harmonic_derivatives (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (J : ℕ) (z x : Vec d) (m i L : ℤ),
      L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
      ∀ (ω : ℤ → ShellField d) (η ξ : Vec d),
      let S := cube x i
      let r := freshComparisonHarmonicDefect M z x m i hx ω η
      let Z := freshComparisonError M J z x m i L hx ω η ξ
      ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
        let G := fun y ↦ euclideanGradient v y + (η - ξ)
        let D := fun y ↦ ‖fderiv ℝ (fderiv ℝ
          (v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖
        G =ᵐ[volume.restrict S] (fun y ↦ harmonicCubeGrad M z m ω η y -
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) y - ξ) ∧
        (∀ y ∈ S, euclideanNorm (G y) + (3 : ℝ) ^ L * D y ≤ C * Z) ∧
        essSup (fun y ↦ ENNReal.ofReal (euclideanNorm (G y))) (volume.restrict S) +
          ENNReal.ofReal ((3 : ℝ) ^ L) * essSup (fun y ↦ ENNReal.ofReal (D y)) (volume.restrict S) ≤
          ENNReal.ofReal (C * Z) := by
  obtain ⟨B, hB, HB⟩ := exists_inner_replacement_affine_derivatives d
  let A : ℝ := max 1 B
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨2 * A, by positivity, ?_⟩
  intro M J z x m i L hLi him hx hS ω η ξ S r Z
  let q := freshComparisonWindow z x m i
  let Q := cube q.1 q.2
  let u := (Maximal.harmonicCubeSobolev M z m ω η).restrict
    (Model.cube_isDomain q.1 q.2).1 (freshComparisonWindow_subset z x m i hx)
  obtain ⟨H, hH, hrep, hval, hgrad⟩ := exists_fresh_harmonic_replacement M z x m i hx ω η
  change IsWeaklyHarmonicOn Q H at hH
  change H.toFun =ᵐ[volume.restrict Q] (fun y ↦ u y - ZeroTraceSobolev.toL2 r y) at hval
  let R := (3 : ℝ) ^ (-q.2) * normalizedL2On Q (ZeroTraceSobolev.toL2 r)
  let O := oscillationScaled q.2 Q (fun y ↦ harmonicCubeFun M z m ω η y - vecDot η y)
  have he : (3 : ℝ) ^ (-q.2) * normalizedL2On Q (fun y ↦ u y - H y) = R := by
    refine congrArg ((3 : ℝ) ^ (-q.2) * ·) ?_
    apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
    filter_upwards [hval] with y hy
    rw [hy]
    ring
  have hR : 0 ≤ R := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hO : 0 ≤ O := oscillationScaled_nonneg _ _ _
  have hn : 0 ≤ euclideanNorm (η - ξ) := euclideanNorm_nonneg _
  have hZ : euclideanNorm (η - ξ) + O + R ≤ Z := by
    let K := ShellField.translate z (ShellField.sum (Finset.Ioc L m) ω)
    have hκ : 0 ≤ freshShellDerivativeNorm M z L m ω := by
      change 0 ≤ (sigmaBar M L)⁻¹ *
        (Cutoff.localCubeControl m K + (3 : ℝ) ^ L * localCubeDerivNorm m K +
          (3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m K)
      have := (Annealed.sigmaBar M L).2
      have := Cutoff.localCubeControl_nonneg m K
      have := localCubeDerivNorm_nonneg m K
      have := localCubeSecondDerivNorm_nonneg m K
      positivity
    have hmax (c : Vec d) (k : ℤ) : 0 ≤ ⨆ j : {j // j ∈ cellIndex d L k},
        homogenizationError (c + (3 : ℝ) ^ L • fun a ↦ (j.1 a : ℝ)) L (1 / (J : ℝ))
          (coeffField M.nu L ω) (sigmaBar M L) := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
    change _ ≤ freshShellDerivativeNorm M z L m ω + max _ _ + euclideanNorm (η - ξ) + O + R
    linarith only [hκ, (hmax q.1 q.2).trans (le_max_left _
      (⨆ j : {j // j ∈ cellIndex d L i}, homogenizationError
        (x + (3 : ℝ) ^ L • fun a ↦ (j.1 a : ℝ)) L (1 / (J : ℝ))
        (coeffField M.nu L ω) (sigmaBar M L)))]
  have hZpos : 0 ≤ Z := (add_nonneg (add_nonneg hn hO) hR).trans hZ
  let G₀ := fun y ↦ harmonicCubeGrad M z m ω η y -
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) y - ξ
  suffices hh : ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
      (fun y ↦ euclideanGradient v y + (η - ξ)) =ᵐ[volume.restrict S] G₀ ∧
      ∀ y ∈ S, euclideanNorm (euclideanGradient v y + (η - ξ)) +
        (3 : ℝ) ^ L * ‖fderiv ℝ (fderiv ℝ (v ∘ (toEuc.symm :
          EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖ ≤ A * Z by
    obtain ⟨v, hv, hvae, hvbd⟩ := hh
    refine ⟨v, hv, hvae, fun y hy ↦ (hvbd y hy).trans ?_, ?_⟩
    · nlinarith only [mul_nonneg (zero_le_one.trans hA) hZpos]
    let N := fun y ↦ euclideanNorm (euclideanGradient v y + (η - ξ))
    let D := fun y ↦ ‖fderiv ℝ (fderiv ℝ (v ∘ (toEuc.symm :
      EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖
    have hm := (Model.cube_isDomain x i).1.measurableSet
    have hN : essSup (fun y ↦ ENNReal.ofReal (N y)) (volume.restrict S) ≤ ENNReal.ofReal (A * Z) :=
      essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hm fun y hy ↦ ENNReal.ofReal_le_ofReal
        ((le_add_of_nonneg_right (by positivity : 0 ≤ (3 : ℝ) ^ L * D y)).trans (hvbd y hy)))
    have hD : essSup (fun y ↦ ENNReal.ofReal (D y)) (volume.restrict S) ≤
        ENNReal.ofReal (A * Z / (3 : ℝ) ^ L) :=
      essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hm fun y hy ↦ ENNReal.ofReal_le_ofReal
        ((le_div_iff₀ (by positivity)).2
          ((mul_comm _ _).trans_le ((le_add_of_nonneg_left (euclideanNorm_nonneg _)).trans (hvbd y hy)))))
    refine (add_le_add hN (mul_le_mul' le_rfl hD)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ L),
      mul_div_cancel₀ _ (by positivity : (3 : ℝ) ^ L ≠ 0),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  by_cases hi : i ≤ m - 2
  · have hq : q = (x, i + 1) := ite_eq_left hi
    have hQ : Q = cube x (i + 1) := congrArg (fun q' : Vec d × ℤ ↦ cube q'.1 q'.2) hq
    let toParent : cube x (i + 1) ⊆ cube z m := cube_subset_of_mem_inner_two hx (by omega)
    let u' := (Maximal.harmonicCubeSobolev M z m ω η).restrict
      (Model.cube_isDomain x (i + 1)).1 toParent
    have hTransport (Q' : Set (Vec d)) (hQ' : Q = Q') :
        ∃ H' : H1Function Q', IsWeaklyHarmonicOn Q' H' ∧ H'.grad = H.grad ∧ H'.toFun = H.toFun := by
      subst Q'
      exact ⟨H, hH, rfl, rfl⟩
    obtain ⟨H', hh', htr, htf⟩ := hTransport _ hQ
    obtain ⟨v, hv, hvg, hbd⟩ := HB x i L hLi.le u' H' hh' η ξ
    have hSQ : S ⊆ Q := by
      rw [hQ]
      refine (Prelim.cube_subset_cube_iff (show i ≤ i + 1 by omega) x x).2 ?_
      rw [sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine ⟨v, hv, hvg.trans ?_, fun y hy ↦ (hbd y hy).trans ?_⟩
    · exact (hgrad.filter_mono (ae_mono (Measure.restrict_mono_set _ hSQ))).mono
        fun y hy ↦ by change H'.grad y - ξ = G₀ y; rw [htr, hy]
    · have hscale : q.2 = i + 1 := congrArg Prod.snd hq
      have hR' : (3 : ℝ) ^ (-(i + 1)) *
          normalizedL2On (cube x (i + 1)) (fun y ↦ u' y - H' y) = R := by
        change (3 : ℝ) ^ (-(i + 1)) * normalizedL2On (cube x (i + 1))
          (fun y ↦ harmonicCubeFun M z m ω η y - H'.toFun y) = R
        rw [htf, ← hQ]
        change (3 : ℝ) ^ (-(i + 1)) * normalizedL2On Q (fun y ↦ u y - H y) = R
        rw [← hscale]
        exact he
      have hO' : oscillationScaled (i + 1) (cube x (i + 1)) (fun y ↦ u' y - vecDot η y) = O := by
        change oscillationScaled (i + 1) (cube x (i + 1))
          (fun y ↦ harmonicCubeFun M z m ω η y - vecDot η y) = O
        rw [← hQ, ← hscale]
      rw [hR', hO']
      calc
        _ ≤ A * (euclideanNorm (η - ξ) + O + R) := by
          have h1 := mul_le_mul_of_nonneg_right hA hn
          have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 B) (add_nonneg hO hR)
          dsimp only [A] at h1 ⊢
          linarith only [h1, h2]
        _ ≤ _ := mul_le_mul_of_nonneg_left hZ (zero_le_one.trans hA)
  · have hq : q = (z, m) := ite_eq_right hi
    have hQ : Q = cube z m := congrArg (fun q' : Vec d × ℤ ↦ cube q'.1 q'.2) hq
    have hSQ : S ⊆ Q := hQ ▸ hS
    have hTop (b : Vec d × ℤ) (hb : b = (z, m)) (hsub : cube b.1 b.2 ⊆ cube z m) :
        Maximal.localHarmonicReplacement b.1 b.2 ((Maximal.harmonicCubeSobolev M z m ω η).restrict
          (Model.cube_isDomain b.1 b.2).1 hsub) =ᵐ[volume.restrict (cube b.1 b.2)]
          (vecDotCLM η : Vec d → ℝ) := by
      subst b
      have hres : (Maximal.harmonicCubeSobolev M z m ω η).restrict
          (Model.cube_isDomain z m).1 hsub = Maximal.harmonicCubeSobolev M z m ω η := by
        exact H1Function.ext rfl rfl
      change Maximal.localHarmonicReplacement z m
        ((Maximal.harmonicCubeSobolev M z m ω η).restrict (Model.cube_isDomain z m).1 hsub)
          =ᵐ[volume.restrict (cube z m)] (vecDotCLM η : Vec d → ℝ)
      have h := (Maximal.localHarmonicReplacement_affine_cube M z m ω η).mono
        fun y hy ↦ hy.trans (vecDotCLM_apply η y).symm
      exact hres.symm ▸ h
    have hHval := hrep.trans (hTop q hq (freshComparisonWindow_subset z x m i hx))
    let : IsFiniteMeasure (volumeMeasureOn (cube x i)) :=
      isFiniteMeasure_restrict.2 (Model.cube_isDomain x i).2.1.measure_lt_top.ne
    have hG := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.ae_eq_euclideanGradient_of_ae_eq_of_contDiff
      (V := cube x i) (Model.cube_isDomain x i).1 hSQ H ((vecDotCLM η).contDiff)
      (hHval.symm.filter_mono (ae_mono (Measure.restrict_mono_set _ hSQ)))
    have hη (y : Vec d) : euclideanGradient (vecDotCLM η) y = η := by
      funext a
      simp only [euclideanGradient, euclideanCoordDeriv, ContinuousLinearMap.fderiv,
        vecDotCLM_apply, vecDot_basisVec_right]
    have hzero (y : Vec d) : euclideanGradient (fun _ : Vec d ↦ (0 : ℝ)) y = 0 := by
      funext a
      change fderiv ℝ (Function.const (Vec d) (0 : ℝ)) y (basisVec a) = 0
      rw [fderiv_const]
      rfl
    have hesszero (y : Vec d) : ‖fderiv ℝ (fderiv ℝ
        ((fun _ : Vec d ↦ (0 : ℝ)) ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖ = 0 := by
      change ‖fderiv ℝ (fderiv ℝ (Function.const (EuclideanSpace ℝ (Fin d)) (0 : ℝ))) (toEuc y)‖ = 0
      rw [fderiv_const]
      change ‖fderiv ℝ (Function.const (EuclideanSpace ℝ (Fin d))
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) (toEuc y)‖ = 0
      rw [fderiv_const, Pi.zero_apply, norm_zero]
    refine ⟨fun _ ↦ 0, contDiff_const, ?_, ?_⟩
    · filter_upwards [hG, hgrad.filter_mono (ae_mono (Measure.restrict_mono_set _ hSQ))] with y hy hgy
      change euclideanGradient (fun _ : Vec d ↦ (0 : ℝ)) y + (η - ξ) = G₀ y
      rw [hzero, zero_add]
      rw [hη] at hy
      change _ = harmonicCubeGrad M z m ω η y -
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) y - ξ
      exact congrArg (· - ξ) (hy.trans hgy)
    · intro y hy
      rw [hzero, zero_add, hesszero, mul_zero, add_zero]
      have h : euclideanNorm (η - ξ) ≤ euclideanNorm (η - ξ) + O + R :=
        (le_add_of_nonneg_right hO).trans (le_add_of_nonneg_right hR)
      exact h.trans (hZ.trans (le_mul_of_one_le_left hZpos hA))

end AZCondensed.Local
