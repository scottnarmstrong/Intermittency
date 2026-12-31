module

public import IntermittentField.Inviscid.PreB.Affine
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
public import SpontaneousStochasticity.Gridholder.Oscillation
import SpontaneousStochasticity.CutoffRegularity.FiniteEnergy
import SpontaneousStochasticity.CutoffRegularity.FiniteGrid
import SpontaneousStochasticity.CutoffRegularity.SignedGrid
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability

/-! # The finite-cutoff grid estimate with affine boundary values -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open SpontaneousStochasticity SpontaneousStochasticity.Classical SpontaneousStochasticity.Gridholder
open SpontaneousStochasticity.CutoffRegularity
open scoped ENNReal

namespace IntermittentField

private theorem ivpre_oscillation_le {d : ℕ} {D W : Set (Vec d)} (hWD : W ⊆ D)
    (hWpos : 0 < volume W) (hWfin : volume W ≠ ∞)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict D)) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ᵐ x ∂volume.restrict D, |u x| ≤ A) :
    normalizedCubeOscillation W u ≤ A := by
  let : IsFiniteMeasure (volume.restrict W) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have huW := hu.mono_measure (Measure.restrict_mono hWD le_rfl)
  have hsq := huW.integrable_sq
  refine (normalizedL2On_sub_average_le_sub_const hWpos hWfin
    (huW.integrable one_le_two) hsq 0).trans ?_
  simp only [sub_zero]
  apply normalizedL2On_le_of_sq_le hA
  have hle : (∫ x in W, u x ^ 2) ≤ ∫ _ in W, A ^ 2 :=
    integral_mono_ae hsq (integrable_const _) ((ae_restrict_of_ae_restrict_of_subset hWD hbound).mono fun x hx ↦ by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  unfold volumeAverage
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_pos hWpos.ne' hWfin).ne', one_mul])

private theorem ivpre_grid_rescale {C A B θ : ℝ} {n k : ℤ} {osc : ℤ → ℝ}
    (hC : 0 ≤ C)
    (h0 : osc 0 ≤ A)
    (h : (3 : ℝ) ^ (-k) * osc k ≤
      C * (3 : ℝ) ^ ((1 - θ) * (-(n : ℝ)) / 2) * (osc 0 + B * A)) :
    osc k ≤ (C * (1 + B) * A) * (3 : ℝ) ^ ((k : ℝ) + (1 - θ) * (-(n : ℝ)) / 2) := by
  have hR : 0 ≤ (3 : ℝ) ^ ((1 - θ) * (-(n : ℝ)) / 2) := Real.rpow_nonneg (by norm_num) _
  have hh := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (add_le_add_left h0 _) (mul_nonneg hC hR)))
    (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k)
  rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul] at hh
  refine hh.trans_eq ?_
  rw [← Real.rpow_intCast, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  ring

private theorem ivpre_grid_point {d : ℕ} (u : H1Function (openCubeSet (originCube d 0)))
    {z : Vec d} (hz' : z ∈ openCubeSet (originCube d 0)) {n b : ℤ} {θ A Cosc B H : ℝ}
    (hA : 0 ≤ A) (hCosc : 0 ≤ Cosc) (hH : H ≤ B * A)
    (hbound : ∀ᵐ x ∂volume.restrict (openCubeSet (originCube d 0)), |u.toFun x| ≤ A)
    (hr : let osc := fun j ↦ normalizedCubeOscillation (truncatedWindow z 0 j) u.toFun
      let S := Cosc * Real.rpow 3 (1 / 2 * stepSixExponent θ n 0)
      (3 : ℝ) ^ (-b) * osc b ≤ S * osc 0 + S * H) :
    normalizedCubeOscillation (truncatedWindow z 0 b) u.toFun ≤
      (Cosc * (1 + B) * A) * (3 : ℝ) ^ ((b : ℝ) + (1 - θ) * (-(n : ℝ)) / 2) := by
  let osc (i : ℤ) := normalizedCubeOscillation (truncatedWindow z 0 i) u.toFun
  have ho : osc 0 ≤ A :=
    ivpre_oscillation_le Set.inter_subset_right (volume_truncatedWindow_pos 0 hz')
      (volume_truncatedWindow_lt_top _ _ _).ne u.memL2 hA hbound
  have hpow : Real.rpow 3 (1 / 2 * stepSixExponent θ n 0) =
      (3 : ℝ) ^ ((1 - θ) * (-(n : ℝ)) / 2) := by
    congr 1
    unfold stepSixExponent
    push_cast
    ring
  dsimp only at hr
  rw [hpow] at hr
  have hR : 0 ≤ (3 : ℝ) ^ ((1 - θ) * (-(n : ℝ)) / 2) := Real.rpow_nonneg (by norm_num) _
  have hh' : (3 : ℝ) ^ (-b) * osc b ≤
      Cosc * (3 : ℝ) ^ ((1 - θ) * (-(n : ℝ)) / 2) * (osc 0 + B * A) := by
    rw [mul_add]
    exact hr.trans (add_le_add_right (mul_le_mul_of_nonneg_left hH (mul_nonneg hCosc hR)) _)
  exact ivpre_grid_rescale hCosc ho hh'

private theorem ivpre_grid_cutoff (d : ℕ) [NeZero d] :
    ∃ (floor C : ℝ) (kFloor : ℕ), 2 ≤ floor ∧ 0 < C ∧ 11 ≤ kFloor ∧
      ∀ C1 : ℝ, floor ≤ C1 → ∀ cstar Crg : ℝ, 0 < cstar → 0 < Crg →
        ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d), Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
          ∀ θ : ℝ, 0 < θ → θ ≤ 1 - Crg * Real.sqrt M.gamma →
          ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
            ∀ n : ℤ, (14 : ℤ) ≤ 0 - n → LiteralScaleWindows M (stepOneDelta C1 θ) n 0 ω →
            ∀ v ∈ latticeCubeSet d n 0, ∀ b : ℤ, n ≤ b → b ≤ 0 →
            ∀ (ξ : Vec d) (A : ℝ), vecNorm ξ ≤ A →
            let D := openCubeSet (originCube d 0)
            ∀ (u h : H1Function D),
              IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu 0 ω).toCoeffField
                (originCube d 0) u h 0 →
              (∀ x, h.grad x = ξ) → HasGradientOn D h.toFun h.grad →
              (∀ᵐ x ∂volume.restrict D, |u.toFun x| ≤ A) →
              normalizedCubeOscillation (truncatedWindow (triadicLatticePoint n v) 0 b) u.toFun ≤
                C * A * (3 : ℝ) ^ ((b : ℝ) + (1 - θ) * (-(n : ℝ)) / 2) := by
  obtain ⟨C0, Ccap, Cann, Cb, Cfl, Citer, Cosc, k, hC0, hCcap, hCann, _, hCfl, hCosc, hk, hbase⟩ :=
    exists_rootClauseBOsc_boundary_floor d (NeZero.ne d)
  obtain ⟨Cind, hCind, _, hind⟩ :=
    Algsuperdiff.Section4.Provider.GoodEvents.exists_allScalesInductionState_ge d 0
  let F : ℝ := max (max 2 (2 * (d : ℝ) + 2))
    (max (4 * Citer * (((k + 1 : ℕ) : ℝ) + 1) / Real.log 3) (stepOneC1Delta0 Cfl 1 (k + 1)))
  let B := max 0 (boundaryCWH d Cb C0 k)
  let C := max 1 (Cosc * (1 + B))
  refine ⟨F, C, k + 1, (le_max_left _ _).trans (le_max_left _ _),
    zero_lt_one.trans_le (le_max_left _ _), by omega, ?_⟩
  intro C1 hC1 cstar Crg hc hCrg
  have hF := (le_max_left _ _ : max 2 (2 * (d : ℝ) + 2) ≤ F).trans hC1
  have hC1pos := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left _ _).trans hF)
  obtain ⟨Ced, hCed, heq⟩ := exists_cedos_stepOneC1_eq d Citer (k + 1) hCfl hF
    ((le_max_left _ _).trans ((le_max_right _ _).trans hC1))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hC1))
  obtain ⟨γ₀, hγ₀, hreg⟩ := exists_rootClauseBGammaFacts d
    (C := max C0 Ccap) (Cann := Cann) (Cind := Cind) (C1 := C1) (Crg := Crg)
    hc (hC0.trans_le (le_max_left _ _)) hCann (by linarith only [hCind]) hC1pos hCrg
  refine ⟨γ₀, hγ₀, ?_⟩
  intro M hM hγ θ hθ hθ₁
  have hfact := hreg M hM hγ
  obtain ⟨Ecap, _, _, hstate⟩ := hind M hfact.regimeInd
  have regime {c : ℝ} (hc : 0 < c) (hle : c ≤ max C0 Ccap) :
      M.gamma ≤ c⁻¹ * Disorder.cstar M ^ (10 : ℕ) :=
    hfact.regimeC.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hc hle) (by positivity))
  have hθlt : θ < 1 := by
    have hh := mul_pos hCrg (Real.sqrt_pos.mpr M.shellPrefix.gamma_pos)
    linarith only [hh, hθ₁]
  have hsmall := hfact.smallEp θ hθ hθ₁
  rw [← heq] at hsmall
  have ha := hbase Ced hCed M 0 Ecap (hstate 0) hfact.ltHalf
    (regime hC0 (le_max_left _ _)) (regime hCcap (le_max_right _ _))
    hfact.regimeAnn hfact.le256 θ hθ hθlt hsmall 0 le_rfl
  filter_upwards [ha, literalScaleWindows_ae_eq M (stepOneDelta C1 θ)] with ω hω hEq
  intro n hlen hwin v hv b hnb hb ξ A hξ D u h hu hh hg hbound
  have hA := (vecNorm_nonneg ξ).trans hξ
  have hδ := stepOneDelta_mem ((le_max_left _ _).trans hF) hθ hθlt
  have hp : RootWindowPayload M (stepOneC1 d Ced 1 Citer (k + 1)) θ n 0 ω :=
    heq.symm ▸ rootWindowPayload_of_goodScaleWindows hδ hlen (hEq n 0 ▸ hwin)
  have hhalf : HolderSeminormBoundOn D (1 / 2) (vecNorm ξ) h.grad := by
    intro y _ w _
    rw [hh, hh, sub_self, norm_zero]
    exact mul_nonneg (vecNorm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hsup : ∀ y ∈ D, ‖h.grad y‖ ≤ (3 : ℝ) ^ ((0 : ℤ) / (2 : ℝ)) * vecNorm ξ := by
    intro y _
    rw [hh]
    have hn' : ‖ξ‖ ≤ vecNorm ξ := HilbertVec.norm_le_norm_ofVec ξ
    simpa only [Int.cast_zero, zero_div, Real.rpow_zero, one_mul] using hn'
  have hr := hω 0 n v le_rfl hlen hv hp u h 0 0 (vecNorm ξ) le_rfl (vecNorm_nonneg _)
    hu (holderSeminormBoundOn_zero D (1 / 2) le_rfl) hhalf hsup hg b 0 hnb hb le_rfl
  have hdataG : edFinalDataG M (edBoundaryCbd d Cb C0 k) (0 * stepFourGagliardoConst d stepOneS) 0 = 0 := by
    simp [edFinalDataG, edFinalKgTop]
  have hdataH : edBoundaryDataHPrinted d Cb C0 k (vecNorm ξ) 0 ≤ B * vecNorm ξ := by
    rw [edBoundaryDataHPrinted_eq_boundaryCWH_mul, edFinalDataOscG]
    norm_num
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (vecNorm_nonneg _)
  rw [hdataG, zero_add, neg_zero, zpow_zero, one_mul] at hr
  have hp := ivpre_grid_point u (show triadicLatticePoint n v ∈ D from hv) hA hCosc
    (hdataH.trans (mul_le_mul_of_nonneg_left hξ (le_max_left _ _))) hbound hr
  exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)
    (Real.rpow_nonneg (by norm_num) _))

/-- Step 6 for the affine Dirichlet problem, including lattice centres adjacent
to the boundary. The outer oscillation is bounded by the essential sup norm. -/
theorem ivpre_affineGrid_belowDepth (d : ℕ) [NeZero d] :
    ∃ (floor C : ℝ) (kFloor : ℕ), 2 ≤ floor ∧ 0 < C ∧ 11 ≤ kFloor ∧
      ∀ C1 : ℝ, floor ≤ C1 → ∀ cstar Crg : ℝ, 0 < cstar → 0 < Crg →
        ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
          (hP : ShellLaw d γ cstar P), γ ≤ γ₀ →
          ∀ (ν : {v : ℝ // 0 < v}) (θ : ℝ), 0 < θ → θ ≤ 1 - Crg * Real.sqrt γ →
          ∀ kC : ℕ, kFloor ≤ kC →
          P.toMeasure (literalCutoffDepthEvent hP ν C1 θ 0 0) = 1 →
          ∀ᵐ ω ∂P.toMeasure, ∀ (ξ : Vec d) (A : ℝ), vecNorm ξ ≤ A →
            let D := openCubeSet (originCube d 0)
            let a := coeffField ν.1 0 ω
            ∀ (u h : H1Function D), IsDirichletSolutionOn a (originCube d 0) u h 0 →
              (∀ x, h.grad x = ξ) → HasGradientOn D h.toFun h.grad →
              (∀ᵐ x ∂volume.restrict D, |u.toFun x| ≤ A) →
              GridOscillation 0 0 (closure (openCube 0 ((3 : ℝ) ^ (0 : ℤ)))) u.toFun θ
                (literalCutoffDepth hP ν C1 θ kC 0 0 ω) (C * A) := by
  obtain ⟨floor, C, kFloor, hfloor, hC, hkFloor, hbase⟩ := ivpre_grid_cutoff d
  refine ⟨floor, C, kFloor, hfloor, hC, hkFloor, ?_⟩
  intro C1 hC1 cstar Crg hc hCrg
  obtain ⟨γ₀, hγ₀, hbase⟩ := hbase C1 hC1 cstar Crg hc hCrg
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ P hP hγ ν θ hθ hθ₁ kC hkC hE
  let M := CoarseObservables.cutoffABKModel P hP ν
  filter_upwards [ae_literalCutoffDepth_signed hP ν C1 θ 0 0 hE (hbase M (CoarseObservables.cutoffABKModel_cstar P hP ν) hγ θ hθ hθ₁)] with ω hω
  obtain ⟨hω, hp⟩ := hω
  have hjreg := cutoff_mem_omegaReg_of_signed_translate
    (literal_signed_translate_mem_omegaReg hP ν C1 θ 0 0 ω hω true)
  let η := Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos ⟨ω, hjreg⟩
  have hη : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos
      ⟨if true then ShellField.translateSequence (0 : Vec d) ω
        else ShellField.negateSequence (ShellField.translateSequence 0 ω),
        literal_signed_translate_mem_omegaReg hP ν C1 θ 0 0 ω hω true⟩ = η := by
    apply Subtype.ext
    change ShellField.translateSequence 0 ω = ω
    funext l
    rw [ShellField.translateSequence_apply, ShellField.translate_zero]
  have hp0 := hp true
  dsimp only at hp0
  rw [hη] at hp0
  intro ξ A hξ D a u h hu hh hg hbound n hn z hz _ hzD b hnb hb
  obtain ⟨v, rfl⟩ := (gridholder_mem_lattice_iff_exists_index 0 z n).mp hz
  let z := triadicLatticePoint n v
  have hQ : openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ)) = D := by
    rw [← gridholder_cubeSetAt_eq_openCube]
    exact Algsuperdiff.Section5.Support.cubeSetAt_zero_eq_openCubeSet _
  have hz' : z ∈ D := by rwa [zero_add, hQ] at hzD
  have hv : v ∈ latticeCubeSet d n 0 := hz'
  have hk11 : 11 ≤ kC := by omega
  have hwin := literalCutoffDepth_windows hP ν C1 θ kC hk11 0 n 0 ω hω hn true
  change LiteralScaleWindows M (stepOneDelta C1 θ) n 0 _ at hwin
  rw [hη] at hwin
  have hlen := literalCutoffDepth_window_length hP ν C1 θ kC hk11 0 n 0 ω hω hn
  have ha' : a.toFun = (Cutoff.coefficientCutoff M.nu 0 η).toCoeffField := by
    have hgood : Cutoff.LowerTailGood ω := Gauge.lowerTailGood_of_omegaReg M.shellPrefix.gamma_pos ⟨ω, hjreg⟩
    unfold a coeffField
    rw [dite_eq_left hgood]
    rfl
  have hsol : IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu 0 η).toCoeffField
      (originCube d 0) u h 0 := ha' ▸ hu
  have hp := hp0 n hlen hwin v hv b hnb hb ξ A hξ u h hsol hh hg hbound
  rw [gridholder_oscillation_translate_stepThreeWindow]
  simp only [Int.cast_zero, sub_zero, zero_sub]
  have hfun : (fun x ↦ u.toFun (x + 0)) = u.toFun := funext fun x ↦ by rw [add_zero]
  change normalizedCubeOscillation (truncatedWindow z 0 b) (fun x ↦ u.toFun (x + 0)) ≤ _
  rw [hfun]
  exact hp

end IntermittentField
