module

public import IntermittentField.Inviscid.PreB.Affine
public import AnomalousScaling.Prelim.Defs.Error
public import SpontaneousStochasticity.CutoffRegularity.FiniteEnergy
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.CutoffRegularity.SignedGrid
import SpontaneousStochasticity.CutoffRegularity.DepthProperties
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.FirstOrder.OneShellA.Solutions

/-! # Local energy at scales below the common separation depth -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity Algsuperdiff.Section4.Provider.ExcessDecay
open SpontaneousStochasticity SpontaneousStochasticity.CutoffRegularity
open scoped ENNReal

namespace IntermittentField

private theorem ivpre_energy_readout {d : ℕ} {D W : Set (Vec d)} (u : H1Function D)
    (hWD : W ⊆ D) {ν K B : ℝ} (hν : 0 ≤ ν) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hW0 : volume W ≠ 0) (hWfin : volume W ≠ ∞)
    (h : ENNReal.ofReal (Real.sqrt ν) *
      eLpNorm (fun y ↦ Real.sqrt (vecNormSq (u.grad y))) 2 (normalizedVolumeMeasureOn W)
      ≤ ENNReal.ofReal (K * B)) :
    (∫ y in W, ν * vecNormSq (u.grad y)) ≤ (volume W).toReal * (K * B) ^ 2 := by
  let f := fun y ↦ Real.sqrt (vecNormSq (u.grad y))
  have hf : MemLp f 2 (volume.restrict W) :=
    (memLp_two_sqrt_vecNormSq_grad u).mono_measure (Measure.restrict_mono hWD le_rfl)
  rw [eLpNormTwo_eq_ofReal_normalizedL2On hW0 hWfin hf,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h
  have hr := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hB)).1 h
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg W f)) hr 2
  rw [mul_pow, Real.sq_sqrt hν, normalizedL2On_sq] at hsq
  have he : (fun y ↦ f y ^ 2) = fun y ↦ vecNormSq (u.grad y) :=
    funext fun y ↦ Real.sq_sqrt (vecNormSq_nonneg _)
  rw [he, volumeAverage] at hsq
  have hV : 0 < (volume W).toReal := ENNReal.toReal_pos hW0 hWfin
  rw [integral_const_mul]
  calc
    _ = (volume W).toReal *
        (ν * ((volume W).toReal⁻¹ * ∫ y in W, vecNormSq (u.grad y))) := by
      rw [mul_left_comm _ ν, ← mul_assoc (volume W).toReal, mul_inv_cancel₀ hV.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hV.le

private theorem ivpre_energy_combine {d : ℕ} (u : H1Function (openCubeSet (originCube d 0)))
    {ν s R A α C : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hC : 0 ≤ C) {x : Vec d} (hx : x ∈ openCubeSet (originCube d 0)) (j : ℤ)
    (hglobal : Real.sqrt ν * normalizedL2On (openCubeSet (originCube d 0))
        (fun y ↦ Real.sqrt (vecNormSq (u.grad y))) ≤ Real.sqrt s * R * A)
    (hlocal : let f := fun y ↦ Real.sqrt (vecNormSq (u.grad y))
      let K := C * (3 : ℝ) ^ ((1 - α) * (j : ℝ))
      ENNReal.ofReal (Real.sqrt ν) * eLpNorm f 2 (normalizedVolumeMeasureOn (truncatedWindow x 0 (-j))) ≤
        ENNReal.ofReal K * (ENNReal.ofReal (Real.sqrt ν) *
          eLpNorm f 2 (normalizedVolumeMeasureOn (openCubeSet (originCube d 0))) +
            ENNReal.ofReal (Real.sqrt s * A))) :
    (∫ y in truncatedWindow x 0 (-j), ν * vecNormSq (u.grad y)) ≤
      (2 * C ^ 2) * s * (1 + R ^ 2) * (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) * (j : ℝ)) * A ^ 2 := by
  let D := openCubeSet (originCube d 0)
  let W := truncatedWindow x 0 (-j)
  let f := fun y ↦ Real.sqrt (vecNormSq (u.grad y))
  let K := C * (3 : ℝ) ^ ((1 - α) * (j : ℝ))
  have hK : 0 ≤ K := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hvol : volume D = 1 := by simp [D, volume_openCubeSet_originCube]
  change _ ≤ ENNReal.ofReal K * _ at hlocal
  rw [eLpNormTwo_eq_ofReal_normalizedL2On (by rw [hvol]; exact one_ne_zero)
    (by rw [hvol]; exact ENNReal.one_ne_top) (memLp_two_sqrt_vecNormSq_grad u),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hlocal
  have hloc := hlocal.trans (mul_le_mul_right (add_le_add_left (ENNReal.ofReal_le_ofReal hglobal) _) _)
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hA), ← ENNReal.ofReal_mul hK] at hloc
  let B := Real.sqrt s * R * A + Real.sqrt s * A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hWfin := (volume_truncatedWindow_lt_top x 0 (-j)).ne
  have hWpos := (volume_truncatedWindow_pos (-j) hx).ne'
  have hib := ivpre_energy_readout u (Set.inter_subset_right : W ⊆ D) hν hK hB hWpos hWfin hloc
  have hW : (volume W).toReal ≤ (3 : ℝ) ^ (-(d : ℝ) * (j : ℝ)) := by
    calc
      _ ≤ (ENNReal.ofReal (((3 : ℝ) ^ (-j)) ^ d)).toReal :=
        ENNReal.toReal_mono (by simp) (volume_truncatedWindow_le x 0 (-j))
      _ = _ := by
        rw [ENNReal.toReal_ofReal (pow_nonneg (zpow_nonneg (by norm_num) _) _),
          ← Real.rpow_natCast]
        rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Int.cast_neg]
        congr 1
        ring
  have hBsq : B ^ 2 ≤ 2 * s * (1 + R ^ 2) * A ^ 2 := by
    have hh : (R + 1) ^ 2 ≤ 2 * (1 + R ^ 2) := by nlinarith only [sq_nonneg (R - 1)]
    rw [show B = Real.sqrt s * A * (R + 1) by dsimp [B]; ring, mul_pow, mul_pow, Real.sq_sqrt hs]
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hs (sq_nonneg A))).trans_eq (by ring)
  rw [mul_pow] at hib
  refine hib.trans ((mul_le_mul hW (mul_le_mul_of_nonneg_left hBsq (sq_nonneg K))
    (mul_nonneg (sq_nonneg K) (sq_nonneg B)) (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_)
  dsimp only [K]
  rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 - α) * (j : ℝ))) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  calc
    _ = (2 * C ^ 2) * s * (1 + R ^ 2) *
        ((3 : ℝ) ^ (-(d : ℝ) * (j : ℝ)) * (3 : ℝ) ^ (((1 - α) * (j : ℝ)) * 2)) * A ^ 2 := by
          push_cast
          ring
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 3
      ring

/-- The affine boundary branch of ABK Step 7 at the common literal cutoff depth.
The molecular energy is kept in its normalized form until the volume factor is inserted. -/
theorem ivpre_affineEnergy_belowDepth (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar)
    (floor : ℝ) :
    ∃ C1 CE γ₀ : ℝ, 4 * (d + 1 : ℝ) ≤ C1 ∧ floor ≤ C1 ∧ 0 ≤ CE ∧ 0 < γ₀ ∧
      ∀ {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d γ cstar P), γ ≤ γ₀ →
        ∀ (ν : {v : ℝ // 0 < v}) (α : ℝ), 0 < α → α ≤ 1 - Real.sqrt γ →
        ∀ (kC : ℕ), 11 ≤ kC →
          P.toMeasure (literalCutoffDepthEvent hP ν C1 α 0 0) = 1 →
          ∀ᵐ ω ∂P.toMeasure, ∀ (ξ : Vec d),
            let D := openCubeSet (originCube d 0)
            let a := coeffField ν.1 0 ω
            let s := (effectiveDiffusivity P hP 0 ν : ℝ)
            ∀ (u h : H1Function D), IsDirichletSolutionOn a (originCube d 0) u h 0 →
              (∀ x, h.grad x = ξ) → HasGradientOn D h.toFun h.grad →
              ∀ x ∈ D, ∀ j : ℤ, (literalCutoffDepth hP ν C1 α kC 0 0 ω : ℤ) ≤ j →
                let f := fun y ↦ Real.sqrt (vecNormSq (u.grad y))
                ENNReal.ofReal (Real.sqrt ν) * eLpNorm f 2
                    (normalizedVolumeMeasureOn (truncatedWindow x 0 (-j))) ≤
                  ENNReal.ofReal (CE * (3 : ℝ) ^ ((1 - α) * (j : ℝ))) *
                    (ENNReal.ofReal (Real.sqrt ν) * eLpNorm f 2 (normalizedVolumeMeasureOn D) +
                      ENNReal.ofReal (Real.sqrt s * vecNorm ξ)) := by
  obtain ⟨C1, CE, γ₀, hC1, hfloor, hCE, hγ₀, henergy⟩ :=
    finiteCutoff_energy_of_literalWindows d cstar hc floor
  refine ⟨C1, CE, γ₀, hC1, hfloor, hCE, hγ₀, ?_⟩
  intro γ P hP hγ ν α hα hα₁ kC hkC hE
  let M := CoarseObservables.cutoffABKModel P hP ν
  have hbase := henergy M (CoarseObservables.cutoffABKModel_cstar P hP ν) hγ α hα hα₁ 0
  filter_upwards [ae_literalCutoffDepth_signed hP ν C1 α 0 0 hE hbase] with ω hω
  obtain ⟨hω, hp⟩ := hω
  have hreg := cutoff_mem_omegaReg_of_signed_translate
    (literal_signed_translate_mem_omegaReg hP ν C1 α 0 0 ω hω true)
  let η := Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos ⟨ω, hreg⟩
  have hη : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos
      ⟨if true then ShellField.translateSequence (0 : Vec d) ω
        else ShellField.negateSequence (ShellField.translateSequence 0 ω),
        literal_signed_translate_mem_omegaReg hP ν C1 α 0 0 ω hω true⟩ = η := by
    apply Subtype.ext
    change ShellField.translateSequence 0 ω = ω
    funext k
    rw [ShellField.translateSequence_apply, ShellField.translate_zero]
  have hp0 := hp true
  dsimp only at hp0
  rw [hη] at hp0
  intro ξ D a s u h hu hh hg x hx j hj f
  have hn : -j ≤ (0 : ℤ) - (literalCutoffDepth hP ν C1 α kC 0 0 ω : ℤ) := by omega
  have hwin := literalCutoffDepth_windows hP ν C1 α kC hkC 0 (-j) 0 ω hω hn true
  change LiteralScaleWindows M (stepOneDelta C1 α) (-j) 0 _ at hwin
  rw [hη] at hwin
  have hlen := literalCutoffDepth_window_length hP ν C1 α kC hkC 0 (-j) 0 ω hω hn
  have ha : a.toFun = (Cutoff.coefficientCutoff M.nu 0 η).toCoeffField := by
    unfold a coeffField
    have hgood : Cutoff.LowerTailGood ω := Gauge.lowerTailGood_of_omegaReg M.shellPrefix.gamma_pos ⟨ω, hreg⟩
    rw [dite_eq_left hgood]
    rfl
  have hu' : IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu 0 η).toCoeffField
      (originCube d 0) u h 0 := ha ▸ hu
  have hhalf : HolderSeminormBoundOn D (1 / 2) (vecNorm ξ) h.grad := by
    intro y _ z _
    rw [hh, hh, sub_self, norm_zero]
    exact mul_nonneg (vecNorm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hsup : ∀ y ∈ D, ‖h.grad y‖ ≤ (3 : ℝ) ^ ((0 : ℤ) / (2 : ℝ)) * vecNorm ξ := by
    intro y _
    rw [hh]
    have hn : ‖ξ‖ ≤ vecNorm ξ := HilbertVec.norm_le_norm_ofVec ξ
    simpa only [Int.cast_zero, zero_div, Real.rpow_zero, one_mul] using hn
  have hb := (hp0 (-j) hlen hwin 0 le_rfl u h 0 0 (vecNorm ξ) hu'
    (holderSeminormBoundOn_zero D (1 / 2) le_rfl) hhalf hsup hg x hx).1
  simp only [Int.cast_zero, Int.cast_neg, zero_div, sub_neg_eq_add, zero_add,
    mul_zero, ENNReal.ofReal_zero, add_zero] at hb
  have hσ : (Annealed.sigmaBar M 0 : ℝ) = s :=
    congrArg Subtype.val (CoarseObservables.effectiveDiffusivity_eq_sigmaBar P hP 0 ν).symm
  rw [hσ, show Real.rpow 3 0 = 1 from Real.rpow_zero 3, mul_one] at hb
  exact hb

/-- Lemma 7.1(iv). The localized molecular energy of the affine solution is
integrable and decays with exponent `d - 2 + 2 * α` below the separation depth.
The tolerance can be chosen above the floor of the affine Hölder estimate. -/
theorem ivpre_cellEnergy (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) (floor : ℝ) :
    ∃ C1 C : ℝ, 2 ≤ C1 ∧ floor ≤ C1 ∧ 0 < C ∧
      ∀ kC : ℕ, 11 ≤ kC → ∃ Ctail : ℝ, 1 ≤ Ctail ∧
        ∀ Creg : ℝ, Ctail ≤ Creg →
        ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
          ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar,
            let hP := ivbridge_shellLaw M hM hc
            ∀ (ν : {v : ℝ // 0 < v}) (α : ℝ), 0 < α → α ≤ 1 - Creg * Real.sqrt γ →
              ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
                let D := cube (0 : Vec d) 0
                let a := coeffField ν.1 0 ω
                let ha := coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1
                let grad := solutionGrad D (cube_isDomain 0 0) a ha ξ 0
                let σ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0
                let R := 1 + 2 * homogErrorS (1 / 16) 1 0 0 a σ
                let X := literalCutoffDepth hP ν C1 α kC 0 0 ω
                ∀ x ∈ D, ∀ j : ℤ, (X : ℤ) ≤ j →
                  let W := cube x (-j) ∩ D
                  IntegrableOn (fun y ↦ ν.1 * vecNormSq (grad y)) W ∧
                    ∫ y in W, ν.1 * vecNormSq (grad y) ≤
                      C * σ * (1 + R ^ 2) * (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) * (j : ℝ)) *
                        vecNormSq ξ := by
  obtain ⟨C1, CE, γE, hC1, hfloor, hCE, hγE, henergy⟩ :=
    ivpre_affineEnergy_belowDepth d cstar hc floor
  have hC1' : 2 ≤ C1 := by linarith only [hC1, Nat.cast_nonneg (α := ℝ) d]
  refine ⟨C1, max 1 (2 * CE ^ 2), hC1', hfloor, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro kC hkC
  obtain ⟨Ctail, hCtail, hdepth⟩ := literalCutoffDepth_properties d cstar hc kC hkC C1 hC1'
  refine ⟨Ctail, hCtail, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γD, hγD, hγ32, _, hdepth⟩ := hdepth Creg hCreg
  refine ⟨min γE γD, lt_min hγE hγD, (min_le_right _ _).trans hγ32, ?_⟩
  intro γ _ hsmall M hM hP ν α hα hα₁
  obtain ⟨_, hE, _, _, _⟩ := hdepth hP (hsmall.trans (min_le_right _ _)) ν α hα hα₁ 0 0
  have hα' : α ≤ 1 - Real.sqrt γ := by
    simpa only [one_mul] using alphaRange_of_mono_const (hCtail.trans hCreg) hα₁
  filter_upwards [henergy hP (hsmall.trans (min_le_left _ _)) ν α hα hα' kC hkC hE] with ω hω
  intro ξ D a ha grad σ R X
  obtain ⟨u, h, hsol, hval, hξ, hclass, _, hgrad⟩ := ivpre_affineDirichlet ν ω ξ
  have hcub := cube_zero_eq (d := d) 0
  let Q := openCubeSet (originCube d 0)
  have hσ : 0 < σ := (Annealed.sigmaBar _ _).2
  have hR : 0 ≤ R := add_nonneg zero_le_one
    (mul_nonneg (by norm_num) (homogErrorS_nonneg (by norm_num) ..))
  have hI : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hQ : rotCube (1 : Mat d) 0 0 = Q := (compare_rotCube_one 0 0).trans hcub
  have hcompare (v : H1Function (rotCube (1 : Mat d) 0 0))
      (hv : IsDivFormWeakSolutionOn a (rotCube 1 0 0) v 0)
      (hb : ∃ w : H10Function (rotCube (1 : Mat d) 0 0),
        w.toH1Function.toFun =ᵐ[volume.restrict (rotCube (1 : Mat d) 0 0)]
          fun y ↦ v.toFun y - vecDot ξ y) :
      Real.sqrt (volumeAverage (rotCube (1 : Mat d) 0 0)
        fun y ↦ vecDot (v.grad y) (matVecMul (a y) (v.grad y))) ≤ R * (Real.sqrt σ * vecNorm ξ) :=
    compare_energy_affine_le hI ((compare_rotCube_one 0 0).symm ▸ ha) hσ ξ v hv hb (by norm_num)
  rw [hQ] at hcompare
  obtain ⟨w, hw, _⟩ := hsol.hasZeroTraceDifferenceOn
  have hbc : ∃ v : H10Function Q,
      v.toH1Function.toFun =ᵐ[volume.restrict Q] fun y ↦ u.toFun y - vecDot ξ y :=
    ⟨w, .of_forall fun x ↦ by
      change _ = u.toFun x - vecDot ξ x
      rw [hw, hval, add_sub_cancel_left]⟩
  have hc0 := hcompare u hsol.isDivFormWeakSolutionOn hbc
  have hsym : ∀ᵐ y ∂volume.restrict Q, symmPart (a y) = ν.1 • (1 : Mat d) :=
    .of_forall (FirstOrder.osa_symmPart_coeffField ν.1 0 ω)
  rw [compare_sqrt_energy ν.2.le hsym] at hc0
  have hglobal : Real.sqrt ν * normalizedL2On Q (fun y ↦ Real.sqrt (vecNormSq (u.grad y))) ≤
      Real.sqrt σ * R * vecNorm ξ := by
    unfold normalizedL2On
    simp only [Real.sq_sqrt (vecNormSq_nonneg _)]
    exact hc0.trans_eq (by ring)
  intro x hx j hj W
  have hxQ : x ∈ Q := by
    change x ∈ openCubeSet (originCube d 0)
    rwa [← hcub]
  have hW : W = truncatedWindow x 0 (-j) := by
    change cube x (-j) ∩ cube 0 0 = _
    rw [truncatedWindow, hcub, cube]
    rfl
  have hsub : W ⊆ Q := hW ▸ Set.inter_subset_right
  have hloc := hω ξ u h hsol hξ hclass x hxQ j hj
  rw [← ivbridge_sigmaBar_eq M hP 0 ν] at hloc
  have hbound := ivpre_energy_combine u ν.2.le hσ.le hR (vecNorm_nonneg _) hCE hxQ j hglobal hloc
  have hg := ae_restrict_of_ae_restrict_of_subset hsub hgrad
  have he : (fun y ↦ ν.1 * vecNormSq (u.grad y)) =ᵐ[volume.restrict W]
      fun y ↦ ν.1 * vecNormSq (grad y) := hg.mono fun _ hy ↦ congrArg (fun q ↦ ν.1 * vecNormSq q) hy
  have hi : IntegrableOn (fun y ↦ ν.1 * vecNormSq (u.grad y)) Q := by
    apply Integrable.const_mul _ ν.1
    unfold vecNormSq vecDot
    exact integrable_finsetSum _ fun i _ ↦ (u.grad_memL2 i).integrable_mul (u.grad_memL2 i)
  refine ⟨(hi.mono_set hsub).congr he, ?_⟩
  rw [← integral_congr_ae he, hW, ← vecNorm_sq_eq_vecNormSq]
  exact hbound.trans (by
    gcongr
    exact le_max_right _ _)

end IntermittentField
