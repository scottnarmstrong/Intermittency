module

public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Prelim.Defs.Size
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.TwoLevel.WindowAB.Top
import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.eq_coarseSlope_iff
import AnomalousScaling.Frozen.subcube_subset_cube

/-!
# The size of the remainder on the grandchild

AZ proof of Theorem 9.2(c) (`09-two-levels.tex:581-591`): with `𝔡 = (Y₁ + 𝔇)|ξ|`, the descent to
the grandchild, the bound `|F(W', Σξ, 0; a_{L'}) - ℓ_{Σξ}| ≤ |Σξ| χ_{W'}` and the forcing bounds
give `𝒩_{W'}(w'[ξ]; g'[ξ]) ≤ Y'|ξ|`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form AnomalousScaling.LocalStability
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {U : Set (Vec d)}

private theorem two_c_cubeOscillation_congr {l : ℤ} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict U] g) : cubeOscillation U l f = cubeOscillation U l g := by
  have ha : volumeAverage U f = volumeAverage U g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  unfold cubeOscillation normalizedL2On volumeAverage
  unfold volumeAverage at ha
  rw [ha]
  congr 3
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

private theorem two_c_sizeDelta_congr (σ : ℤ → ℝ) (l : ℤ) {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict U] g) : sizeDelta σ l U f = sizeDelta σ l U g := by
  have : holderHalfSeminorm U f = holderHalfSeminorm U g :=
    iInf_congr fun g' ↦ iInf_congr_Prop ⟨fun H ↦ H.trans h, fun H ↦ H.trans h.symm⟩ fun _ ↦ rfl
  rw [sizeDelta, sizeDelta, this]

/-- The mean minimizes the distance to constants. -/
private theorem two_c_cubeOscillation_le {l : ℤ} (hU : IsBox U l) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (c : ℝ) :
    cubeOscillation U l f ≤ (3 : ℝ) ^ (-l) * normalizedL2On U fun x ↦ f x - c := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (zpow_pos three_pos _).le
  have hvol := hU.volume_toReal_pos
  set a := volumeAverage U f with ha
  have hfa : Integrable (fun x ↦ f x - a) (volume.restrict U) :=
    (hf.integrable one_le_two).sub (integrable_const a)
  have h0 : ∫ x in U, (f x - a) = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const a), setIntegral_const,
      smul_eq_mul, ha, volumeAverage, measureReal_def, mul_inv_cancel_left₀ hvol.ne', sub_self]
  have hsq : Integrable (fun x ↦ (f x - a) ^ 2) (volume.restrict U) :=
    (hf.sub (memLp_const a)).integrable_sq
  have hsplit : ∫ x in U, (f x - c) ^ 2 =
      (∫ x in U, (f x - a) ^ 2) + ∫ _ in U, (a - c) ^ 2 := by
    have h1 : ∀ x, (f x - c) ^ 2 = ((f x - a) ^ 2 + 2 * (a - c) * (f x - a)) + (a - c) ^ 2 :=
      fun x ↦ by ring
    simp only [h1]
    rw [integral_add (hsq.fun_add (hfa.const_mul _)) (integrable_const _),
      integral_add hsq (hfa.const_mul _), integral_const_mul, h0, mul_zero, add_zero]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
  rw [hsplit]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

private theorem two_c_unit [NeZero d] (v : Vec d) :
    ∃ e : Vec d, vecNorm e = 1 ∧ v = vecNorm v • e := by
  rcases eq_or_ne (vecNorm v) 0 with h | h
  · refine ⟨basisVec 0, ?_, ?_⟩
    · refine (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 ?_
      rw [vecNorm_sq_eq_vecNormSq]
      simp [vecNormSq, vecDot, basisVec, Pi.single_apply]
    · have h2 : vecNormSq v = 0 := by
        rw [← vecNorm_sq_eq_vecNormSq, h, sq, mul_zero]
      unfold vecNormSq vecDot at h2
      have h3 : ∀ j, v j = 0 := fun j ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (v k))).1 h2 j
          (Finset.mem_univ j)
        exact mul_self_eq_zero.1 this
      rw [h, zero_smul]
      exact funext h3
  · have hpos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) h.symm
    refine ⟨(vecNorm v)⁻¹ • v, ?_, (smul_inv_smul₀ h v).symm⟩
    have h2 : vecNormSq ((vecNorm v)⁻¹ • v) = 1 := by
      have : vecNormSq ((vecNorm v)⁻¹ • v) = ((vecNorm v)⁻¹) ^ 2 * vecNormSq v := by
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this, ← vecNorm_sq_eq_vecNormSq, ← mul_pow, inv_mul_cancel₀ h, one_pow]
    refine (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 ?_
    rw [vecNorm_sq_eq_vecNormSq, h2]

/-- The affine-data solution with datum `v` differs from `ℓ_v` by at most `|v| χ`. -/
private theorem two_c_affine_defect [NeZero d] {K : ℝ} (M : ABKModel d)
    (z : Vec d) (l : ℤ) (ω : ℤ → ShellField d)
    (HK : ∀ (e : Vec d), vecNorm e = 1 → ∀ u : H1Function (cube z l),
      IsDivFormWeakSolutionOn (coeffField M.nu l ω) (cube z l) u 0 →
      (∃ w : H10Function (cube z l), w.toH1Function.toFun =ᵐ[volume.restrict (cube z l)]
        fun x ↦ u.toFun x - vecDot e x) →
      (3 : ℝ) ^ (-l) * normalizedL2On (cube z l) (fun x ↦ u.toFun x - vecDot e x) ≤ K)
    (v : Vec d) :
    ∃ r : Vec d → ℝ, MemLp r 2 (volume.restrict (cube z l)) ∧
      (solutionFun (cube z l) (cube_isDomain _ l) (coeffField M.nu l ω)
          (coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain _ l).2.1) v 0
        =ᵐ[volume.restrict (cube z l)] fun x ↦ vecDot v x + r x) ∧
      (3 : ℝ) ^ (-l) * normalizedL2On (cube z l) r ≤ vecNorm v * K := by
  set hD := cube_isDomain z l
  set a := coeffField M.nu l ω
  set ha : IsUniformlyElliptic (cube z l) a :=
    coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain _ l).2.1
  obtain ⟨e, he, hv⟩ := two_c_unit v
  set t := vecNorm v with ht
  have ht0 : 0 ≤ t := vecNorm_nonneg v
  obtain ⟨u, ⟨ψ, hψ⟩, hu, -, heq⟩ := Weighted.exists_h1_of_isWeakSolution
    (isOpenBoundedConvexDomain_cube z l) ((eq_solution_iff _ hD a ha e 0 _).1 rfl)
  have heq₀ : IsDivFormWeakSolutionOn a (cube z l) u 0 := by
    refine isDivFormWeakSolutionOn_def.2 fun φ ↦ (heq φ).trans (congrArg Neg.neg ?_)
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube z l))] with x hx
    rw [hx]
  have hbc : ∃ w : H10Function (cube z l), w.toH1Function.toFun =ᵐ[volume.restrict (cube z l)]
      fun x ↦ u.toFun x - vecDot e x :=
    ⟨ψ, .of_forall fun x ↦ by rw [hψ]; exact (add_sub_cancel_left _ _).symm⟩
  have hbound := HK e he u heq₀ hbc
  have hψm : MemLp (fun x ↦ u.toFun x - vecDot e x) 2 (volume.restrict (cube z l)) := by
    refine ψ.toH1Function.memL2.ae_eq (.of_forall fun x ↦ ?_)
    rw [hψ]
    exact (add_sub_cancel_left _ _).symm
  refine ⟨fun x ↦ t * (u.toFun x - vecDot e x), hψm.const_mul t, ?_, ?_⟩
  · have hzero : solutionZeroTrace (cube z l) hD a ha 0 0 = 0 := by
      have h := Model.solutionZeroTrace_smul_add hD ha 1 0 0 0 0
      simp only [one_smul, add_zero] at h
      exact left_eq_add.1 h
    have hlin : solutionZeroTrace (cube z l) hD a ha v 0 =
        t • solutionZeroTrace (cube z l) hD a ha e 0 := by
      have h := Model.solutionZeroTrace_smul_add hD ha t e 0 0 0
      simp only [add_zero, smul_zero, hzero] at h
      rwa [← hv] at h
    unfold solutionFun
    rw [hlin, map_smul]
    filter_upwards [Lp.coeFn_smul t (ZeroTraceSobolev.toL2
      (solutionZeroTrace (cube z l) hD a ha e 0)), hu] with x h1 h2
    have h3 : vecDot v x = t * vecDot e x := by
      conv_lhs => rw [hv]
      simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
    ring
  · rw [normalizedL2On_const_mul, abs_of_nonneg ht0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hbound ht0

/-- The forcings `g[ξ]` and `g'[ξ]` are square integrable on the child and the grandchild. -/
theorem two_c_memL2 [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemVectorL2 (cube (latticePt n i.1.1) L) (twoG M n L m i.1.1 ω ξ) ∧
      MemVectorL2 (cube (latticePt n i.1.2) L') (twoG' M hs i ω ξ) := by
  have hWD : cube (latticePt n i.1.1) L ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  have hVW : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L :=
    (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have hW := isOpenBoundedConvexDomain_cube (latticePt n i.1.1) L
  obtain ⟨Fu, Fw, hu, hw, -⟩ := pairings_exists_two_level_rep M hs i hWD ω ξ hW le_rfl
  have hg : MemVectorL2 (cube (latticePt n i.1.1) L) (twoG M n L m i.1.1 ω ξ) :=
    band_forcing_memL2 hW ω m L (Fu.memL2.ae_eq hu) _
  have hres := Measure.restrict_mono (μ := volume) hVW le_rfl
  exact ⟨hg, (hg.mono_measure hres).add (band_forcing_memL2
    (isOpenBoundedConvexDomain_cube _ L') ω L L' ((Fw.memL2.ae_eq hw).mono_measure hres) _)⟩

/-- **The size on the grandchild** (`09:581-591`). At a fixed `ω`: from the bounds of part (a) for
`Y₁`, `𝔇`, `𝔇'` and of the descent for `Y^♭`, `Y^♯`, the pair `(w'[ξ], g'[ξ])` has size at most
`Y'|ξ|`. The constant `K` is that of the whole-domain estimate for affine data. -/
theorem two_c_size [NeZero d] (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ABKModel d) (n L' L m : ℤ) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
      (i : pairIndex d n L' L m), L' + 4 ≤ L → ∀ γ Cδ a Cd : ℝ, 0 < γ → 1 ≤ a → Cd ≤ a →
      0 ≤ Cδ → (3 : ℝ) ^ (-((7 / 8 - γ) * ((L - L' : ℤ) : ℝ))) ≤ Real.sqrt γ →
      ∀ (ω : ℤ → ShellField d) (Y₁ DD DD' Yf Ys : ℝ≥0∞),
      let Wz := cube (latticePt n i.1.1) L
      let W' := cube (latticePt n i.1.2) L'
      let decay := fun (top l : ℤ) ↦
        ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((top - l : ℤ) : ℝ))))
      -- part (a)
      (∀ ξ : Vec d,
        normalizedSize (sigmaBar M) Cδ L Wz (twoW M hs i ω ξ) (twoG M n L m i.1.1 ω ξ) ≤
            Y₁ * ENNReal.ofReal (vecNorm ξ) ∧
          ∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ Wz →
            sizeDelta (sigmaBar M) l (cube x l) (twoG M n L m i.1.1 ω ξ) ≤
              DD * ENNReal.ofReal (vecNorm ξ) * decay L l) →
      (∀ (f : H1Function Wz) (g₀ : Vec d → Vec d) (𝔡 : ℝ≥0∞),
        MemVectorL2 Wz g₀ → IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz f g₀ →
        (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ Wz →
          sizeDelta (sigmaBar M) l (cube x l) g₀ ≤ 𝔡 * decay L l) →
        ∀ (x : Vec d) (l : ℤ), l ≤ L' → cube x l ⊆ W' →
          sizeDelta (sigmaBar M) l (cube x l)
              (fun y ↦ (f y - volumeAverage W' f) • bandForcing ω L L' y) ≤
            DD' * (ENNReal.ofReal (cubeOscillation (cube (latticePt n i.1.2) (L' + 1)) (L' + 1)
              f) + 𝔡) * decay L' l) →
      -- the descent
      ∀ c : ℤ,
      (∀ (f : H1Function Wz) (g₀ : Vec d → Vec d) (𝔡 : ℝ),
        cubeOscillation Wz L f.toFun ≤ 𝔡 →
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz f g₀ →
        (∀ (x : Vec d) (l : ℤ), cube x l ⊆ Wz → l ≤ L →
          sizeDelta (sigmaBar M) l (cube x l) g₀ ≤
            ENNReal.ofReal (𝔡 * (3 : ℝ) ^ (-((7 / 8 - γ) * ((L - l : ℤ) : ℝ))))) →
        (∀ l ∈ Set.Icc L' (L - 3),
          ENNReal.ofReal (cubeOscillation (cube (latticePt n i.1.2) l) l f.toFun +
              (sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
                normalizedL2On (cube (latticePt n i.1.2) l) fun y ↦ vecNorm (f.grad y)) ≤
            Yf * ENNReal.ofReal 𝔡) ∧
        ENNReal.ofReal (affineExcessScaled L' W' f.toFun) ≤
          (ENNReal.ofReal (Cd * Real.sqrt γ) + Ys) * ENNReal.ofReal 𝔡) →
      let e := ENNReal.ofReal (cubeError M (1 / 16) (latticePt n i.1.2) L' L' ω)
      ∀ ξ : Vec d,
        normalizedSize (sigmaBar M) Cδ L' W' (twoW' M hs i ω ξ) (twoG' M hs i ω ξ) ≤
          ((ENNReal.ofReal (a * Real.sqrt γ) + Ys +
                ENNReal.ofReal K * (Yf * (e + 2 * (e * e)))) * (Y₁ + DD) +
              ENNReal.ofReal Cδ *
                (ENNReal.ofReal (a * Real.sqrt γ) * DD + DD' * (Yf * (Y₁ + DD) + DD))) *
            ENNReal.ofReal (vecNorm ξ) := by
  obtain ⟨K, hK, Htop⟩ := exists_two_window_top_defect d hd
  refine ⟨14 * K, by positivity, ?_⟩
  intro M n L' L m hs i hL γ Cδ a Cd hγ ha hCd hCδ hdec ω Y₁ DD DD' Yf Ys Wz W' decay hA hA'
    c hdesc e ξ
  set t := ENNReal.ofReal (vecNorm ξ) with ht
  set A := ENNReal.ofReal (a * Real.sqrt γ) with hAdef
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos (zero_lt_one.trans_le ha)
    (Real.sqrt_pos.2 hγ))).ne'
  by_cases htop : (Y₁ + DD) * t = ⊤
  · rcases ENNReal.mul_eq_top.1 htop with ⟨-, htt⟩ | ⟨hZ, ht0⟩
    · exact absurd htt ENNReal.ofReal_ne_top
    · rw [hZ, ENNReal.mul_top (by simp [hA0]), top_add, ENNReal.top_mul ht0]
      exact le_top
  set δ := ((Y₁ + DD) * t).toReal with hδ
  have hδ' : ENNReal.ofReal δ = (Y₁ + DD) * t := ENNReal.ofReal_toReal htop
  -- the representative of `w` on the child
  obtain ⟨-, ⟨F, hF, hFeq⟩, -⟩ := two_level_remainders d M n L' L m hs i ω ξ
  have hWD : Wz ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  have hVW : W' ⊆ Wz := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have hbox : IsBox W' L' := isBox_cube _ L'
  have hosc : cubeOscillation Wz L F.toFun ≤ δ := by
    rw [two_c_cubeOscillation_congr hF, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hδ']
    exact (le_self_add.trans (hA ξ).1).trans (mul_le_mul' le_self_add le_rfl)
  have hg : ∀ (x : Vec d) (l : ℤ), cube x l ⊆ Wz → l ≤ L →
      sizeDelta (sigmaBar M) l (cube x l) (twoG M n L m i.1.1 ω ξ) ≤
        ENNReal.ofReal (δ * (3 : ℝ) ^ (-((7 / 8 - γ) * ((L - l : ℤ) : ℝ)))) := by
    intro x l hx hl
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hδ']
    exact ((hA ξ).2 x l hl hx).trans (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl)
  obtain ⟨hflat, hex⟩ := hdesc F _ δ hosc hFeq hg
  rw [hδ'] at hflat hex
  have hflat' : ∀ l ∈ Set.Icc L' (L - 3),
      ENNReal.ofReal (cubeOscillation (cube (latticePt n i.1.2) l) l F.toFun) ≤
        Yf * ((Y₁ + DD) * t) := by
    intro l hl
    refine (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ?_)).trans (hflat l hl)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Annealed.sigmaBar M c).2.le _)
      (Real.sqrt_nonneg _)) (normalizedL2On_nonneg _ _)
  -- the slope on the grandchild
  have hFW : MemLp F.toFun 2 (volume.restrict W') :=
    F.memL2.mono_measure (Measure.restrict_mono hVW le_rfl)
  set S := matVecMul (coarseSlope M hs i ω) ξ with hS
  have hslope : S = affineSlope W' hbox.affineDomain (hFW.toLp F.toFun) := by
    have h := (eq_coarseSlope_iff M hs i ω _).1 rfl ξ
    have hcl : coarseCorrection M hs i ω ξ = hFW.toLp F.toFun := by
      refine Lp.ext ((coarseCorrection_ae_eq_twoW M hs i ω ξ).trans
        (Filter.EventuallyEq.trans ?_ hFW.coeFn_toLp.symm))
      have hFw : F.toFun =ᵐ[volume.restrict W'] twoW M hs i ω ξ :=
        ae_restrict_of_ae_restrict_of_subset hVW hF
      exact hFw.symm
    rw [hcl] at h
    exact h
  obtain ⟨c₀, hmin⟩ := affineMinimizer_toLp hbox.affineDomain hFW
  rw [← hslope] at hmin
  set N := cubeOscillation W' L' F.toFun with hN
  have hN0 : 0 ≤ N := mul_nonneg (zpow_pos three_pos _).le (normalizedL2On_nonneg _ _)
  have hSN : vecNorm S ≤ 14 * N := by
    have h := (two_pyth hbox hFW hmin).1
    have h2 := sq_nonneg (affineExcessScaled L' W' F.toFun)
    have h3 := sq_nonneg N
    rw [← hN] at h
    refine (sq_le_sq₀ (vecNorm_nonneg S) (by positivity)).1 ?_
    rw [vecNorm_sq_eq_vecNormSq]
    linarith only [h, h2, h3]
  -- the affine-data solution on the grandchild
  set E := cubeError M (1 / 16) (latticePt n i.1.2) L' L' ω with hE
  have hE0 : 0 ≤ E := by
    rw [hE, two_window_cubeError_self]
    exact homogErrorS_nonneg (by norm_num) ..
  have HK : ∀ (v : Vec d), vecNorm v = 1 → ∀ u : H1Function W',
      IsDivFormWeakSolutionOn (coeffField M.nu L' ω) W' u 0 →
      (∃ w : H10Function W', w.toH1Function.toFun =ᵐ[volume.restrict W']
        fun x ↦ u.toFun x - vecDot v x) →
      (3 : ℝ) ^ (-L') * normalizedL2On W' (fun x ↦ u.toFun x - vecDot v x) ≤
        K * E * (1 + 2 * E) := by
    intro v hv u hu hbc
    rw [hE, two_window_cubeError_self]
    exact Htop _ L' _ (coeffField_isUniformlyElliptic M.nu_pos L' ω (isBox_cube _ L').isBounded)
      M.nu M.nu_pos (.of_forall fun x ↦ FirstOrder.osa_symmPart_coeffField M.nu L' ω x)
      (sigmaBar M L') (Annealed.sigmaBar M L').2 v hv u hu hbc
  obtain ⟨r, hr, hP, hrb⟩ := two_c_affine_defect M _ L' ω HK S
  -- the oscillation of `w'`
  set R : Vec d → ℝ := fun x ↦ F.toFun x - affineEval c₀ S x with hR
  have hw' : twoW' M hs i ω ξ =ᵐ[volume.restrict W'] fun x ↦ F.toFun x - (vecDot S x + r x) := by
    filter_upwards [hP, ae_restrict_of_ae_restrict_of_subset hVW hF] with x h1 h2
    rw [h2]
    exact congrArg (twoW M hs i ω ξ x - ·) h1
  have hRm : MemLp R 2 (volume.restrict W') := by
    have : IsFiniteMeasure (volume.restrict W') :=
      isFiniteMeasure_restrict.2 hbox.isBounded.measure_lt_top.ne
    have haff : MemLp (affineEval c₀ S) 2 (volume.restrict W') := by
      have hcont : Continuous (affineEval c₀ S) := by
        unfold affineEval vecDot
        fun_prop
      obtain ⟨C, hC⟩ := hbox.isBounded.isCompact_closure.exists_bound_of_continuousOn
        hcont.continuousOn
      exact MemLp.of_bound hcont.aestronglyMeasurable C
        (ae_restrict_of_forall_mem hbox.isDomain.isOpen.measurableSet
          fun x hx ↦ hC x (subset_closure hx))
    exact hFW.sub haff
  have hoscw : cubeOscillation W' L' (twoW' M hs i ω ξ) ≤
      affineExcessScaled L' W' F.toFun + vecNorm S * (K * E * (1 + 2 * E)) := by
    have hfun : (fun x ↦ F.toFun x - (vecDot S x + r x) - c₀) = fun x ↦ R x + -r x := by
      funext x
      simp only [hR, affineEval]
      ring
    have hexR : affineExcessScaled L' W' F.toFun = (3 : ℝ) ^ (-L') * normalizedL2On W' R := by
      rw [affineExcessScaled, ← hmin]
      rfl
    have hm : MemLp (fun x ↦ F.toFun x - (vecDot S x + r x)) 2 (volume.restrict W') := by
      have : IsFiniteMeasure (volume.restrict W') :=
        isFiniteMeasure_restrict.2 hbox.isBounded.measure_lt_top.ne
      refine ((hRm.sub hr).add (memLp_const c₀)).ae_eq (.of_forall fun x ↦ ?_)
      change R x - r x + c₀ = _
      simp only [hR, affineEval]
      ring
    rw [two_c_cubeOscillation_congr hw']
    refine (two_c_cubeOscillation_le hbox hm c₀).trans ?_
    rw [hfun]
    refine (mul_le_mul_of_nonneg_left (normalizedL2On_add_le (g := fun x ↦ -r x) hRm hr.neg)
      (zpow_pos three_pos _).le).trans ?_
    rw [normalizedL2On_neg, mul_add, ← hexR]
    exact add_le_add le_rfl hrb
  have hoscE : ENNReal.ofReal (cubeOscillation W' L' (twoW' M hs i ω ξ)) ≤
      (ENNReal.ofReal (Cd * Real.sqrt γ) + Ys) * ((Y₁ + DD) * t) +
        ENNReal.ofReal (14 * K) * (Yf * ((Y₁ + DD) * t) * (e + 2 * (e * e))) := by
    refine (ENNReal.ofReal_le_ofReal hoscw).trans (ENNReal.ofReal_add_le.trans
      (add_le_add hex ?_))
    have hχ : e + 2 * (e * e) = ENNReal.ofReal (E * (1 + 2 * E)) := by
      change ENNReal.ofReal E + 2 * (ENNReal.ofReal E * ENNReal.ofReal E) = _
      rw [← ENNReal.ofReal_mul hE0, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add hE0 (by positivity)]
      congr 1
      ring
    have hreal : vecNorm S * (K * E * (1 + 2 * E)) ≤ 14 * K * (N * (E * (1 + 2 * E))) := by
      refine (mul_le_mul_of_nonneg_right hSN (by positivity)).trans_eq (by ring)
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hN0, ← hχ]
    exact mul_le_mul' le_rfl
      (mul_le_mul' (hflat' L' ⟨le_rfl, by omega⟩) le_rfl)
  -- the forcing
  have h1 : sizeDelta (sigmaBar M) L' W' (twoG M n L m i.1.1 ω ξ) ≤ DD * t * A := by
    refine ((hA ξ).2 _ L' hs.2.1 hVW).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact hdec.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) ha)
  have h2 : sizeDelta (sigmaBar M) L' W' (fun x ↦
        (twoW M hs i ω ξ x - volumeAverage W' (twoW M hs i ω ξ)) • bandForcing ω L L' x) ≤
      DD' * (Yf * ((Y₁ + DD) * t) + DD * t) := by
    have hFw : F.toFun =ᵐ[volume.restrict W'] twoW M hs i ω ξ :=
      ae_restrict_of_ae_restrict_of_subset hVW hF
    have havg : volumeAverage W' (twoW M hs i ω ξ) = volumeAverage W' F.toFun := by
      unfold volumeAverage
      rw [integral_congr_ae hFw]
    have hcongr : (fun x ↦ (twoW M hs i ω ξ x - volumeAverage W' (twoW M hs i ω ξ)) •
        bandForcing ω L L' x) =ᵐ[volume.restrict W']
        fun y ↦ (F y - volumeAverage W' F) • bandForcing ω L L' y := by
      filter_upwards [hFw] with x hx
      rw [havg, ← hx]
    rw [two_c_sizeDelta_congr _ _ hcongr]
    refine (hA' F _ (DD * t) (two_c_memL2 M hs i ω ξ).1 hFeq
      (fun x l hl hx ↦ (hA ξ).2 x l hl hx) _ L' le_rfl le_rfl).trans ?_
    have hone : decay L' L' = 1 := by
      change ENNReal.ofReal _ = 1
      rw [sub_self, Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one]
    rw [hone, mul_one]
    exact mul_le_mul' le_rfl (add_le_add (hflat' (L' + 1) ⟨by omega, by omega⟩) le_rfl)
  have hforce : sizeDelta (sigmaBar M) L' W' (twoG' M hs i ω ξ) ≤
      DD * t * A + DD' * (Yf * ((Y₁ + DD) * t) + DD * t) :=
    (Prelim.sizeDelta_add_le (sigmaBar M) L' W' (twoG M n L m i.1.1 ω ξ) _).trans (add_le_add h1 h2)
  have hCdA : ENNReal.ofReal (Cd * Real.sqrt γ) ≤ A :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCd (Real.sqrt_nonneg _))
  refine (add_le_add (hoscE.trans (add_le_add (mul_le_mul' (add_le_add hCdA le_rfl) le_rfl)
    le_rfl)) (mul_le_mul' le_rfl hforce)).trans_eq ?_
  ring

end AnomalousScaling.TwoLevel
