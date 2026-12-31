module

public import AnomalousScaling.TwoLevel.B12.ResponseGradient
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.TwoLevel.B12.ShellCentering
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Fresh.Fresh.SpatialAverage
import AnomalousScaling.Common.SubGaussian.Hoeffding
import AnomalousScaling.TwoLevel.B12.FreshAverage
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms

/-!
# Pointwise moments of the gradient of the upper response

The continuous gradient is the sum of the independent centred shell
gradients. Hoeffding supplies the square root of the band length.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- The continuous matrix of gradients of the upper-band response, with one column per
boundary direction. -/
@[expose] noncomputable def upperBandGradient (M : ABKModel d) (b : Vec d) (L m : ℤ)
    (ω : ℤ → ShellField d) (x : Vec d) : Mat d :=
  (sigmaBar M L)⁻¹ • ∑ k ∈ Finset.Ioc L m, Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x

theorem measurable_upperBandGradient_apply (M : ABKModel d) (b : Vec d) (L m : ℤ)
    (r s : Fin d) :
    let Ω := ℤ → ShellField d
    let G : MeasurableSpace Ω :=
      ⨆ j ∈ Set.Ioc L m, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
    Measurable[G.prod inferInstance] fun p : Ω × Vec d ↦ upperBandGradient M b L m p.1 p.2 r s := by
  intro Ω G
  let hU := cube_isDomain b m
  have hm (k : ℤ) (hk : k ∈ Finset.Ioc L m) :
      Measurable[G.prod inferInstance] fun p : Ω × Vec d ↦ Fresh.oneShellMatrix hU (p.1 k) p.2 r s := by
    have hk' : Measurable[G] fun ω : Ω ↦ ω k :=
      Measurable.of_comap_le (le_iSup_of_le k (le_iSup_of_le (Finset.mem_Ioc.1 hk : k ∈ Set.Ioc L m) le_rfl))
    have ht : Measurable[G.prod inferInstance] fun p : Ω × Vec d ↦ (p.2, p.1 k) :=
      measurable_snd.prodMk (hk'.comp measurable_fst)
    have h := (Fresh.measurable_uncurry_oneShellMatrix_apply hU r s).comp ht
    exact h
  simp only [upperBandGradient, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact (Finset.measurable_fun_sum _ hm).const_mul _

private theorem psi2Norm_independent_sum_le_uniform {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hi : iIndepFun X μ) (s : Finset ι) (hX : ∀ i ∈ s, Measurable (X i))
    (h0 : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i ∈ s, psi2Norm (X i) μ ≤ ENNReal.ofReal B) :
    psi2Norm (fun ω ↦ ∑ i ∈ s, X i ω) μ ≤ ENNReal.ofReal (√(48 * s.card) * B) := by
  have hs := psi2Norm_sum_sq_le_of_iIndepFun hi s (fun i hi ↦ (hX i hi).aemeasurable) h0
  have he : 48 * ∑ i ∈ s, psi2Norm (X i) μ ^ 2 ≤ ENNReal.ofReal (√(48 * s.card) * B) ^ 2 := by
    refine (mul_le_mul_right (Finset.sum_le_sum fun i hi ↦ pow_le_pow_left' (hb i hi) 2) _).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_pow hB,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 48),
      ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  simpa only [ENNReal.rpow_two] using hs.trans he

/-- Before using the diffusivity estimate, each entry has the natural upper-shell
sub-Gaussian scale. -/
theorem exists_psi2Norm_upperBandGradient_apply_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (b : Vec d) (L m : ℤ), L ≤ m → ∀ r s : Fin d, ∀ x ∈ cube b m,
      psi2Norm (fun ω : ℤ → ShellField d ↦ upperBandGradient M b L m ω x r s) M.P.toMeasure ≤
        ENNReal.ofReal (C * (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m) * √((m - L : ℤ) : ℝ)) := by
  obtain ⟨K, hK, h⟩ := Fresh.exists_psi2Norm_oneShellMatrix_le d
  refine ⟨√48 * K, by positivity, ?_⟩
  intro M γ cstar hM b L m hLm r s x hx
  let hU := cube_isDomain b m
  let σ := sigmaBar M L
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let X (k : ℤ) (ω : ℤ → ShellField d) := Fresh.oneShellMatrix hU (ω k) x r s
  have hX (k : ℤ) : Measurable (X k) :=
    (Fresh.measurable_oneShellMatrix hU hx r s).comp (ShellField.measurable_shellCoordinate k)
  have hi : iIndepFun X M.P.toMeasure := M.shellPrefix.independent.comp
    (fun _ j ↦ Fresh.oneShellMatrix hU j x r s) fun _ ↦ Fresh.measurable_oneShellMatrix hU hx r s
  have h0 (k : ℤ) : ∫ ω, X k ω ∂M.P.toMeasure = 0 := by
    refine integral_of_odd_shell_eq_zero M k
      (Fresh.measurable_oneShellMatrix hU hx r s).stronglyMeasurable fun j ↦ ?_
    simp only [Fresh.oneShellMatrix_negate, Matrix.neg_apply]
  have hb (k : ℤ) (hk : k ∈ Finset.Ioc L m) :
      psi2Norm (X k) M.P.toMeasure ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (γ * m)) := by
    refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans
      ((h M γ cstar hM k m b x hx).trans ?_)
    · rw [Real.norm_eq_abs, Real.norm_of_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _)]
      exact Book.Ch02.abs_entry_le_matrixOperatorNorm (Fresh.oneShellMatrix hU (ω k) x) r s
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ?_ hγ.le)) hK.le)
      exact_mod_cast (Finset.mem_Ioc.1 hk).2
  have hs := psi2Norm_independent_sum_le_uniform hi (Finset.Ioc L m)
    (fun k _ ↦ hX k) (fun k _ ↦ h0 k) (by positivity) hb
  have hcount : ((Finset.Ioc L m).card : ℝ) = ((m - L : ℤ) : ℝ) := by
    rw [Int.card_Ioc]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 hLm)
  change psi2Norm (fun ω : ℤ → ShellField d ↦ upperBandGradient M b L m ω x r s) M.P.toMeasure ≤ _
  rw [show (fun ω : ℤ → ShellField d ↦ upperBandGradient M b L m ω x r s) =
      fun ω ↦ σ⁻¹ • ∑ k ∈ Finset.Ioc L m, X k ω from by
        funext ω
        simp only [upperBandGradient, Matrix.smul_apply, Matrix.sum_apply, X, σ],
      psi2Norm_const_smul, abs_of_nonneg (inv_nonneg.2 hσ.le)]
  refine (mul_le_mul_right hs _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), hcount, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48)]
  congr 1
  ring

/-- The upper-band gradient is the spatial representative of the gradient of `twoPsi`. -/
theorem twoPsi_gradient_ae_eq_upperBandGradient (M : ABKModel d) (n L m : ℤ)
    (hLm : L ≤ m) (ξ : Vec d) :
    let b := latticePt n (0 : Fin d → ℤ)
    ∀ᵐ ω ∂M.P.toMeasure,
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (twoPsi M n L m ω ξ)) =ᵐ[volume.restrict (cube b m)]
        fun x ↦ matVecMul (upperBandGradient M b L m ω x) ξ := by
  intro b
  let U := cube b m
  let σ := sigmaBar M L
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  let a : CoeffField d := fun _ ↦ σ • (1 : Mat d)
  let ha : IsUniformlyElliptic U a := const_isUniformlyElliptic hσ U
  let w (j : ShellField d) := solutionZeroTrace U (cube_isDomain b m) a ha 0
    ((memLp_twoLevel_shell_mulVec j (memLp_two_const_cube b m ξ)).toLp _)
  let G (j : ShellField d) := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w j))
  filter_upwards [twoPsi_ae_eq_shell_sum M n L m hLm ξ] with ω hω
  change twoPsi M n L m ω ξ = ∑ k ∈ Finset.Ioc L m, w (ω k) at hω
  rw [hω, map_sum, map_sum]
  have hae : ∀ᵐ x ∂volume.restrict U, ∀ k : ℤ, G (ω k) x =
      σ⁻¹ • matVecMul (Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x) ξ :=
    ae_all_iff.2 fun k ↦ twoLevel_shellResponse_gradient_ae hσ (ω k) ξ
  refine (Lp.coeFn_fun_finsetSum (Finset.Ioc L m) (fun k ↦ G (ω k))).trans ?_
  filter_upwards [hae] with x hx
  simp only [hx, upperBandGradient, smul_matVecMul, ← Finset.smul_sum]
  congr 1
  exact (Matrix.sum_mulVec (Finset.Ioc L m) (fun k ↦ Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x) ξ).symm

/-- The inner average of the upper-band gradient is the fresh matrix. -/
theorem blockFresh_ae_eq_upperBandAverage (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) :
    let b := latticePt n (0 : Fin d → ℤ)
    let I := cube (latticePt n i.1.1) (L - 2)
    ∀ᵐ ω ∂M.P.toMeasure, blockFresh M hs i ω = volumeAverageMat I (upperBandGradient M b L m ω) := by
  intro b I
  let hI := subcube_subset_cube (x := 0) (k := L) (k' := L - 2) (by omega) hs.2.2 (by simpa using i.2.1)
  have : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (latticePt n i.1.1) (L - 2)).2.1.measure_lt_top.ne
  filter_upwards [Fresh.freshMatrix_eq_sum_oneShellMatrix M] with ω hω
  have h := hω b m (m - L).toNat I hI
  have he : m - ((m - L).toNat : ℤ) = L := by omega
  change blockFresh M hs i ω = _ at h
  simp only [he] at h
  rw [h]
  ext r s
  simp only [upperBandGradient, volumeAverageMat, volumeAverage, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hi (k : ℤ) : IntegrableOn (fun x ↦ Fresh.oneShellMatrix (cube_isDomain b m) (ω k) x r s) I :=
    ((Fresh.memLp_oneShellMatrix (cube_isDomain b m) (ω k) r s).mono_measure
      (Measure.restrict_mono hI.2.1 le_rfl)).integrable one_le_two
  rw [integral_const_mul, integral_finsetSum _ (fun k _ ↦ hi k), ← Finset.mul_sum]
  ring

/-- Entries of the upper-band gradient average are measurable in the upper band. -/
theorem measurable_upperBandAverage_apply (M : ABKModel d) (b : Vec d) (L m : ℤ)
    (I : Set (Vec d)) (r s : Fin d) :
    let Ω := ℤ → ShellField d
    let G : MeasurableSpace Ω :=
      ⨆ j ∈ Set.Ioc L m, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
    Measurable[G] fun ω : Ω ↦ volumeAverageMat I (upperBandGradient M b L m ω) r s := by
  intro Ω G
  have h := (measurable_upperBandGradient_apply M b L m r s).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict I)
  change Measurable[G] fun ω : Ω ↦ (volume I).toReal⁻¹ *
    ∫ x in I, upperBandGradient M b L m ω x r s
  exact h.measurable.const_mul _

private theorem psi2Norm_twoLevel_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    psi2Norm (fun ω ↦ X ω - Y ω) μ ≤ psi2Norm X μ + psi2Norm Y μ := by
  have he : psi2Norm (fun ω ↦ -Y ω) μ = psi2Norm Y μ :=
    psi2Norm_congr_norm_ae (.of_forall fun _ ↦ norm_neg _)
  have h := psi2Norm_add_le (Y := fun ω ↦ -Y ω) hX
  rw [he] at h
  simpa only [sub_eq_add_neg] using h

omit [NeZero d] in
private theorem psi2Norm_volumeAverage_and_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Set (Vec d)} (hI0 : 0 < volume I)
    (hIt : volume I ≠ ⊤) {F : Ω × Vec d → ℝ} (hF : Measurable F) {U : Set (Vec d)}
    (hIm : MeasurableSet I) (hIU : I ⊆ U) (hint : ∀ ω, IntegrableOn (fun x ↦ F (ω, x)) I)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ U, psi2Norm (fun ω ↦ F (ω, x)) μ ≤ ENNReal.ofReal B) :
    let T (ω : Ω) := volumeAverage I (fun x ↦ F (ω, x))
    psi2Norm T μ ≤ ENNReal.ofReal (2 * B) ∧
      ∀ x ∈ U, psi2Norm (fun ω ↦ F (ω, x) - T ω) μ ≤ ENNReal.ofReal (2 * B) := by
  intro T
  let ν := normalizedVolumeMeasureOn I
  let := isProbabilityMeasure_normalizedVolumeMeasureOn hI0.ne' hIt
  classical
  -- extend the pointwise bound off `I` by zero
  let F' : Ω × Vec d → ℝ := (Prod.snd ⁻¹' I).indicator F
  have hae (ω : Ω) : (fun x ↦ F (ω, x)) =ᵐ[ν] fun x ↦ F' (ω, x) :=
    Measure.smul_absolutelyContinuous.ae_le ((ae_restrict_mem hIm).mono fun x hx ↦
      (Set.indicator_of_mem (show (ω, x) ∈ Prod.snd ⁻¹' I from hx) F).symm)
  have he : (fun ω ↦ ∫ x, F' (ω, x) ∂ν) = T := funext fun ω ↦
    (integral_congr_ae (hae ω)).symm.trans (integral_normalizedVolumeMeasureOn I _)
  have hT : psi2Norm T μ ≤ ENNReal.ofReal B := by
    refine he ▸ Fresh.psi2Norm_spatialAverage_le μ ν (hF.indicator (measurable_snd hIm))
      (fun ω ↦ ?_) hB fun x ↦ ?_
    · exact ((hint ω).smul_measure (ENNReal.inv_ne_top.2 hI0.ne')).congr (hae ω)
    · by_cases hx : x ∈ I
      · have h' : (fun ω ↦ F' (ω, x)) = fun ω ↦ F (ω, x) := funext fun ω ↦
          Set.indicator_of_mem (show (ω, x) ∈ Prod.snd ⁻¹' I from hx) F
        exact h' ▸ h x (hIU hx)
      · have h' : (fun ω ↦ F' (ω, x)) = fun _ ↦ (0 : ℝ) := funext fun ω ↦
          Set.indicator_of_notMem (show (ω, x) ∉ Prod.snd ⁻¹' I from hx) F
        rw [h', psi2Norm_zero]
        exact zero_le
  have h2 : ENNReal.ofReal B + ENNReal.ofReal B = ENNReal.ofReal (2 * B) := by
    rw [two_mul, ENNReal.ofReal_add hB hB]
  refine ⟨hT.trans (h2 ▸ le_self_add), fun x hx ↦ ?_⟩
  have hxM : Measurable (fun ω : Ω ↦ F (ω, x)) := hF.comp measurable_prodMk_right
  exact (psi2Norm_twoLevel_sub_le (Y := T) hxM.aestronglyMeasurable).trans
    ((add_le_add (h x hx) hT).trans_eq h2)

/-- An upper-band gradient average and its difference from a point value have the same
sub-Gaussian scale as a point value. -/
theorem exists_psi2Norm_upperBandAverage_apply_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (b : Vec d) (L m : ℤ), L ≤ m →
      ∀ (I : Set (Vec d)), MeasurableSet I → I ⊆ cube b m → 0 < volume I →
      ∀ r s : Fin d, let T (ω : ℤ → ShellField d) := volumeAverageMat I (upperBandGradient M b L m ω) r s
        psi2Norm T M.P.toMeasure ≤
          ENNReal.ofReal (C * (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m) * √((m - L : ℤ) : ℝ)) ∧
        ∀ x ∈ cube b m, psi2Norm (fun ω ↦ upperBandGradient M b L m ω x r s - T ω) M.P.toMeasure ≤
          ENNReal.ofReal (C * (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m) * √((m - L : ℤ) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_upperBandGradient_apply_le d
  refine ⟨2 * C, by positivity, ?_⟩
  intro M γ cstar hM b L m hLm I hIm hIU hI0 r s T
  let Ω := ℤ → ShellField d
  let G : MeasurableSpace Ω :=
    ⨆ j ∈ Set.Ioc L m, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
  have hG : G ≤ (MeasurableSpace.pi : MeasurableSpace Ω) := iSup₂_le fun j _ ↦
    (measurable_pi_apply j).comap_le
  let : MeasurableSpace Ω := MeasurableSpace.pi
  have hIt : volume I ≠ ⊤ := ne_top_of_le_ne_top
    (cube_isDomain b m).2.1.measure_lt_top.ne (measure_mono hIU)
  have hm : Measurable[MeasurableSpace.pi.prod inferInstance]
      (fun p : Ω × Vec d ↦ upperBandGradient M b L m p.1 p.2 r s) := by
    have hh : @Measurable (Ω × Vec d) Ω (MeasurableSpace.pi.prod inferInstance) G Prod.fst :=
      (measurable_id'' hG).comp measurable_fst
    exact (measurable_upperBandGradient_apply M b L m r s).comp (hh.prodMk measurable_snd)
  let B : ℝ := C * (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m) * √((m - L : ℤ) : ℝ)
  have hB : 0 ≤ B := by
    have := (Annealed.sigmaBar M L).2
    dsimp only [B]
    positivity
  have hint (ω : Ω) : IntegrableOn (fun x ↦ upperBandGradient M b L m ω x r s) I := by
    have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hIt
    simp only [upperBandGradient, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact (integrable_finsetSum _ fun k _ ↦
      ((Fresh.memLp_oneShellMatrix (cube_isDomain b m) (ω k) r s).mono_measure
        (Measure.restrict_mono hIU le_rfl)).integrable one_le_two).const_mul _
  have hh := psi2Norm_volumeAverage_and_sub_le (μ := M.P.toMeasure) hI0 hIt hm hIm hIU hint hB
    (h M γ cstar hM b L m hLm r s)
  have he : 2 * B = 2 * C * (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m) * √((m - L : ℤ) : ℝ) := by
    dsimp only [B]
    ring
  rw [← he]
  exact hh

end AnomalousScaling.TwoLevel
