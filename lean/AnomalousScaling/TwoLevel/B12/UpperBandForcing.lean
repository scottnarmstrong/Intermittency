module

public import AnomalousScaling.TwoLevel.B12.UpperBandGradient
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Common.SubGaussian.Moments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# The upper-band forcing vectors

The tested vectors are the fresh boundary slope and the continuously
represented gradient minus its average on the child's inner cube.
-/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian
open scoped ENNReal Real

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem eLpNorm'_vecNorm_le_card_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Vec d} {q : ℝ} (hq : 1 ≤ q)
    (hf : ∀ i, Measurable fun ω ↦ f ω i) {B : ℝ≥0∞}
    (hB : ∀ i, eLpNorm' (fun ω ↦ f ω i) q μ ≤ B) :
    eLpNorm' (fun ω ↦ vecNorm (f ω)) q μ ≤ d * B := by
  let X (i : Fin d) (ω : Ω) := |f ω i|
  have hX (i : Fin d) : Measurable (X i) := continuous_abs.measurable.comp (hf i)
  have hn (i : Fin d) : eLpNorm' (X i) q μ = eLpNorm' (fun ω ↦ f ω i) q μ := by
    have hh := eLpNorm'_norm_rpow (μ := μ) (fun ω ↦ f ω i) q 1 one_pos
    simpa only [X, Real.norm_eq_abs, Real.rpow_one, mul_one, ENNReal.rpow_one] using hh
  have hsum := eLpNorm'_sum_le (μ := μ) (s := Finset.univ) (f := X)
    (fun i _ ↦ (hX i).aestronglyMeasurable) hq
  refine (eLpNorm'_mono_ae (zero_le_one.trans hq) (.of_forall fun ω ↦ ?_)).trans hsum |>.trans ?_
  · rw [Real.norm_of_nonneg (vecNorm_nonneg _), Finset.sum_apply, Real.norm_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg (f ω i))]
    exact chain_vecNorm_le_sum (f ω)
  · simp only [hn]
    exact (Finset.sum_le_sum fun i _ ↦ hB i).trans_eq (by simp)

private theorem measurable_upperBandForcing_columns (M : ABKModel d) (b : Vec d) (L m : ℤ)
    (I : Set (Vec d)) (s : Fin d) :
    let Ω := ℤ → ShellField d
    let G : MeasurableSpace Ω :=
      ⨆ j ∈ Set.Ioc L m, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
    let T (ω : Ω) := matVecMul (volumeAverageMat I (upperBandGradient M b L m ω)) (basisVec s)
    Measurable[G] T ∧
      Measurable[G.prod inferInstance] fun p : Ω × Vec d ↦
        matVecMul (upperBandGradient M b L m p.1 p.2) (basisVec s) - T p.1 := by
  intro Ω G T
  have he (A : Mat d) : matVecMul A (basisVec s) = fun r ↦ A r s :=
    Matrix.mulVec_single_one A s
  constructor
  · simp only [T, he]
    exact measurable_pi_iff.2 fun r ↦ measurable_upperBandAverage_apply M b L m I r s
  · simp only [T, he]
    refine measurable_pi_iff.2 fun r ↦ ?_
    exact (measurable_upperBandGradient_apply M b L m r s).sub
      ((measurable_upperBandAverage_apply M b L m I r s).comp measurable_fst)

/-- Joint measurability and spatial (L^2) of the two forcing vectors. -/
theorem twoLevel_upperBandForcing_measurable_memLp (M : ABKModel d) (b : Vec d) (L m : ℤ)
    (I : Set (Vec d)) (s : Fin d) :
    let Ω := ℤ → ShellField d
    let G : MeasurableSpace Ω :=
      ⨆ j ∈ Set.Ioc L m, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
    let T (ω : Ω) := matVecMul (volumeAverageMat I (upperBandGradient M b L m ω)) (basisVec s)
    let F₀ (p : Ω × Vec d) := basisVec s + T p.1
    let F₁ (p : Ω × Vec d) := matVecMul (upperBandGradient M b L m p.1 p.2) (basisVec s) - T p.1
    Measurable[G.prod inferInstance] F₀ ∧ Measurable[G.prod inferInstance] F₁ ∧
      (∀ ω, MemVectorL2 (cube b m) (fun x ↦ F₀ (ω, x))) ∧
      (∀ ω, MemVectorL2 (cube b m) (fun x ↦ F₁ (ω, x))) := by
  intro Ω G T F₀ F₁
  obtain ⟨hT, hF⟩ := measurable_upperBandForcing_columns M b L m I s
  refine ⟨measurable_const.add (hT.comp measurable_fst), hF,
    fun ω ↦ memLp_two_const_cube b m (basisVec s + T ω), fun ω ↦ ?_⟩
  have hGω : MemVectorL2 (cube b m) (fun x ↦ matVecMul (upperBandGradient M b L m ω x) (basisVec s)) := by
    refine memLp_pi_iff.2 fun r ↦ ?_
    simp only [show ∀ A : Mat d, matVecMul A (basisVec s) r = A r s from
      fun A ↦ congrFun (Matrix.mulVec_single_one A s) r,
      upperBandGradient, Matrix.smul_apply, Matrix.sum_apply]
    exact (memLp_finsetSum _ fun k _ ↦ Fresh.memLp_oneShellMatrix (cube_isDomain b m)
      (ω k) r s).const_smul (sigmaBar M L)⁻¹
  exact hGω.sub (memLp_two_const_cube b m (T ω))

omit [NeZero d] in
private theorem eLpNorm'_basisVec_add_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Vec d} (s : Fin d)
    {q B : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hT : ∀ r, Measurable fun ω ↦ T ω r)
    (hD : ∀ r, eLpNorm' (fun ω ↦ T ω r) q μ ≤ ENNReal.ofReal B) :
    eLpNorm' (fun ω ↦ vecNorm (basisVec s + T ω)) q μ ≤
      ENNReal.ofReal ((d : ℝ) + (d : ℝ) * B) := by
  have hb (r : Fin d) : eLpNorm' (fun _ : Ω ↦ basisVec s r) q μ ≤ 1 := by
    rw [eLpNorm'_eq_lintegral_enorm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
      mul_one_div, div_self (zero_lt_one.trans_le hq).ne', ENNReal.rpow_one]
    simpa only [basisVec_apply] using (show ‖(if r = s then (1 : ℝ) else 0)‖ₑ ≤ 1 by split <;> simp)
  have hpoint (r : Fin d) : eLpNorm' (fun ω ↦ (basisVec s + T ω) r) q μ ≤
      ENNReal.ofReal (1 + B) := by
    rw [ENNReal.ofReal_add zero_le_one hB, ENNReal.ofReal_one]
    exact (eLpNorm'_add_le aestronglyMeasurable_const (hT r).aestronglyMeasurable hq).trans
      (add_le_add (hb r) (hD r))
  refine (eLpNorm'_vecNorm_le_card_mul hq (fun r ↦
    (hT r).const_add (basisVec s r)) hpoint).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  congr 1
  ring

private theorem measurable_upperBandForcing_point (M : ABKModel d) (b : Vec d) (L m : ℤ)
    (I : Set (Vec d)) (s : Fin d) (x : Vec d) :
    Measurable[MeasurableSpace.pi] fun ω : ℤ → ShellField d ↦
      matVecMul (upperBandGradient M b L m ω x) (basisVec s) -
        matVecMul (volumeAverageMat I (upperBandGradient M b L m ω)) (basisVec s) := by
  let Ω := ℤ → ShellField d
  let G : MeasurableSpace Ω :=
    ⨆ j ∈ Set.Ioc L m, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
  have hG : G ≤ (MeasurableSpace.pi : MeasurableSpace Ω) := iSup₂_le fun j _ ↦
    (measurable_pi_apply j).comap_le
  have hmap : @Measurable Ω (Ω × Vec d) MeasurableSpace.pi (G.prod inferInstance)
      (fun ω ↦ (ω, x)) := (measurable_id'' hG).prodMk measurable_const
  let f (p : Ω × Vec d) : Vec d := matVecMul (upperBandGradient M b L m p.1 p.2) (basisVec s) -
    matVecMul (volumeAverageMat I (upperBandGradient M b L m p.1)) (basisVec s)
  have hf : @Measurable (Ω × Vec d) (Vec d) (G.prod inferInstance) inferInstance f :=
    (measurable_upperBandForcing_columns M b L m I s).2
  exact @Measurable.comp Ω (Ω × Vec d) (Vec d) MeasurableSpace.pi (G.prod inferInstance)
    inferInstance f (fun ω ↦ (ω, x)) hf hmap

/-- The moment bounds of AZ 09:506 for the two upper forcing vectors, with the
diffusivity and upper-band length kept explicit. -/
theorem exists_eLpNorm'_upperBandForcing_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (b : Vec d) (L m : ℤ), L ≤ m →
      ∀ (I : Set (Vec d)), MeasurableSet I → I ⊆ cube b m → 0 < volume I →
      ∀ (q : ℝ), 1 ≤ q → ∀ s : Fin d,
      let T (ω : ℤ → ShellField d) := matVecMul (volumeAverageMat I (upperBandGradient M b L m ω)) (basisVec s)
      let A := C * √q * (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m) * √((m - L : ℤ) : ℝ)
      eLpNorm' (fun ω ↦ vecNorm (basisVec s + T ω)) q M.P.toMeasure ≤ ENNReal.ofReal ((d : ℝ) + A) ∧
      ∀ x ∈ cube b m,
        eLpNorm' (fun ω ↦ vecNorm (matVecMul (upperBandGradient M b L m ω x) (basisVec s) - T ω))
          q M.P.toMeasure ≤ ENNReal.ofReal A := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_upperBandAverage_apply_le d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨2 * d * C, by positivity, ?_⟩
  intro M γ cstar hM b L m hLm I hIm hIU hI0 q hq s T A
  let Ω := ℤ → ShellField d
  let G : MeasurableSpace Ω :=
    ⨆ j ∈ Set.Ioc L m, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
  let : MeasurableSpace Ω := MeasurableSpace.pi
  have hG : G ≤ (MeasurableSpace.pi : MeasurableSpace Ω) := iSup₂_le fun j _ ↦
    (measurable_pi_apply j).comap_le
  have hT := (measurable_upperBandForcing_columns M b L m I s).1
  have hTM : Measurable T := hT.mono hG le_rfl
  have hσ := (Annealed.sigmaBar M L).2
  let B := 2 * √q * (C * (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m) * √((m - L : ℤ) : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have he (A : Mat d) (r : Fin d) : matVecMul A (basisVec s) r = A r s :=
    congrFun (Matrix.mulVec_single_one A s) r
  have hD (r : Fin d) : eLpNorm' (fun ω ↦ T ω r) q M.P.toMeasure ≤ ENNReal.ofReal B := by
    simp only [T, he]
    refine (eLpNorm'_le_psi2Norm hq).trans ((mul_le_mul_right (h M γ cstar hM b L m hLm
      I hIm hIU hI0 r s).1 _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hA : (d : ℝ) * B = A := by dsimp only [A, B]; ring
  constructor
  · rw [← hA]
    exact eLpNorm'_basisVec_add_le s hq hB (fun r ↦ (measurable_pi_apply r).comp hTM) hD
  · intro x hx
    let V (ω : Ω) : Vec d := matVecMul (upperBandGradient M b L m ω x) (basisVec s) - T ω
    have hV : Measurable V := measurable_upperBandForcing_point M b L m I s x
    have hpoint (r : Fin d) : eLpNorm' (fun ω ↦ V ω r) q M.P.toMeasure ≤ ENNReal.ofReal B := by
      simp only [V, Pi.sub_apply, T, he]
      refine (eLpNorm'_le_psi2Norm hq).trans ((mul_le_mul_right
        ((h M γ cstar hM b L m hLm I hIm hIU hI0 r s).2 x hx) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
    refine (eLpNorm'_vecNorm_le_card_mul (f := V) hq
      (fun r ↦ (measurable_pi_apply r).comp hV) hpoint).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), hA]

end AnomalousScaling.TwoLevel
