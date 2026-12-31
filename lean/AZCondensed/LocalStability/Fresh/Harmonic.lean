module

public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInteriorHess
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicInteriorGradient
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.OscillationDecayAverage
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue

/-! # Interior derivative bounds for the harmonic comparison

The interior estimate used in the proof of Lemma 7.1 of the paper follows by Weyl's lemma and the
two ABK interior derivative estimates on Euclidean balls contained in the larger cube.
-/

public section

open Homogenization MeasureTheory Metric Set Filter InnerProductSpace
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal Laplacian

namespace AZCondensed.LocalStability

variable {d : ℕ}

private theorem fresh_cube_eq_ball [NeZero d] (x : Vec d) (i : ℤ) :
    cube x i = ball x ((3 : ℝ) ^ i / 2) := by
  ext y
  rw [AZCondensed.Prelim.mem_cube_iff_coord, mem_ball,
    dist_pi_lt_iff (by positivity : 0 < (3 : ℝ) ^ i / 2)]
  simp only [Real.dist_eq]
  rw [show (1 / 2 : ℝ) * (3 : ℝ) ^ i = (3 : ℝ) ^ i / 2 by ring]

private theorem fresh_mean_abs_le_normalizedL2 {V : Set (Vec d)}
    {u : Vec d → ℝ} (hV : volume V ≠ ⊤) (hVpos : 0 < (volume V).toReal)
    (hu : MemLp u 2 (volume.restrict V)) :
    volumeAverage V (fun y ↦ |u y|) ≤ normalizedL2On V u := by
  let μ := volume.restrict V
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hV.lt_top⟩
  have h1 : IntegrableOn u V := hu.integrable (by norm_num)
  have h2 : IntegrableOn (fun x ↦ u x ^ 2) V := hu.integrable_sq
  have hh := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.sq_volumeAverage_abs_sub_le_meanSquareDeviationOn
    (f := u) (c := 0) hV hVpos (by simpa only [sub_zero] using h1)
    (by simpa only [sub_zero] using h2)
  have heq : Book.Ch01.meanSquareDeviationOn V u 0 = normalizedL2On V u ^ 2 := by
    rw [normalizedL2On_sq, Book.Ch01.meanSquareDeviationOn]
    simp only [sub_zero]
  rw [heq] at hh
  simp only [sub_zero] at hh
  exact le_of_sq_le_sq hh (normalizedL2On_nonneg _ _)

/-- The harmonic interior derivative bounds used in the proof of the local
comparison (the proof of Lemma 7.1). A single smooth representative on the inner cube controls the
Euclidean gradient and Hessian there by the normalized oscillation on the surrounding cube. -/
theorem exists_harmonic_inner_cube_derivatives (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (h : H1Function (cube x (i + 1))),
      IsWeaklyHarmonicOn (cube x (i + 1)) h →
      ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
        v =ᵐ[volume.restrict (cube x i)] h.toFun ∧
        euclideanGradient v =ᵐ[volume.restrict (cube x i)] h.grad ∧
        ∀ y ∈ cube x i, ∀ c : ℝ,
          ‖HilbertVec.ofVec (euclideanGradient v y)‖ +
            (3 : ℝ) ^ i *
              ‖fderiv ℝ (fderiv ℝ (v ∘ (toEuc.symm :
                EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖ ≤
          C * (3 : ℝ) ^ (-i) * normalizedL2On (cube x (i + 1))
            (fun z ↦ h.toFun z - c) := by
  obtain ⟨C₁, hC₁, HG⟩ := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.exists_interior_gradient_bound
    (d := d) (NeZero.pos d)
  obtain ⟨C₂, hC₂, HH⟩ := interiorSecondDerivEstimateL2 d
  let V := Book.Ch01.euclideanUnitBallVolume d
  have hV : 0 < V := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.euclideanUnitBallVolume_pos d
  let P := Real.sqrt ((12 : ℝ) ^ d / V)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  let C := 1 + (4 * (d : ℝ) * C₁ + 16 * C₂) * P
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x i h hh
  let s := (3 : ℝ) ^ i
  have hs : 0 < s := by dsimp [s]; positivity
  let Q := cube x (i + 1)
  let W := ball x s
  have hQ : Q = ball x (3 * s / 2) := by
    rw [show Q = cube x (i + 1) from rfl, fresh_cube_eq_ball, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    simp [s, mul_comm]
  have hQopen : IsOpen Q := hQ ▸ isOpen_ball
  have hWi : cube x i ⊆ W := by
    rw [fresh_cube_eq_ball]
    exact ball_subset_ball (by dsimp [s]; linarith)
  have hWQ : W ⊆ Q := hQ ▸ ball_subset_ball (by linarith)
  have hinner : W ⊆ innerRegion Q (s / 4) := by
    intro y hy z hz
    rw [hQ, mem_ball]
    have hy' : dist y x < s := hy
    have hz' : dist z y ≤ s / 4 := hz
    exact (dist_triangle z y x).trans_lt (by linarith)
  obtain ⟨v, hv, hhar, hae⟩ := exists_harmonicRepresentative_on hQopen hh
    (show 0 < s / 4 by positivity) measurableSet_ball hinner
  have hrep := hae.filter_mono (ae_mono (Measure.restrict_mono_set _ hWi))
  have : IsFiniteMeasure (volumeMeasureOn (cube x i)) := ⟨by
    change volume.restrict (cube x i) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hWi).trans_lt measure_ball_lt_top⟩
  have hsmall : IsOpen (cube x i) := by rw [fresh_cube_eq_ball]; exact isOpen_ball
  have hgradrep := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.ae_eq_euclideanGradient_of_ae_eq_of_contDiff
    hsmall (hWi.trans hWQ) h (hv.of_le (by simp)) hrep
  refine ⟨v, hv, hrep, hgradrep, ?_⟩
  intro y hy c
  have hy' : dist y x < s / 2 := by rwa [fresh_cube_eq_ball, mem_ball] at hy
  let r := s / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let B := euclideanBall y r
  have hBW : B ⊆ W :=
    (euclideanBall_subset_metricBall hr).trans (ball_subset_ball' (by dsimp [r]; linarith))
  have hBQ := hBW.trans hWQ
  have hharB : HarmonicOnNhd (v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))
      (ball (toEuc y) (s / 2)) := by
    apply hhar.mono
    intro z hz
    refine ⟨toEuc.symm z, ?_, toEuc.apply_symm_apply z⟩
    have hball : toEuc.symm z ∈ euclideanBall y (s / 2) :=
      (mem_euclideanBall_toEuc_iff (toEuc.symm z) y (by positivity : 0 < s / 2)).1 (by simpa using hz)
    exact (ball_subset_ball' (by linarith : s / 2 + dist y x ≤ s))
      (euclideanBall_subset_metricBall (by positivity) hball)
  have hvolQ : (volume Q).toReal = (3 * s) ^ d := by
    rw [show Q = cube x (i + 1) from rfl, AZCondensed.Prelim.volume_cube_toReal,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    simp [s, mul_comm]
  have hvolB : (volume B).toReal = r ^ d * V :=
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.volume_euclideanBall_toReal y hr
  have hvolQpos : 0 < (volume Q).toReal := by rw [hvolQ]; positivity
  have hvolBpos : 0 < (volume B).toReal := by rw [hvolB]; positivity
  have hratio : Real.sqrt ((volume Q).toReal / (volume B).toReal) = P := by
    rw [hvolQ, hvolB]
    congr 1
    dsimp [r, P]
    rw [mul_pow, div_pow]
    field_simp
    rw [← mul_pow]
    norm_num
  have hvolQfin : volume Q ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hvolQpos
    exact (lt_irrefl _ hvolQpos)
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvolQfin.lt_top⟩
  have hmem : MemLp (fun z ↦ h.toFun z - c) 2 (volume.restrict Q) :=
    h.memL2.sub (memLp_const c)
  have heq : (fun z ↦ v z - c) =ᵐ[volume.restrict B] (fun z ↦ h.toFun z - c) :=
    (hae.filter_mono (ae_mono (Measure.restrict_mono_set _ hBW))).sub EventuallyEq.rfl
  have hmemB : MemLp (fun z ↦ h.toFun z - c) 2 (volume.restrict B) :=
    hmem.mono_measure (Measure.restrict_mono_set _ hBQ)
  have hvB : MemLp (fun z ↦ v z - c) 2 (volume.restrict B) := (memLp_congr_ae heq).2 hmemB
  have hnorm : normalizedL2On B (fun z ↦ v z - c) ≤
      P * normalizedL2On Q (fun z ↦ h.toFun z - c) := by
    rw [Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae heq]
    simpa only [hratio] using normalizedL2On_le_of_subset hBQ hvolQpos hvolBpos hmem.integrable_sq
  have hmean := fresh_mean_abs_le_normalizedL2 (Book.Ch01.volume_euclideanBall_ne_top y r)
    hvolBpos hvB
  have hΔ : ∀ z ∈ B, euclideanCoordLaplacian (fun w ↦ v w - c) z = 0 := by
    intro z hz
    have hz' : toEuc z ∈ ball (toEuc y) (s / 2) :=
      ball_subset_ball (show r ≤ s / 2 by dsimp [r]; linarith)
        ((mem_euclideanBall_toEuc_iff z y hr).2 hz)
    have hhar' := harmonicOnNhd_sub_const hharB c
    have hzero := (hhar' (toEuc z) hz').2.self_of_nhds
    rw [← laplacian_comp_toEuc_symm_apply ((hv.sub contDiff_const).of_le (by simp))]
    exact hzero
  have hcoord (j : Fin d) : |euclideanCoordDeriv j v y| ≤
      C₁ / r * normalizedL2On B (fun z ↦ v z - c) := by
    have hgrad := HG (fun z ↦ v z - c) (hv.sub contDiff_const) r hr y hΔ j
    rw [euclideanCoordDeriv_sub hv contDiff_const, show euclideanCoordDeriv j (fun _ ↦ c) y = 0 by
      simp [euclideanCoordDeriv], sub_zero] at hgrad
    have heqmean : (∫ z in B, |v z - c|) / (volume B).toReal =
        volumeAverage B (fun z ↦ |v z - c|) := by
      rw [volumeAverage, div_eq_mul_inv, mul_comm]
    rw [heqmean] at hgrad
    exact hgrad.trans (mul_le_mul_of_nonneg_left hmean (by positivity))
  have hgrad : ‖HilbertVec.ofVec (euclideanGradient v y)‖ ≤
      d * (C₁ / r * normalizedL2On B (fun z ↦ v z - c)) := by
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pi_norm_le_iff_of_nonneg
      (by have := normalizedL2On_nonneg B (fun z ↦ v z - c); positivity)).2
      (fun j ↦ hcoord j)
  have hhess := HH (v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))
    (toEuc y) c hr (by dsimp [r]; linarith : r < s / 2) hharB
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hhess
  have heqdev : Real.sqrt (Book.Ch01.meanSquareDeviationOn B
      ((v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d)) ∘ toEuc) c) =
      normalizedL2On B (fun z ↦ v z - c) := by
    rw [Book.Ch01.meanSquareDeviationOn, normalizedL2On]
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [heqdev] at hhess
  have hgrad' := mul_le_mul_of_nonneg_left hnorm
    (show 0 ≤ (d : ℝ) * (C₁ / r) by positivity)
  have hhess' := mul_le_mul_of_nonneg_left hnorm
    (show 0 ≤ s * (C₂ * r⁻¹ * r⁻¹) by positivity)
  have hsum : ‖HilbertVec.ofVec (euclideanGradient v y)‖ +
      s * ‖fderiv ℝ (fderiv ℝ (v ∘ (toEuc.symm :
        EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖ ≤
      (d * (C₁ / r) + s * (C₂ * r⁻¹ * r⁻¹)) *
        (P * normalizedL2On Q (fun z ↦ h.toFun z - c)) := by
    rw [add_mul]
    apply add_le_add
    · rw [← mul_assoc] at hgrad
      exact hgrad.trans hgrad'
    · have hhh := mul_le_mul_of_nonneg_left hhess hs.le
      rw [← mul_assoc] at hhh
      exact hhh.trans hhess'
  change _ ≤ C * (3 : ℝ) ^ (-i) * _
  rw [zpow_neg]
  have hEq : (d * (C₁ / r) + s * (C₂ * r⁻¹ * r⁻¹)) * P =
      ((4 * (d : ℝ) * C₁ + 16 * C₂) * P) * s⁻¹ := by
    dsimp [r]
    field_simp
    ring
  rw [← mul_assoc, hEq] at hsum
  refine hsum.trans ?_
  dsimp only [C]
  have hn := normalizedL2On_nonneg Q (fun z ↦ h.toFun z - c)
  gcongr
  linarith

end AZCondensed.LocalStability
