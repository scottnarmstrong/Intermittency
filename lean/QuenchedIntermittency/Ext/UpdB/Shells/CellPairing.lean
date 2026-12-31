module

public import AnomalousScaling.Ext.Readout.Homogenization
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Perturb.CubeResponse

/-! # Pairings of a smooth field with a gradient and a flux on one cell

The duality bound (e.bsA.dual) of `sections/13-bshells.tex` (lines 60–64), on one cube and with
constants which depend only on the dimension. A field which is smooth at the scale of the cube is
paired with a function whose means over the triadic subcubes are controlled by an energy.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped Topology

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The average over an open triadic cube is the average of the averages over its descendants. -/
theorem average_openCubeSet_eq_layer (Q : TriadicCube d) (j : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (openCubeSet Q)) :
    volumeAverage (openCubeSet Q) f =
      descendantsAverage Q j (fun P ↦ volumeAverage (openCubeSet P) f) := by
  have he (P : TriadicCube d) : volumeAverage (openCubeSet P) f = cubeAverage P f :=
    (cubeAverage_eq_inv_cubeVolume_mul_setIntegral_openCubeSet P f).symm ▸ by
      rw [volumeAverage, volume_openCubeSet_toReal]
  simp only [he]
  exact cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j f
    (hf.congr_set_ae (cubeSet_ae_eq_openCubeSet Q))

/-- The average over a layer of the square roots of the means of an energy. -/
theorem layer_sqrt_mean_le (Q : TriadicCube d) (j : ℕ) {e : Vec d → ℝ}
    (he : IntegrableOn e (openCubeSet Q)) (he₀ : ∀ᵐ x ∂volume.restrict (openCubeSet Q), 0 ≤ e x) :
    descendantsAverage Q j (fun P ↦ Real.sqrt (volumeAverage (openCubeSet P) e)) ≤
      Real.sqrt (volumeAverage (openCubeSet Q) e) := by
  rw [average_openCubeSet_eq_layer Q j he]
  refine descendantsAverage_sqrt_le_sqrt_descendantsAverage_of_nonneg Q j _ fun P hP ↦ ?_
  exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae
    (ae_restrict_of_ae_restrict_of_subset (openCubeSet_subset_of_mem_descendantsAtDepth hP) he₀))

/-- A function which varies at the scale of the cube is paired with a function whose means over
the subcubes grow slower than the inverse of the scale. -/
theorem abs_average_mul_le_of_subcube_means {Q : TriadicCube d} {f g e : Vec d → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : Continuous f) (hfB : ∀ x ∈ openCubeSet Q, |f x| ≤ B)
    (hfL : ∀ x ∈ openCubeSet Q, ∀ y ∈ openCubeSet Q,
      |f x - f y| ≤ B * ((3 : ℝ) ^ Q.scale)⁻¹ * ‖x - y‖)
    (hg : IntegrableOn g (openCubeSet Q)) (he : IntegrableOn e (openCubeSet Q))
    (he₀ : ∀ᵐ x ∂volume.restrict (openCubeSet Q), 0 ≤ e x)
    (hmean : ∀ (j : ℕ), ∀ P ∈ descendantsAtDepth Q j, |volumeAverage (openCubeSet P) g| ≤
      A * (3 / 2) ^ j * Real.sqrt (volumeAverage (openCubeSet P) e)) :
    |volumeAverage (openCubeSet Q) (fun x ↦ f x * g x)| ≤
      4 * B * A * Real.sqrt (volumeAverage (openCubeSet Q) e) := by
  let E := Real.sqrt (volumeAverage (openCubeSet Q) e)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have h3 : (0 : ℝ) < (3 : ℝ) ^ Q.scale := by positivity
  let c (P : TriadicCube d) : Vec d := cubeCenter P
  have hc (P : TriadicCube d) : c P ∈ openCubeSet P := by
    intro i
    have : 0 < cubeScaleFactor P := zpow_pos (by norm_num) _
    dsimp only [c, cubeCenter]
    constructor <;> nlinarith only [this]
  have hdist {P : TriadicCube d} {x y : Vec d} (hx : x ∈ openCubeSet P) (hy : y ∈ openCubeSet P) :
      ‖x - y‖ ≤ (3 : ℝ) ^ P.scale := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have h₁ := hx i
    have h₂ := hy i
    have hs : cubeScaleFactor P = (3 : ℝ) ^ P.scale := rfl
    rw [hs] at h₁ h₂
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    constructor <;> nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  have hosc {j : ℕ} {P : TriadicCube d} (hP : P ∈ descendantsAtDepth Q j) {x y : Vec d}
      (hx : x ∈ openCubeSet P) (hy : y ∈ openCubeSet P) : |f x - f y| ≤ B * ((3 : ℝ) ^ j)⁻¹ := by
    have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
    refine (hfL x (hsub hx) y (hsub hy)).trans ?_
    have h := hdist hx hy
    rw [scale_eq_sub_of_mem_descendantsAtDepth hP, zpow_sub₀ (by norm_num), zpow_natCast] at h
    calc
      _ ≤ B * ((3 : ℝ) ^ Q.scale)⁻¹ * ((3 : ℝ) ^ Q.scale / 3 ^ j) := by gcongr
      _ = _ := by field_simp
  let S (j : ℕ) := descendantsAverage Q j (fun P ↦ f (c P) * volumeAverage (openCubeSet P) g)
  have hS₀ : |S 0| ≤ B * A * E := by
    have h := hmean 0 Q (by simp)
    have h0 : S 0 = f (c Q) * volumeAverage (openCubeSet Q) g := by
      simp [S, descendantsAverage]
    rw [h0, abs_mul, mul_assoc]
    exact mul_le_mul (hfB _ (hc Q)) (by simpa only [pow_zero, mul_one] using h) (abs_nonneg _) hB
  have hstep (j : ℕ) : |S (j + 1) - S j| ≤ B * A * E * (3 / 2) * (1 / 2) ^ j := by
    have h₁ : S (j + 1) = descendantsAverage Q j (fun P ↦ descendantsAverage P 1
        (fun R ↦ f (c R) * volumeAverage (openCubeSet R) g)) :=
      descendantsAverage_add_eq_descendantsAverage_descendantsAverage Q j 1 _
    have hlayer : descendantsAverage Q (j + 1)
          (fun P ↦ Real.sqrt (volumeAverage (openCubeSet P) e)) =
        descendantsAverage Q j (fun P ↦ descendantsAverage P 1
          (fun R ↦ Real.sqrt (volumeAverage (openCubeSet R) e))) :=
      descendantsAverage_add_eq_descendantsAverage_descendantsAverage Q j 1 _
    have hcell (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q j) :
        |descendantsAverage P 1 (fun R ↦ f (c R) * volumeAverage (openCubeSet R) g) -
          f (c P) * volumeAverage (openCubeSet P) g| ≤
        B * ((3 : ℝ) ^ j)⁻¹ * (A * (3 / 2) ^ (j + 1)) * descendantsAverage P 1
          (fun R ↦ Real.sqrt (volumeAverage (openCubeSet R) e)) := by
      have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
      rw [average_openCubeSet_eq_layer P 1 (hg.mono_set hsub), ← descendantsAverage_mul_left,
        ← descendantsAverage_mul_left]
      have hh : descendantsAverage P 1 (fun R ↦ f (c R) * volumeAverage (openCubeSet R) g) -
          descendantsAverage P 1 (fun R ↦ f (c P) * volumeAverage (openCubeSet R) g) =
          descendantsAverage P 1 (fun R ↦ (f (c R) - f (c P)) * volumeAverage (openCubeSet R) g) := by
        simp only [descendantsAverage, sub_mul, Finset.sum_sub_distrib, mul_sub]
      rw [hh]
      have hb (R : TriadicCube d) (hR : R ∈ descendantsAtDepth P 1) :
          |(f (c R) - f (c P)) * volumeAverage (openCubeSet R) g| ≤
            B * ((3 : ℝ) ^ j)⁻¹ * (A * (3 / 2) ^ (j + 1)) *
              Real.sqrt (volumeAverage (openCubeSet R) e) := by
        have hRQ : R ∈ descendantsAtDepth Q (j + 1) := by
          rw [descendantsAtDepth_succ]
          exact Finset.mem_biUnion.2 ⟨P, hP, by simpa using hR⟩
        rw [abs_mul, mul_assoc (B * _)]
        exact mul_le_mul (hosc hP (openCubeSet_subset_of_mem_descendantsAtDepth hR (hc R)) (hc P))
          (hmean (j + 1) R hRQ) (abs_nonneg _) (by positivity)
      rw [abs_le, ← neg_one_mul, ← descendantsAverage_mul_left]
      exact ⟨descendantsAverage_le_descendantsAverage P 1 fun R hR ↦ by
          rw [neg_one_mul]; exact (abs_le.1 (hb R hR)).1,
        descendantsAverage_le_descendantsAverage P 1 fun R hR ↦ (abs_le.1 (hb R hR)).2⟩
    have h₂ : |S (j + 1) - S j| ≤ B * ((3 : ℝ) ^ j)⁻¹ * (A * (3 / 2) ^ (j + 1)) *
        descendantsAverage Q (j + 1) (fun P ↦ Real.sqrt (volumeAverage (openCubeSet P) e)) := by
      have hh : S (j + 1) - S j = descendantsAverage Q j (fun P ↦ descendantsAverage P 1
          (fun R ↦ f (c R) * volumeAverage (openCubeSet R) g) -
            f (c P) * volumeAverage (openCubeSet P) g) := by
        rw [h₁]
        simp only [S, descendantsAverage, Finset.sum_sub_distrib, mul_sub]
      rw [hh, hlayer, ← descendantsAverage_mul_left, abs_le, ← neg_one_mul,
        ← descendantsAverage_mul_left]
      exact ⟨descendantsAverage_le_descendantsAverage Q j fun P hP ↦ by
          rw [neg_one_mul]; exact (abs_le.1 (hcell P hP)).1,
        descendantsAverage_le_descendantsAverage Q j fun P hP ↦ (abs_le.1 (hcell P hP)).2⟩
    refine h₂.trans ((mul_le_mul_of_nonneg_left (layer_sqrt_mean_le Q (j + 1) he he₀)
      (by positivity)).trans_eq ?_)
    change _ * E = _
    have hp : ((3 : ℝ) ^ j)⁻¹ * (3 / 2) ^ j = (1 / 2) ^ j := by
      rw [← inv_pow, ← mul_pow]; norm_num
    rw [pow_succ, ← hp]
    ring
  have hSb (j : ℕ) : |S j| ≤ B * A * E * (4 - 3 * (1 / 2) ^ j) := by
    induction j with
    | zero => norm_num; exact hS₀
    | succ j ih =>
      have h := (abs_sub_abs_le_abs_sub (S (j + 1)) (S j)).trans (hstep j)
      rw [pow_succ]
      linarith only [h, ih]
  let G := volumeAverage (openCubeSet Q) (fun x ↦ |g x|)
  have hfg {P : TriadicCube d} (hP : openCubeSet P ⊆ openCubeSet Q) :
      IntegrableOn (fun x ↦ f x * g x) (openCubeSet P) := by
    refine (hg.mono_set hP).bdd_mul (c := B) hf.aestronglyMeasurable ?_
    exact (ae_restrict_mem (isOpen_openCubeSet P).measurableSet).mono fun x hx ↦ hfB x (hP hx)
  have hlim (j : ℕ) : |volumeAverage (openCubeSet Q) (fun x ↦ f x * g x) - S j| ≤
      B * ((3 : ℝ) ^ j)⁻¹ * G := by
    have hcell (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q j) :
        |volumeAverage (openCubeSet P) (fun x ↦ f x * g x) -
          f (c P) * volumeAverage (openCubeSet P) g| ≤
        B * ((3 : ℝ) ^ j)⁻¹ * volumeAverage (openCubeSet P) (fun x ↦ |g x|) := by
      have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
      have hgP := hg.mono_set hsub
      simp only [volumeAverage]
      rw [mul_left_comm (f (c P)), mul_left_comm (B * _), ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hfg hsub) (hgP.const_mul _)]
      refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le (hgP.abs.const_mul _) ?_)
      refine (ae_restrict_mem (isOpen_openCubeSet P).measurableSet).mono fun x hx ↦ ?_
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hosc hP hx (hc P)) (abs_nonneg _)
    have hh : volumeAverage (openCubeSet Q) (fun x ↦ f x * g x) - S j =
        descendantsAverage Q j (fun P ↦ volumeAverage (openCubeSet P) (fun x ↦ f x * g x) -
          f (c P) * volumeAverage (openCubeSet P) g) := by
      rw [average_openCubeSet_eq_layer Q j (hfg subset_rfl)]
      simp only [S, descendantsAverage, Finset.sum_sub_distrib, mul_sub]
    rw [hh, show G = _ from average_openCubeSet_eq_layer Q j hg.abs, ← descendantsAverage_mul_left, abs_le,
      ← neg_one_mul, ← descendantsAverage_mul_left]
    exact ⟨descendantsAverage_le_descendantsAverage Q j fun P hP ↦ by
        rw [neg_one_mul]; exact (abs_le.1 (hcell P hP)).1,
      descendantsAverage_le_descendantsAverage Q j fun P hP ↦ (abs_le.1 (hcell P hP)).2⟩
  have hBE : 0 ≤ B * A * E := by positivity
  have hfinal (j : ℕ) : |volumeAverage (openCubeSet Q) (fun x ↦ f x * g x)| ≤
      4 * B * A * E + B * G * (1 / 3) ^ j := by
    have h := (abs_sub_abs_le_abs_sub _ (S j)).trans (hlim j)
    have h' := hSb j
    have h2 : 0 ≤ B * A * E * (3 * (1 / 2) ^ j) := by positivity
    have h3 : ((3 : ℝ) ^ j)⁻¹ = (1 / 3) ^ j := by rw [one_div, inv_pow]
    rw [h3] at h
    linarith only [h, h', h2]
  refine ge_of_tendsto' (x := atTop) (f := fun j : ℕ ↦ 4 * B * A * E + B * G * (1 / 3) ^ j) ?_ hfinal
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (B * G)
  simpa only [mul_zero, add_zero] using h.const_add (4 * B * A * E)

private theorem abs_apply_le_vecNorm (v : Vec d) (i : Fin d) : |v i| ≤ vecNorm v :=
  (PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) i)

/-- The response of a subcube grows slower than a power of the depth below a small error. -/
theorem sqrt_coarseJ_descendant_le [NeZero d] {Q P : TriadicCube d} {j : ℕ}
    (hP : P ∈ descendantsAtDepth Q j) {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (coarseJ (openCubeSet P) b σ) ≤
      (3 / 2) ^ j * homogErrorS (1 / 32) 1 (latticePt Q.scale Q.index) Q.scale b σ := by
  let k := Q.scale
  let E := homogErrorS (1 / 32) 1 (latticePt k Q.index) k b σ
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hs : P.scale = k - j := scale_eq_sub_of_mem_descendantsAtDepth hP
  have hQ : openCubeSet Q = rotCube 1 (latticePt k Q.index) k := by
    rw [compare_rotCube_one]; exact openCubeSet_eq_cube Q
  let z : Fin d → ℤ := fun i ↦ P.index i - 3 ^ j * Q.index i
  have h3 : (3 : ℝ) ^ (k - (j : ℤ)) * 3 ^ j = (3 : ℝ) ^ k := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hpt : latticePt k Q.index + (3 : ℝ) ^ (k - (j : ℤ)) • (fun i ↦ (z i : ℝ)) =
      latticePt (k - j) P.index := by
    funext i
    simp only [latticePt, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [mul_sub, ← mul_assoc, h3]
    ring
  have hPc : openCubeSet P = rotCube 1 (latticePt k Q.index +
      (3 : ℝ) ^ (k - (j : ℤ)) • (fun i ↦ (z i : ℝ))) (k - j) := by
    rw [compare_rotCube_one, hpt, openCubeSet_eq_cube, hs]
    rfl
  have hz : z ∈ cellIndex d (k - j) k := by
    have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
    have hc : cubeCenter P ∈ openCubeSet Q := hsub fun i ↦ by
      have : 0 < cubeScaleFactor P := zpow_pos (by norm_num) _
      dsimp only [cubeCenter]
      constructor <;> nlinarith only [this]
    have hcP (i : Fin d) : cubeCenter P i = (P.index i : ℝ) * (3 : ℝ) ^ (k - (j : ℤ)) := by
      rw [cubeCenter, cubeScaleFactor, hs]
    change (3 : ℝ) ^ (k - (j : ℤ)) • (fun i ↦ (z i : ℝ)) ∈ openCubeSet (originCube d k)
    rw [mem_openCubeSet_originCube_iff]
    intro i
    have h := hc i
    rw [hcP, show cubeScaleFactor Q = (3 : ℝ) ^ k from rfl] at h
    have he : ((3 : ℝ) ^ (k - (j : ℤ)) • (fun i ↦ (z i : ℝ))) i =
        (P.index i : ℝ) * (3 : ℝ) ^ (k - (j : ℤ)) - Q.index i * (3 : ℝ) ^ k := by
      simp only [z, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [mul_sub, ← mul_assoc, h3]
      ring
    rw [he]
    constructor <;> linarith only [h.1, h.2]
  have hbQ : IsUniformlyElliptic (rotCube 1 (latticePt k Q.index) k) b := hQ ▸ hb
  have hbP : IsUniformlyElliptic (rotCube 1 (latticePt k Q.index +
      (3 : ℝ) ^ (k - (j : ℤ)) • (fun i ↦ (z i : ℝ))) (k - j)) b := by
    rw [← hPc]
    exact compare_isUniformlyElliptic_mono hb (openCubeSet_subset_of_mem_descendantsAtDepth hP)
  have h₁ := coarseJ_le_homogErrorS_sq (one_mem _) hbP (by norm_num : (0 : ℝ) < 1 / 32) hσ
  have h₂ := homogErrorS_subcube_le (one_mem _) hbQ (by norm_num : (0 : ℝ) < 1 / 32) hσ j hz
  rw [← hPc] at h₁
  refine (Real.sqrt_le_sqrt h₁).trans ?_
  rw [Real.sqrt_sq (homogErrorS_nonneg (by norm_num) _ _ _ _ _)]
  refine h₂.trans (mul_le_mul_of_nonneg_right ?_ hE)
  rw [Real.rpow_mul_natCast (by norm_num)]
  refine pow_le_pow_left₀ (by positivity) ?_ j
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    (by norm_num : (1 / 32 : ℝ) ≤ 1 / 3)
  refine h.trans (le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_)
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

/-- The restriction of a solution to a subcube is a solution. -/
theorem isDivFormWeakSolutionOn_descendant {Q P : TriadicCube d} {j : ℕ}
    (hP : P ∈ descendantsAtDepth Q j) {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) (w : H1Function (openCubeSet Q))
    (hw : IsDivFormWeakSolutionOn b (openCubeSet Q) w 0) :
    IsDivFormWeakSolutionOn b (openCubeSet P) (w.restrictToOpenSubcube hP) 0 := by
  have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
  have hbP := compare_isUniformlyElliptic_mono hb hsub
  let v : H1Function (openCubeSet P) := w.restrictToOpenSubcube hP
  let u : AHarmonicFunction b (openCubeSet Q) := ⟨w, w.isPotentialOn, fun φ ↦ by
    rw [hw φ]; simp [vecDot]⟩
  let u' := u.restrictOfMemVectorL2 (isOpen_openCubeSet Q) (isOpen_openCubeSet P) hsub
    (compare_memVectorL2_flux hbP v.grad_memVectorL2)
  intro φ
  have h := u'.isHarmonic.2 φ
  rw [show (∫ x in openCubeSet P, vecDot (matVecMul (b x) (v.grad x)) (φ.toH1Function.grad x)) = 0
    from h]
  simp [vecDot]

/-- The means of the gradient and of the flux defect of a harmonic function on a subcube. -/
private theorem harmonic_subcube_means [NeZero d] {Q P : TriadicCube d} {j : ℕ}
    (hP : P ∈ descendantsAtDepth Q j) {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ : ℝ} (hσ : 0 < σ)
    (w : H1Function (openCubeSet Q)) (hw : IsDivFormWeakSolutionOn b (openCubeSet Q) w 0)
    (hE₁ : homogErrorS (1 / 32) 1 (latticePt Q.scale Q.index) Q.scale b σ ≤ 1) (i : Fin d) :
    let E := homogErrorS (1 / 32) 1 (latticePt Q.scale Q.index) Q.scale b σ
    let N := Real.sqrt (volumeAverage (openCubeSet P)
      (fun x ↦ vecDot (w.grad x) (matVecMul (b x) (w.grad x))))
    |volumeAverage (openCubeSet P) (fun x ↦ (matVecMul (b x) (w.grad x) - σ • w.grad x) i)| ≤
        2 * Real.sqrt σ * E * (3 / 2) ^ j * N ∧
      |volumeAverage (openCubeSet P) (fun x ↦ w.grad x i)| ≤
        8 * (Real.sqrt σ)⁻¹ * (3 / 2) ^ j * N := by
  intro E N
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hsσ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
  have hbP := compare_isUniformlyElliptic_mono hb hsub
  let v : H1Function (openCubeSet P) := w.restrictToOpenSubcube hP
  have hv : IsDivFormWeakSolutionOn b (openCubeSet P) v 0 := isDivFormWeakSolutionOn_descendant hP hb w hw
  have hJ : Real.sqrt (coarseJ (openCubeSet P) b σ) ≤ (3 / 2) ^ j * E :=
    sqrt_coarseJ_descendant_le hP hb hσ
  have hJ₀ : 0 ≤ coarseJ (openCubeSet P) b σ := coarseJ_nonneg _ _ _
  have hp : (1 : ℝ) ≤ (3 / 2) ^ j := one_le_pow₀ (by norm_num)
  have h₁ := (abs_apply_le_vecNorm _ i).trans (compare_vecNorm_fluxDefect_le hbP hσ v hv)
  have h₂ := (abs_apply_le_vecNorm _ i).trans
    (compare_vecNorm_fluxDefect_le hbP (mul_pos two_pos hσ) v hv)
  change |volumeAverage (openCubeSet P) (fun x ↦ (matVecMul (b x) (w.grad x) - σ • w.grad x) i)| ≤
    _ * N at h₁
  change |volumeAverage (openCubeSet P)
    (fun x ↦ (matVecMul (b x) (w.grad x) - (2 * σ) • w.grad x) i)| ≤ _ * N at h₂
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc₁ : Real.sqrt (2 * σ * coarseJ (openCubeSet P) b σ) ≤ 2 * Real.sqrt σ * ((3 / 2) ^ j * E) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hsσ.le) hJ (Real.sqrt_nonneg _) (by positivity)
  have hJ' : Real.sqrt (coarseJ (openCubeSet P) b (2 * σ)) ≤ 1 + 2 * (3 / 2) ^ j := by
    have hPc : openCubeSet P = rotCube 1 (latticePt P.scale P.index) P.scale := by
      rw [compare_rotCube_one]; exact openCubeSet_eq_cube P
    have hbR : IsUniformlyElliptic (rotCube 1 (latticePt P.scale P.index) P.scale) b := hPc ▸ hbP
    have h := coarseJ_sqrt_add_constant_skew (one_mem _) hbR (H := 0) (by
      change Matrix.transpose 0 = -0; simp) hσ (mul_pos two_pos hσ)
    simp only [add_zero, matrixOperatorNorm_zero, mul_zero] at h
    rw [← hPc, mul_div_assoc, div_self hσ.ne', mul_one, show |(2 : ℝ) - 1| = 1 by norm_num,
      one_mul] at h
    have hr : Real.sqrt σ / Real.sqrt (2 * σ) ≤ 1 :=
      div_le_one_of_le₀ (Real.sqrt_le_sqrt (by linarith only [hσ])) (Real.sqrt_nonneg _)
    have h1 : Real.sqrt (1 + coarseJ (openCubeSet P) b σ) ≤
        1 + Real.sqrt (coarseJ (openCubeSet P) b σ) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith only [Real.sq_sqrt hJ₀, Real.sqrt_nonneg (coarseJ (openCubeSet P) b σ)]
    have hJ1 : Real.sqrt (coarseJ (openCubeSet P) b σ) ≤ (3 / 2) ^ j :=
      hJ.trans (mul_le_of_le_one_right (by positivity) hE₁)
    refine (h.trans (mul_le_of_le_one_left (by positivity) hr)).trans ?_
    linarith only [h1, hJ1]
  have hc₂ : Real.sqrt (2 * (2 * σ) * coarseJ (openCubeSet P) b (2 * σ)) ≤
      2 * Real.sqrt σ * (1 + 2 * (3 / 2) ^ j) := by
    rw [Real.sqrt_mul (by positivity), show 2 * (2 * σ) = 2 ^ 2 * σ by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact mul_le_mul_of_nonneg_left hJ' (by positivity)
  have hd₁ := h₁.trans (mul_le_mul_of_nonneg_right hc₁ hN)
  have hd₂ := h₂.trans (mul_le_mul_of_nonneg_right hc₂ hN)
  refine ⟨hd₁.trans_eq (by ring), ?_⟩
  have hgi : IntegrableOn (fun x ↦ w.grad x i) (openCubeSet P) := by
    have : IsFiniteMeasure (volume.restrict (openCubeSet P)) := by
      rw [openCubeSet_eq_cube]
      exact isFiniteMeasure_restrict.2 (compare_cube_domain _ _).2.2.1
    exact (v.gradMemL2 i).integrable one_le_two
  have hfi : IntegrableOn (fun x ↦ matVecMul (b x) (w.grad x) i) (openCubeSet P) := by
    have : IsFiniteMeasure (volume.restrict (openCubeSet P)) := by
      rw [openCubeSet_eq_cube]
      exact isFiniteMeasure_restrict.2 (compare_cube_domain _ _).2.2.1
    exact ((compare_memVectorL2_flux hbP v.grad_memVectorL2).eval i).integrable one_le_two
  have hsplit (t : ℝ) : volumeAverage (openCubeSet P)
      (fun x ↦ (matVecMul (b x) (w.grad x) - t • w.grad x) i) =
      volumeAverage (openCubeSet P) (fun x ↦ matVecMul (b x) (w.grad x) i) -
        t * volumeAverage (openCubeSet P) (fun x ↦ w.grad x i) := by
    simp only [volumeAverage, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_sub hfi (hgi.const_mul t), integral_const_mul]
    ring
  rw [hsplit] at hd₁ hd₂
  have hdiff : σ * |volumeAverage (openCubeSet P) (fun x ↦ w.grad x i)| ≤
      8 * Real.sqrt σ * (3 / 2) ^ j * N := by
    rw [← abs_of_pos hσ, ← abs_mul]
    have ht := abs_sub (volumeAverage (openCubeSet P) (fun x ↦ matVecMul (b x) (w.grad x) i) -
        σ * volumeAverage (openCubeSet P) (fun x ↦ w.grad x i))
      (volumeAverage (openCubeSet P) (fun x ↦ matVecMul (b x) (w.grad x) i) -
        2 * σ * volumeAverage (openCubeSet P) (fun x ↦ w.grad x i))
    rw [show ∀ u v : ℝ, u - σ * v - (u - 2 * σ * v) = σ * v from fun u v ↦ by ring] at ht
    refine ht.trans ((add_le_add hd₁ hd₂).trans ?_)
    have hEj : (3 / 2) ^ j * E ≤ (3 / 2 : ℝ) ^ j := mul_le_of_le_one_right (by positivity) hE₁
    rw [← add_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_right ?_ hN
    rw [abs_of_pos hσ, mul_comm 8, mul_assoc (Real.sqrt σ), mul_comm 2, mul_assoc (Real.sqrt σ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hEj, hp]) hsσ.le
  have hσs : (Real.sqrt σ)⁻¹ = σ⁻¹ * Real.sqrt σ := by
    rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, eq_mul_inv_iff_mul_eq₀ hsσ.ne', Real.mul_self_sqrt hσ.le]
  rw [hσs, show 8 * (σ⁻¹ * Real.sqrt σ) * (3 / 2) ^ j * N =
    σ⁻¹ * (8 * Real.sqrt σ * (3 / 2) ^ j * N) by ring, inv_mul_eq_div, le_div_iff₀ hσ, mul_comm]
  exact hdiff

/-- The duality bounds for a harmonic function on a cube with a small homogenization error: the
gradient and the flux defect are paired with a field which is smooth at the scale of the cube. -/
theorem harmonic_cell_pairing [NeZero d] {Q : TriadicCube d} {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ : ℝ} (hσ : 0 < σ)
    (w : H1Function (openCubeSet Q)) (hw : IsDivFormWeakSolutionOn b (openCubeSet Q) w 0)
    (hE₁ : homogErrorS (1 / 32) 1 (latticePt Q.scale Q.index) Q.scale b σ ≤ 1)
    {F : Vec d → Vec d} {B : ℝ} (hB : 0 ≤ B) (hF : Continuous F)
    (hFB : ∀ x ∈ openCubeSet Q, ∀ i, |F x i| ≤ B)
    (hFL : ∀ x ∈ openCubeSet Q, ∀ y ∈ openCubeSet Q, ∀ i,
      |F x i - F y i| ≤ B * ((3 : ℝ) ^ Q.scale)⁻¹ * ‖x - y‖) :
    let E := homogErrorS (1 / 32) 1 (latticePt Q.scale Q.index) Q.scale b σ
    let N := Real.sqrt (volumeAverage (openCubeSet Q)
      (fun x ↦ vecDot (w.grad x) (matVecMul (b x) (w.grad x))))
    |volumeAverage (openCubeSet Q) (fun x ↦ vecDot (F x) (w.grad x))| ≤
        32 * d * B * (Real.sqrt σ)⁻¹ * N ∧
      |volumeAverage (openCubeSet Q)
          (fun x ↦ vecDot (F x) (matVecMul (b x) (w.grad x) - σ • w.grad x))| ≤
        8 * d * B * Real.sqrt σ * E * N := by
  intro E N
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hfin : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
    rw [openCubeSet_eq_cube]
    exact isFiniteMeasure_restrict.2 (compare_cube_domain _ _).2.2.1
  have hflux := compare_memVectorL2_flux hb w.grad_memVectorL2
  have hgrad (i : Fin d) : MemLp (fun x ↦ w.grad x i) 2 (volume.restrict (openCubeSet Q)) :=
    w.gradMemL2 i
  have he : IntegrableOn (fun x ↦ vecDot (w.grad x) (matVecMul (b x) (w.grad x)))
      (openCubeSet Q) :=
    integrable_finsetSum _ fun i _ ↦ (hgrad i).integrable_mul (hflux.eval i)
  have he₀ : ∀ᵐ x ∂volume.restrict (openCubeSet Q),
      0 ≤ vecDot (w.grad x) (matVecMul (b x) (w.grad x)) := by
    obtain ⟨lam, hlam, hco⟩ := hb.2
    exact hco.mono fun x hx ↦ (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hx _)
  have key (G : Vec d → Vec d) (hG : ∀ i, IntegrableOn (fun x ↦ G x i) (openCubeSet Q)) {A : ℝ}
      (hA : 0 ≤ A) (hm : ∀ (i : Fin d) (j : ℕ), ∀ P ∈ descendantsAtDepth Q j,
        |volumeAverage (openCubeSet P) (fun x ↦ G x i)| ≤ A * (3 / 2) ^ j *
          Real.sqrt (volumeAverage (openCubeSet P)
            (fun x ↦ vecDot (w.grad x) (matVecMul (b x) (w.grad x))))) :
      |volumeAverage (openCubeSet Q) (fun x ↦ vecDot (F x) (G x))| ≤ d * (4 * B * A * N) := by
    have hi (i : Fin d) := abs_average_mul_le_of_subcube_means hA hB
      ((continuous_apply i).comp hF) (fun x hx ↦ hFB x hx i)
      (fun x hx y hy ↦ hFL x hx y hy i) (hG i) he he₀ (hm i)
    have hint (i : Fin d) : IntegrableOn (fun x ↦ F x i * G x i) (openCubeSet Q) := by
      refine (hG i).bdd_mul (c := B) ((continuous_apply i).comp hF).aestronglyMeasurable ?_
      exact (ae_restrict_mem (isOpen_openCubeSet Q).measurableSet).mono fun x hx ↦ hFB x hx i
    have hsum : volumeAverage (openCubeSet Q) (fun x ↦ vecDot (F x) (G x)) =
        ∑ i, volumeAverage (openCubeSet Q) (fun x ↦ F x i * G x i) :=
      volumeAverage_sum Finset.univ (fun i x ↦ F x i * G x i) fun i _ ↦ hint i
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgi (i : Fin d) := (hgrad i).integrable one_le_two
  have hfi (i : Fin d) := (hflux.eval i).integrable one_le_two
  constructor
  · refine (key w.grad hgi (A := 8 * (Real.sqrt σ)⁻¹) (by positivity) fun i j P hP ↦
      (harmonic_subcube_means hP hb hσ w hw hE₁ i).2).trans_eq ?_
    ring
  · refine (key _ (fun i ↦ (hfi i).sub ((hgi i).const_mul σ)) (A := 2 * Real.sqrt σ * E)
      (by positivity) fun i j P hP ↦ (harmonic_subcube_means hP hb hσ w hw hE₁ i).1).trans_eq ?_
    ring

end QuenchedIntermittency
