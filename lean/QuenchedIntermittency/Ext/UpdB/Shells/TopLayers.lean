module

public import QuenchedIntermittency.Ext.UpdB.Shells.BandLayers
public import QuenchedIntermittency.Ext.UpdB.Shells.DeepLayers
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Model.Basic.Elliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Weighted.TransferB.Fields
import QuenchedIntermittency.Ext.Upd.Annulus.Band

/-! # The response of a cube above a fixed layer of cells

The estimate (e.bsA.top) of `sections/13-bshells.tex` (lines 80–88): when all the cells of the layer
have a small matched error, the response of the cube at the upper cutoff is bounded by the mean
square error of the cells, the intensity, and the square of the mean of the band above the cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The change of the comparator over at most `L` scales has the size of the root of the
intensity, with a constant which does not depend on `L`. -/
theorem abs_sigmaBar_ratio_sub_one_le (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C g : ℝ, 1 ≤ C ∧ 0 < g ∧ ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ g →
      M.gamma ≤ 1 → ∀ (k m : ℤ) (L : ℝ), k ≤ m → ((m - k : ℤ) : ℝ) ≤ L →
      L * Real.sqrt M.gamma ≤ 1 → |sigmaBar M m / sigmaBar M k - 1| ≤ C * Real.sqrt M.gamma ∧
        sigmaBar M k ≤ 2 * sigmaBar M m ∧
        (sigmaBar M k)⁻¹ * (3 : ℝ) ^ (M.gamma * (m : ℝ)) ≤ C * Real.sqrt M.gamma := by
  obtain ⟨Cσ, g, hCσ, hg, hcomp⟩ := sigmaBar_root_bounds d hc
  have hJ : 0 ≤ 2 * (Real.sqrt cstar)⁻¹ := by positivity
  refine ⟨51 * Cσ + 3 * (2 * (Real.sqrt cstar)⁻¹), g, by linarith only [hCσ, hJ], hg, ?_⟩
  intro M hM hMg hγ₁ k m L hkm hL hLγ
  have hγ : 0 < M.gamma := M.shellPrefix.gamma_pos
  set s := Real.sqrt M.gamma with hs
  have hs₀ : 0 < s := Real.sqrt_pos.2 hγ
  have hs₁ : s ≤ 1 := Real.sqrt_le_one.2 hγ₁
  have hss : s * s = M.gamma := Real.mul_self_sqrt hγ.le
  obtain ⟨h₁, h₂, -, h₄⟩ := hcomp M hM hMg k m hkm
  have hr₀ : 0 ≤ (m : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hkm)
  have hr : ((m : ℝ) - k) * s ≤ 1 := by
    push_cast at hL
    exact (mul_le_mul_of_nonneg_right hL hs₀.le).trans hLγ
  have hγr : M.gamma * ((m : ℝ) - k) ≤ s := by
    rw [← hss]
    nlinarith only [mul_le_mul_of_nonneg_left hr hs₀.le]
  have h3 : (3 : ℝ) ^ (M.gamma * ((m : ℝ) - k)) ≤ 3 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (hγr.trans hs₁)
    rwa [Real.rpow_one] at h
  have hlog : M.gamma * |Real.log M.gamma| ^ 2 ≤ 16 * s := by
    have h := (Real.abs_log_mul_self_rpow_lt M.gamma (1 / 4) hγ hγ₁ (by norm_num)).le
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ.le _)] at h
    have hq : (M.gamma ^ (1 / 4 : ℝ)) * M.gamma ^ (1 / 4 : ℝ) = s := by
      rw [← Real.rpow_add hγ, hs, Real.sqrt_eq_rpow]
      norm_num
    have hx : 0 ≤ |Real.log M.gamma| * M.gamma ^ (1 / 4 : ℝ) := by positivity
    have h' : |Real.log M.gamma| ^ 2 * s ≤ 16 := by
      rw [← hq]
      nlinarith only [h, hx]
    calc
      _ = |Real.log M.gamma| ^ 2 * s * s := by rw [← hss]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h' hs₀.le
  refine ⟨?_, h₂, ?_⟩
  · refine (le_add_of_nonneg_right (abs_nonneg _)).trans (h₄.trans ?_)
    calc
      _ = Cσ * (M.gamma * ((m : ℝ) - k) + M.gamma * |Real.log M.gamma| ^ 2) *
          (3 : ℝ) ^ (M.gamma * ((m : ℝ) - k)) := by ring
      _ ≤ Cσ * (s + 16 * s) * 3 := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hJ hs₀.le]
  · have he : (3 : ℝ) ^ (M.gamma * (m : ℝ)) =
        (3 : ℝ) ^ (M.gamma * (k : ℝ)) * (3 : ℝ) ^ (M.gamma * ((m : ℝ) - k)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [he, ← mul_assoc]
    refine (mul_le_mul h₁ h3 (by positivity) (by positivity)).trans ?_
    nlinarith only [mul_nonneg (zero_le_one.trans hCσ) hs₀.le]

/-- The change of the comparator in the response of a cube. -/
private theorem sqrt_coarseJ_change_comparator [NeZero d] {Q : TriadicCube d} {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ σ' δ X : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (hσσ : σ ≤ 2 * σ') (hδ : 0 ≤ δ) (hratio : |σ' / σ - 1| ≤ δ) (hX : 0 ≤ X)
    (hJ : Real.sqrt (coarseJ (openCubeSet Q) b σ) ≤ X) :
    Real.sqrt (coarseJ (openCubeSet Q) b σ') ≤ 2 * (X + δ * (1 + X)) := by
  have hQr : openCubeSet Q = rotCube 1 (latticePt Q.scale Q.index) Q.scale := by
    rw [compare_rotCube_one]; exact openCubeSet_eq_cube Q
  have hfin := coarseJ_sqrt_add_constant_skew (one_mem _) (hQr ▸ hb) (H := 0) (by
    change Matrix.transpose 0 = -0; simp) hσ hσ'
  simp only [add_zero, matrixOperatorNorm_zero, mul_zero] at hfin
  rw [← hQr] at hfin
  have hr : Real.sqrt σ / Real.sqrt σ' ≤ 2 := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hσ')).2
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hσ'.le]
    linarith only [hσσ, hσ'.le]
  have hJ₀ := coarseJ_nonneg (openCubeSet Q) b σ
  have h1 : Real.sqrt (1 + coarseJ (openCubeSet Q) b σ) ≤ 1 + X := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hJ 2
    rw [Real.sq_sqrt hJ₀] at hsq
    nlinarith only [hsq, hX]
  exact hfin.trans (mul_le_mul hr (add_le_add hJ (mul_le_mul hratio h1 (Real.sqrt_nonneg _) hδ))
    (by positivity) (by norm_num))

private theorem comparator_numeric {D C s Y : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hY : 0 ≤ Y) (hCs : C * s ≤ C) :
    2 * (D * Y + C * s * (1 + D * Y)) ≤ 4 * D * (1 + C) * (Y + s) := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have h₁ : C * s ≤ D * (C * s) := le_mul_of_one_le_left (by positivity) hD
  have h₂ : C * s * (D * Y) ≤ C * (D * Y) := mul_le_mul_of_nonneg_right hCs (by positivity)
  have h₃ : 0 ≤ D * s := by positivity
  have h₄ : 0 ≤ D * C * Y := by positivity
  have h₅ : 0 ≤ D * C * s := by positivity
  have h₆ : 0 ≤ D * Y := by positivity
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

/-- The mean square of a quantity on a layer which is bounded by another one and a constant. -/
private theorem sqrt_layer_sq_le {Q : TriadicCube d} {u : ℕ} {F E : TriadicCube d → ℝ} {c v : ℝ}
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hF : ∀ P ∈ descendantsAtDepth Q u, 0 ≤ F P)
    (hE : ∀ P ∈ descendantsAtDepth Q u, 0 ≤ E P)
    (h : ∀ P ∈ descendantsAtDepth Q u, F P ≤ c * (E P + v)) :
    Real.sqrt (descendantsAverage Q u fun P ↦ F P ^ 2) ≤
      c * (Real.sqrt (descendantsAverage Q u fun P ↦ E P ^ 2) + v) := by
  set a := descendantsAverage Q u fun P ↦ E P ^ 2
  have ha : 0 ≤ a := descendantsAverage_nonneg Q u _ fun _ _ ↦ sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h₁ : descendantsAverage Q u (fun P ↦ F P ^ 2) ≤
      descendantsAverage Q u fun P ↦ c ^ 2 * (E P + v) ^ 2 := by
    refine descendantsAverage_le_descendantsAverage Q u fun P hP ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hF P hP) (h P hP) 2
  refine h₁.trans ?_
  rw [descendantsAverage_mul_left, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h₂ : descendantsAverage Q u (fun P ↦ (E P + v) ^ 2) =
      a + (2 * v * descendantsAverage Q u E + v ^ 2) := by
    rw [← descendantsAverage_mul_left, ← descendantsAverage_const Q u (v ^ 2),
      ← descendantsAverage_add, ← descendantsAverage_add]
    congr 1
    funext P
    ring
  have h₃ : descendantsAverage Q u E ≤ Real.sqrt a := by
    refine le_trans (descendantsAverage_le_descendantsAverage Q u fun P hP ↦
      (Real.sqrt_sq (hE P hP)).ge) (descendantsAverage_sqrt_le_sqrt_descendantsAverage_of_nonneg Q u
        (fun P ↦ E P ^ 2) fun P _ ↦ sq_nonneg _)
  rw [h₂, add_sq, Real.sq_sqrt ha]
  nlinarith only [mul_le_mul_of_nonneg_left h₃ hv]

/-- The terms of the response estimate for the cells with small errors. -/
private theorem response_numeric {C G M₀ s b n h S F e m : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G)
    (hM₀ : 0 ≤ M₀) (hs : 0 ≤ s) (hb : b ≤ G * M₀ * s) (hnb : n * b ≤ 1)
    (hnh : n * h ≤ 1) (hS₀ : 0 ≤ S) (hS : S ≤ 3) (hF₀ : 0 ≤ F) (hF : F ≤ 9 * C * (e + C * M₀ * s))
    (he : 0 ≤ e) (hm : 0 ≤ m) (hn : 0 ≤ n * h) :
    (1 + n * b) * F + b * (1 + S + n * h) + (m + b) ≤
      (18 * C ^ 2 + 6 * G + 1) * (e + M₀ * s + m) := by
  have hC₀ := zero_le_one.trans hC
  have hG₀ := zero_le_one.trans hG
  have h₁ : (1 + n * b) * F ≤ 2 * (9 * C * (e + C * M₀ * s)) :=
    mul_le_mul (by linarith only [hnb]) hF hF₀ (by norm_num)
  have h₂ : b * (1 + S + n * h) ≤ G * M₀ * s * 5 :=
    mul_le_mul hb (by linarith only [hS, hnh]) (by positivity) (by positivity)
  have h₃ : C * e ≤ C ^ 2 * e := mul_le_mul_of_nonneg_right (by nlinarith only [hC]) he
  have h₄ : 0 ≤ G * e := by positivity
  have h₅ : 0 ≤ C ^ 2 * m := by positivity
  have h₆ : 0 ≤ G * m := by positivity
  have h₇ : 0 ≤ M₀ * s := by positivity
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, he, hb]

/-- **The response above a layer of cells with small errors.** -/
theorem top_response_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C g : ℝ, 1 ≤ C ∧ 0 < g ∧ ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ g →
      M.gamma ≤ 1 / 4 → ∀ M₀ : ℝ, 0 ≤ M₀ → ∀ L : ℕ, 1 ≤ L →
      C * (1 + M₀) * (L : ℝ) ^ 2 * Real.sqrt M.gamma ≤ 1 →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      (∀ i : ℤ, shellSize M.gamma i Set.univ (ω i) ≤ ENNReal.ofReal M₀) →
      (∀ (i : ℤ) (c : Fin d), HasHodgePair (fun x b ↦ (ω i).val.1 x b c)
        (2 * (d + 1) ^ 2 * M₀ * (3 : ℝ) ^ (M.gamma * (i : ℝ))) ((3 : ℝ) ^ i)) →
      ∀ (Q : TriadicCube d) (u : ℕ) (m : ℤ), Q.scale - u ≤ m → m - (Q.scale - u) ≤ L → u ≤ L →
      (∀ P ∈ descendantsAtDepth Q u, C * matchedError M P ω ≤ 1) →
      Real.sqrt (coarseJ (openCubeSet Q) (coeffField M.nu m ω).toFun (sigmaBar M m)) ≤
        C * (Real.sqrt (descendantsAverage Q u fun P ↦ matchedError M P ω ^ 2) +
          (1 + M₀) * Real.sqrt M.gamma + (sigmaBar M (Q.scale - u))⁻¹ *
            matrixOperatorNorm (volumeAverageMat (openCubeSet Q)
              (shellBand ω (min Q.scale m) m))) := by
  obtain ⟨C₁, hC₁, hresp⟩ := coarseJ_le_of_layer d
  obtain ⟨C₂, g₂, hC₂, hg₂, hcent⟩ := centredError_band_le d hd hc
  obtain ⟨C₃, g₃, hC₃, hg₃, hσr⟩ := abs_sigmaBar_ratio_sub_one_le d hc
  let G : ℝ := 2 * (d + 1) ^ 2 * C₃
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hG : 1 ≤ G := by
    have : (1 : ℝ) ≤ 2 * (d + 1) ^ 2 := by nlinarith only [hd₀]
    exact one_le_mul_of_one_le_of_one_le this hC₃
  let D := C₁ * (18 * C₂ ^ 2 + 6 * G + 1)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC₁ (by nlinarith only [hC₂, hG])
  let C := 18 * C₂ ^ 2 + G + C₃ + 4 * D * (1 + C₃)
  have hC₂' : 1 ≤ C₂ ^ 2 := one_le_pow₀ hC₂
  have hC₂₂ : C₂ ≤ C₂ ^ 2 := by nlinarith only [hC₂]
  have hDC : 0 ≤ D * C₃ := by positivity
  have hCa : 18 * C₂ ^ 2 ≤ C := by dsimp only [C]; nlinarith only [hG, hC₃, hD, hDC]
  have hCb : G ≤ C := by dsimp only [C]; nlinarith only [hC₂', hC₃, hD, hDC]
  have hCc : C₃ ≤ C := by dsimp only [C]; nlinarith only [hC₂', hG, hD, hDC]
  have hCd : 4 * D * (1 + C₃) ≤ C := by dsimp only [C]; nlinarith only [hC₂', hG, hC₃]
  have hC : 1 ≤ C := hG.trans hCb
  refine ⟨C, min g₂ g₃, hC, lt_min hg₂ hg₃, ?_⟩
  intro M hM hMg hγ₁ M₀ hM₀ L hL hsmall ω hgood hω hhodge Q u m hkm hmL huL hcells
  have hγ : 0 < M.gamma := M.shellPrefix.gamma_pos
  set s := Real.sqrt M.gamma with hs
  have hs₀ : 0 < s := Real.sqrt_pos.2 hγ
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₂ : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL₁]
  have hM₁ : 1 ≤ 1 + M₀ := by linarith only [hM₀]
  -- the smallness condition in the forms which are used
  have hsm {x y : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ C) (hy₀ : 0 ≤ y) (hy : y ≤ (1 + M₀) * (L : ℝ) ^ 2) :
      x * y * s ≤ 1 := by
    refine le_trans ?_ hsmall
    calc
      _ ≤ C * ((1 + M₀) * (L : ℝ) ^ 2) * s := by gcongr
      _ = _ := by ring
  have hLs : (L : ℝ) * s ≤ 1 := by
    have h := hsm zero_le_one hC (by positivity : (0 : ℝ) ≤ L)
      (hL₂.trans (le_mul_of_one_le_left (by positivity) hM₁))
    rwa [one_mul] at h
  let k := Q.scale - u
  let σ := sigmaBar M k
  let σ' := sigmaBar M m
  have hσ : 0 < σ := (Annealed.sigmaBar M k).2
  have hσ' : 0 < σ' := (Annealed.sigmaBar M m).2
  obtain ⟨hratio, hσσ, hσm⟩ := hσr M hM (hMg.trans (min_le_right _ _))
    (hγ₁.trans (by norm_num)) k m L hkm (by exact_mod_cast hmL) hLs
  change σ⁻¹ * _ ≤ C₃ * s at hσm
  let T := (3 : ℝ) ^ (M.gamma * (m : ℝ))
  have hT : 0 < T := by dsimp only [T]; positivity
  let B := 2 * (d + 1) ^ 2 * M₀ * T
  let μ := matrixOperatorNorm (volumeAverageMat (openCubeSet Q) (shellBand ω (min Q.scale m) m))
  have hμ : 0 ≤ μ := matrixOperatorNorm_nonneg _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let H (P : TriadicCube d) := volumeAverageMat (openCubeSet P) (shellBand ω k m)
  let h := σ⁻¹ * (L * T * M₀)
  have hh : 0 ≤ h := by dsimp only [h]; positivity
  have hdec := band_layerDecomposition hγ.le hM₀ hgood hω hhodge Q u hkm
  have hdom := (compare_cube_domain (latticePt Q.scale Q.index) Q.scale).1
  have hb : IsUniformlyElliptic (openCubeSet Q) (coeffField M.nu m ω).toFun := by
    rw [openCubeSet_eq_cube]
    exact coeffField_isUniformlyElliptic M.nu_pos m ω hdom.isBoundedDomain.isBounded
  let v := C₂ * M₀ * s
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hv₁ : 18 * C₂ * v ≤ 1 := by
    have h := hsm (x := 18 * C₂ ^ 2) (y := M₀) (by positivity) hCa hM₀
      (le_trans (by linarith only) (le_mul_of_one_le_right (by positivity) (hL₁.trans hL₂)))
    dsimp only [v]
    linarith only [h]
  have hcell (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q u) :
      centredError (coeffField M.nu m ω).toFun σ H P ≤ 9 * C₂ * (matchedError M P ω + v) ∧
        9 * C₂ * (matchedError M P ω + v) ≤ 1 := by
    have hk : P.scale = k := scale_eq_sub_of_mem_descendantsAtDepth hP
    have h := hcent M hM (hMg.trans (min_le_left _ _)) hγ₁ hM₀ ω hgood hω P m (hk.trans_le hkm)
    have hE : 0 ≤ matchedError M P ω := homogErrorS_nonneg (by norm_num) _ _ _ _ _
    have hE₁ : 18 * C₂ * matchedError M P ω ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hE) (hcells P hP)
      exact le_trans (by linarith only [hC₂₂]) hCa
    change centredError _ (sigmaBar M P.scale) _ P ≤
      C₂ * (1 + matchedError M P ω + v) ^ 2 * (matchedError M P ω + v) at h
    rw [hk] at h
    refine ⟨h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), by linarith only [hv₁, hE₁]⟩
    have h₁ : matchedError M P ω ≤ 1 := by nlinarith only [hE₁, hE, hC₂]
    have h₂ : v ≤ 1 := by nlinarith only [hv₁, hv, hC₂]
    have h₃ := pow_le_pow_left₀ (by positivity)
      (by linarith only [h₁, h₂] : 1 + matchedError M P ω + v ≤ 3) 2
    nlinarith only [h₃, hC₂]
  have hHb (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q u) (i j : Fin d) :
      |H P i j| ≤ h * σ := by
    have hk : P.scale = k := scale_eq_sub_of_mem_descendantsAtDepth hP
    refine (abs_entry_le_matrixOperatorNorm _ i j).trans ?_
    have h' := band_average_le hkm hγ.le hM₀ (latticePt P.scale P.index) ω hω
    dsimp only [H]
    rw [openCubeSet_eq_cube]
    change matrixOperatorNorm (volumeAverageMat (cube (latticePt P.scale P.index) P.scale) _) ≤ _
    rw [hk] at h' ⊢
    refine h'.trans ?_
    have hh' : h * σ = L * T * M₀ := by dsimp only [h]; field_simp
    rw [hh']
    have : ((m - k : ℤ) : ℝ) ≤ L := by exact_mod_cast hmL
    change ((m - k : ℤ) : ℝ) * T * M₀ ≤ _
    gcongr
  have hmain := hresp Q u _ hb σ hσ H (shellBand ω k m) _ _ B (μ + B) h hB (by positivity) hh hdec
    (fun i hi ↦ zpow_le_zpow_right₀ (by norm_num) (Finset.mem_Ioc.1 hi).1.le)
    fun P hP ↦ ⟨hHb P hP, (hcell P hP).1.trans (hcell P hP).2⟩
  set n : ℝ := ((Finset.Ioc (Q.scale - (u : ℤ)) (min Q.scale m)).card : ℝ) with hn
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hnL : n ≤ L := by
    rw [hn, Int.card_Ioc]
    have : (min Q.scale m - (Q.scale - (u : ℤ))).toNat ≤ L := by
      have := min_le_left Q.scale m
      omega
    exact_mod_cast this
  have hBσ : B / σ ≤ G * M₀ * s := by
    calc
      _ = 2 * (d + 1) ^ 2 * M₀ * (σ⁻¹ * T) := by dsimp only [B]; ring
      _ ≤ 2 * (d + 1) ^ 2 * M₀ * (C₃ * s) := by gcongr
      _ = _ := by dsimp only [G]; ring
  have hBσ₀ : 0 ≤ B / σ := div_nonneg hB hσ.le
  have hnB : n * (B / σ) ≤ 1 := by
    have h := hsm (x := G) (y := L * M₀) (by positivity) hCb (by positivity) (by
      rw [mul_comm]
      exact mul_le_mul (by linarith only) hL₂ (by positivity) (by positivity))
    calc
      _ ≤ L * (G * M₀ * s) := by gcongr
      _ = G * (L * M₀) * s := by ring
      _ ≤ 1 := h
  have hnh : n * h ≤ 1 := by
    have h' := hsm (x := C₃) (y := (L : ℝ) ^ 2 * M₀) (by positivity) hCc (by positivity) (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only) (by positivity))
    calc
      _ ≤ L * (L * M₀ * (C₃ * s)) := by
        have : h ≤ L * M₀ * (C₃ * s) := by
          calc
            h = L * M₀ * (σ⁻¹ * T) := by dsimp only [h]; ring
            _ ≤ _ := by gcongr
        gcongr
      _ = C₃ * ((L : ℝ) ^ 2 * M₀) * s := by ring
      _ ≤ 1 := h'
  have hsum : ∑ i ∈ Finset.Ioc (Q.scale - (u : ℤ)) (min Q.scale m),
      Real.sqrt ((3 : ℝ) ^ i / (3 : ℝ) ^ Q.scale) ≤ 3 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right
      (min_le_left _ _)) fun _ _ _ ↦ Real.sqrt_nonneg _) (sum_sqrt_scale_ratios_le _ _)
  set a := descendantsAverage Q u fun P ↦ matchedError M P ω ^ 2
  have ha : 0 ≤ a := descendantsAverage_nonneg Q u _ fun _ _ ↦ sq_nonneg _
  have hcavg : Real.sqrt (descendantsAverage Q u fun P ↦
      centredError (coeffField M.nu m ω).toFun σ H P ^ 2) ≤ 9 * C₂ * (Real.sqrt a + v) :=
    sqrt_layer_sq_le (by positivity) hv (fun P _ ↦ centredError_nonneg _ _ _ _)
      (fun P _ ↦ homogErrorS_nonneg (by norm_num) _ _ _ _ _) fun P hP ↦ (hcell P hP).1
  let Y := Real.sqrt a + M₀ * s + σ⁻¹ * μ
  have hY₀ : 0 ≤ Y := by dsimp only [Y]; positivity
  have hJ : Real.sqrt (coarseJ (openCubeSet Q) (coeffField M.nu m ω).toFun σ) ≤ D * Y := by
    refine hmain.trans ?_
    have hS₀ : 0 ≤ ∑ i ∈ Finset.Ioc (Q.scale - (u : ℤ)) (min Q.scale m),
        Real.sqrt ((3 : ℝ) ^ i / (3 : ℝ) ^ Q.scale) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have h₃ : (μ + B) / σ = σ⁻¹ * μ + B / σ := by rw [add_div, div_eq_inv_mul]
    rw [h₃]
    exact (mul_le_mul_of_nonneg_left (response_numeric hC₂ hG hM₀ hs₀.le hBσ hnB hnh hS₀ hsum
      (Real.sqrt_nonneg _) hcavg (Real.sqrt_nonneg _) (by positivity) (by positivity))
        (zero_le_one.trans hC₁)).trans_eq (by dsimp only [D, Y]; ring)
  refine (sqrt_coarseJ_change_comparator hb hσ hσ' hσσ (by positivity) hratio (by positivity)
    hJ).trans ?_
  have hδ : C₃ * s ≤ C₃ := mul_le_of_le_one_right (zero_le_one.trans hC₃)
    ((le_mul_of_one_le_left hs₀.le hL₁).trans hLs)
  have hYs : Real.sqrt a + (1 + M₀) * s + σ⁻¹ * μ = Y + s := by dsimp only [Y]; ring
  change _ ≤ C * (Real.sqrt a + (1 + M₀) * s + σ⁻¹ * μ)
  rw [hYs]
  exact (comparator_numeric hD (zero_le_one.trans hC₃) hs₀.le hY₀ hδ).trans
    (mul_le_mul_of_nonneg_right hCd (by positivity))

end QuenchedIntermittency
