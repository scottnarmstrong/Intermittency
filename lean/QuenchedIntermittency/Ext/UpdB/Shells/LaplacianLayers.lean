module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
public import QuenchedIntermittency.Ext.UpdB.Shells.DeepLayers
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.CutoffP3
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import QuenchedIntermittency.Ext.Upd.Annulus.BoundedScaling
import QuenchedIntermittency.Ext.Upd.Annulus.Diagonal
import QuenchedIntermittency.Ext.UpdB.Shells.Cancellation
import QuenchedIntermittency.Ext.UpdB.Shells.HodgePairs
import QuenchedIntermittency.Ext.UpdB.Shells.MeanResponse
import QuenchedIntermittency.Ext.UpdB.Shells.Potential
import QuenchedIntermittency.Ext.UpdB.Shells.TopLayers

/-! # The upper layers of a cell error for Laplacian shells

The estimate (e.bsA.levels) of `sections/13-bshells.tex` (lines 90–102) for the layers above a fixed
depth `L`, on the event that the matched errors of all cells at depth `L` are small, and the
probability of this event.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The probability that some matched error at a fixed depth is larger than `1 / C`. -/
theorem matchedError_layer_tail (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) {C : ℝ}
    (hC : 1 ≤ C) :
    ∃ δ g : ℝ, 0 < δ ∧ 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ (Q : TriadicCube d) (L : ℕ),
        M.P.toMeasure {ω | ¬ ∀ P ∈ descendantsAtDepth Q L, C * matchedError M P ω ≤ 1} ≤
          ENNReal.ofReal ((3 : ℝ) ^ (d * L) * Real.exp (-(δ / γ))) := by
  obtain ⟨A, G, hA, hG, herr⟩ := Prelim.homogErrorS_tail_and_moment d cstar hc
  obtain ⟨_, _, _, g', _, _, _, hg', hmeas⟩ := matchedCutoff_moments d hc
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let D := C * (A * (1 / 32 : ℝ)⁻¹)
  have hD : 0 < D := by dsimp only [D]; positivity
  let t := min A⁻¹ ((D * Real.exp 1)⁻¹ ^ 2)
  have ht : 0 < t := lt_min (inv_pos.2 hA₀) (by positivity)
  refine ⟨t, min (min G g') (min t (1 / 256)), ht,
    lt_min (lt_min hG.1 hg') (lt_min ht (by norm_num)), ?_⟩
  intro γ hγ hγg M hM hrot Q L
  simp only [le_min_iff] at hγg
  obtain ⟨⟨hγG, hγg'⟩, hγt, hγ₁⟩ := hγg
  let q := t / γ
  have hq : 1 ≤ q := (one_le_div hγ).2 hγt
  have hqA : q ≤ (A * γ)⁻¹ := by
    rw [mul_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hγ.le
  have hqγ : q * γ = t := div_mul_cancel₀ _ hγ.ne'
  have hDt : D * Real.sqrt t ≤ Real.exp (-1) := by
    have h := Real.sqrt_le_sqrt (min_le_right A⁻¹ ((D * Real.exp 1)⁻¹ ^ 2))
    rw [Real.sqrt_sq (by positivity)] at h
    refine (mul_le_mul_of_nonneg_left h hD.le).trans_eq ?_
    rw [mul_inv, mul_inv_cancel_left₀ hD.ne', Real.exp_neg]
  have hcell (P : TriadicCube d) : M.P.toMeasure {ω | 1 < C * matchedError M P ω} ≤
      ENNReal.ofReal (Real.exp (-(t / γ))) := by
    have hEm : Measurable (matchedError M P) :=
      (hmeas γ hγ hγg' M hM hrot P.scale (latticePt P.scale P.index)).1
    have hE (ω : ℤ → ShellField d) : 0 ≤ matchedError M P ω :=
      homogErrorS_nonneg (by norm_num) _ _ _ _ _
    have hmom := (herr γ M hM hrot hγG P.scale (1 / 32) ⟨by linarith only [hγ₁], by norm_num⟩ 1
      (one_mem _) (latticePt P.scale P.index)).2 q hq hqA
    rw [hqγ] at hmom
    have hq₀ : 0 ≤ q := zero_le_one.trans hq
    have hF : Measurable fun ω ↦ ENNReal.ofReal (C * matchedError M P ω) ^ q :=
      ((hEm.const_mul C).ennreal_ofReal).pow_const q
    refine (meas_le_lintegral₀ hF.aemeasurable fun ω hω ↦ ?_).trans ?_
    · have h₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C * matchedError M P ω) :=
        ENNReal.one_le_ofReal.2 (le_of_lt hω)
      exact ENNReal.one_le_rpow h₁ (zero_lt_one.trans_le hq)
    · have hsplit (ω : ℤ → ShellField d) : ENNReal.ofReal (C * matchedError M P ω) ^ q =
          ENNReal.ofReal C ^ q * ENNReal.ofReal (matchedError M P ω) ^ q := by
        rw [ENNReal.ofReal_mul hC₀.le, ENNReal.mul_rpow_of_nonneg _ _ hq₀]
      simp_rw [hsplit]
      rw [lintegral_const_mul _ (hEm.ennreal_ofReal.pow_const q)]
      refine (mul_le_mul_right hmom _).trans ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq₀, ← ENNReal.ofReal_mul hC₀.le, ← mul_assoc C]
      refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hDt) hq₀).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      ring
  have hset : {ω | ¬ ∀ P ∈ descendantsAtDepth Q L, C * matchedError M P ω ≤ 1} ⊆
      ⋃ P ∈ descendantsAtDepth Q L, {ω | 1 < C * matchedError M P ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨P, hP, h⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨P, hP, h⟩
  refine (measure_mono hset).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun P _ ↦ hcell P).trans_eq ?_))
  rw [Finset.sum_const, descendantsAtDepth_card, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast]
  congr 2
  push_cast
  rw [← pow_mul]

/-- The square mean of the band above the cubes of a layer, normalized at a lower scale. -/
private theorem layer_band_mean_le {n : ℤ} {j : ℕ} {ω : ℤ → ShellField d} {Cd M₀ γ : ℝ}
    (hCd : 0 ≤ Cd)
    (hcan : ∀ r : ℕ, 1 ≤ r → cellAvg (cellIndex d (n - 2 - r) n) (fun y ↦
      matrixOperatorNorm (volumeAverageMat (cube (latticePt (n - 2 - r) (y : Fin d → ℤ))
        (n - 2 - r)) (shellBand ω (n - 2 - r) (n - 2))) ^ 2) ≤
          Cd * M₀ ^ 2 * r * (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2))) :
    descendantsAverage (originCube d n) j (fun P ↦ matrixOperatorNorm
      (volumeAverageMat (openCubeSet P) (shellBand ω (min P.scale (n - 2)) (n - 2))) ^ 2) ≤
        Cd * M₀ ^ 2 * j * (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2)) := by
  let G := (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2))
  have hG : 0 < G := by dsimp only [G]; positivity
  rcases Nat.lt_or_ge j 3 with hj | hj
  · refine le_trans (descendantsAverage_le_descendantsAverage (G := fun _ ↦ 0) _ j
      fun P hP ↦ ?_) ?_
    · have hs : P.scale = n - j := scale_eq_sub_of_mem_descendantsAtDepth hP
      have h₀ : shellBand ω (min P.scale (n - 2)) (n - 2) = fun _ ↦ 0 := by
        funext x
        rw [min_eq_right (by omega), shellBand, sub_self]
      have havg : volumeAverageMat (openCubeSet P) (fun _ ↦ (0 : Mat d)) = 0 := by
        ext a b
        simp [volumeAverageMat, volumeAverage]
      rw [h₀, havg, matrixOperatorNorm_zero]
      norm_num
    · rw [descendantsAverage_const]
      positivity
  · have hr := hcan (j - 2) (by omega)
    have hk : n - 2 - ((j - 2 : ℕ) : ℤ) = n - j := by omega
    rw [hk, cellAvg_eq_descendantsAverage n j (fun y ↦ matrixOperatorNorm
      (volumeAverageMat (cube (latticePt (n - j) y) (n - j)) (shellBand ω (n - j) (n - 2))) ^ 2)] at hr
    refine le_trans (descendantsAverage_le_descendantsAverage _ j fun P hP ↦ ?_)
      (hr.trans ?_)
    · have hs : P.scale = n - j := scale_eq_sub_of_mem_descendantsAtDepth hP
      rw [min_eq_left (by omega), openCubeSet_eq_cube]
      change matrixOperatorNorm (volumeAverageMat (cube (latticePt P.scale P.index) P.scale) _) ^ 2 ≤ _
      rw [hs]
    · have : ((j - 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 2
      gcongr

/-- The estimate of the layers above the depth `L`, on one event of full probability. -/
theorem ae_top_layerResponse_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C g : ℝ, 1 ≤ C ∧ 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ M₂ : ℝ, 0 < M₂ →
      (∀ᵐ ω ∂M.P.toMeasure, IsLaplacianShell (ω 0) M₂) → ∀ L : ℕ, 2 ≤ L →
      C * (1 + M₂) * (L : ℝ) ^ 2 * Real.sqrt γ ≤ 1 →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (j : ℕ), j ≤ L →
        (∀ P ∈ descendantsAtDepth (originCube d n) L, C * matchedError M P ω ≤ 1) →
        layerResponse M n j ω ≤ C * γ * layerSquare M (originCube d n) L ω +
          C * (1 + M₂) ^ 2 * ((j : ℝ) + 1) * γ := by
  obtain ⟨Cd, hCd, hcan⟩ := divForm_cancellation d hd
  obtain ⟨C₁, g₁, hC₁, hg₁, htop⟩ := top_response_le d hd hc.1
  obtain ⟨C₂, g₂, hC₂, hg₂, hσr⟩ := abs_sigmaBar_ratio_sub_one_le d hc.1
  have hC₁₀ := zero_le_one.trans hC₁
  let C := C₁ + C₂ + 3 * C₁ ^ 2 * (1 + C₂ ^ 2 * Cd)
  have hS : 0 ≤ C₂ ^ 2 * Cd := by positivity
  have hCa : C₁ ≤ C := by dsimp only [C]; nlinarith only [hC₂, hS, sq_nonneg C₁]
  have hCb : C₂ ≤ C := by dsimp only [C]; nlinarith only [hC₁, hS, sq_nonneg C₁]
  have hCc : 3 * C₁ ^ 2 * (1 + C₂ ^ 2 * Cd) ≤ C := by dsimp only [C]; linarith only [hC₁, hC₂]
  have hC : 1 ≤ C := hC₁.trans hCa
  refine ⟨C, min (min g₁ g₂) (1 / 4), hC, lt_min (lt_min hg₁ hg₂) (by norm_num), ?_⟩
  intro γ hγ hγg M hM hrot M₂ hM₂ hlap L hL hsmall
  have hγM : M.gamma = γ := hM.1
  have hγ₁ : γ ≤ 1 / 4 := hγg.trans (min_le_right _ _)
  have hγg₁ : γ ≤ g₁ := hγg.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγg₂ : γ ≤ g₂ := hγg.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdiv : ∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M₂ :=
    hlap.mono fun _ h ↦ isDivFormShell_of_isLaplacianShell h
  have hL₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hs₀ : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hsm : C₁ * (1 + M₂) * (L : ℝ) ^ 2 * Real.sqrt γ ≤ 1 := le_trans (by gcongr) hsmall
  have hLγ : (L : ℝ) * Real.sqrt γ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hs₀) hsmall
    have h₁ : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL₂]
    have h₂ : 1 ≤ C * (1 + M₂) := one_le_mul_of_one_le_of_one_le hC (by linarith only [hM₂])
    exact h₁.trans (le_mul_of_one_le_left (by positivity) h₂)
  filter_upwards [Cutoff.ae_lowerTailGood M, ae_shellSize_le_of_bounded M (hdiv.mono fun _ h ↦ h.1),
    ae_laplacianShell_hodgePairs M hM₂ hlap,
    hcan cstar hc.1 hc.2 γ hγ hγ₁ M hM hrot M₂ hM₂ hdiv] with ω hgood hω hhodge hω₂ n j hj hcells
  have hcan' (r : ℕ) (hr : 1 ≤ r) := hω₂ 0 n r hr
  simp only [zero_add] at hcan'
  let Q := originCube d n
  let σ := sigmaBar M (n - L)
  have hσ : 0 < σ := (Annealed.sigmaBar M (n - L)).2
  let E (P : TriadicCube d) := matchedError M P ω
  let μ (P : TriadicCube d) := matrixOperatorNorm
    (volumeAverageMat (openCubeSet P) (shellBand ω (min P.scale (n - 2)) (n - 2)))
  have hpt (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q j) :
      coarseJ (openCubeSet P) (coeffField M.nu (n - 2) ω).toFun (sigmaBar M (n - 2)) ≤
        3 * C₁ ^ 2 * (descendantsAverage P (L - j) (fun R ↦ E R ^ 2) +
          ((1 + M₂) ^ 2 * γ + σ⁻¹ ^ 2 * μ P ^ 2)) := by
    have hs : P.scale = n - j := scale_eq_sub_of_mem_descendantsAtDepth hP
    have hk : P.scale - ((L - j : ℕ) : ℤ) = n - L := by omega
    have h := htop M hM.2.1 (hγM ▸ hγg₁) (hγM ▸ hγ₁) M₂ hM₂.le L (by omega) (hγM ▸ hsm) ω hgood hω
      hhodge P (L - j) (n - 2) (by omega) (by omega) (Nat.sub_le _ _) fun R hR ↦ by
        have hmem := mem_descendantsAtDepth_add_local hP hR
        rw [Nat.add_sub_cancel' hj] at hmem
        exact (mul_le_mul_of_nonneg_right hCa
          (homogErrorS_nonneg (by norm_num) _ _ _ _ _)).trans (hcells R hmem)
    rw [hk, hγM] at h
    set a := descendantsAverage P (L - j) fun R ↦ E R ^ 2
    have ha : 0 ≤ a := descendantsAverage_nonneg _ _ _ fun _ _ ↦ sq_nonneg _
    change _ ≤ C₁ * (Real.sqrt a + (1 + M₂) * Real.sqrt γ + σ⁻¹ * μ P) at h
    have hJ₀ := coarseJ_nonneg (openCubeSet P) (coeffField M.nu (n - 2) ω).toFun (sigmaBar M (n - 2))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt hJ₀, mul_pow] at hsq
    refine hsq.trans ?_
    rw [mul_comm 3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have e₁ := Real.sq_sqrt ha
    have e₂ := Real.sq_sqrt hγ.le
    set x := Real.sqrt a
    have e₃ : ((1 + M₂) * Real.sqrt γ) ^ 2 = (1 + M₂) ^ 2 * γ := by rw [mul_pow, e₂]
    rw [← e₁, ← e₃, ← mul_pow]
    nlinarith only [sq_nonneg (x - (1 + M₂) * Real.sqrt γ), sq_nonneg (x - σ⁻¹ * μ P),
      sq_nonneg ((1 + M₂) * Real.sqrt γ - σ⁻¹ * μ P)]
  refine (descendantsAverage_le_descendantsAverage Q j hpt).trans ?_
  have hE₁ (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q L) : E R ≤ 1 := by
    have h₀ : 0 ≤ E R := homogErrorS_nonneg (by norm_num) _ _ _ _ _
    exact (le_mul_of_one_le_left h₀ hC).trans (hcells R hR)
  have hsquare : descendantsAverage Q j (fun P ↦ descendantsAverage P (L - j) fun R ↦ E R ^ 2) =
      γ * layerSquare M Q L ω := by
    rw [← descendantsAverage_add_eq_descendantsAverage_descendantsAverage, Nat.add_sub_cancel' hj,
      layerSquare, ← descendantsAverage_mul_left]
    unfold descendantsAverage
    refine congrArg _ (Finset.sum_congr rfl fun R hR ↦ ?_)
    rw [ite_eq_left (hE₁ R hR), hγM, mul_div_cancel₀ _ hγ.ne']
  have hband : σ⁻¹ ^ 2 * descendantsAverage Q j (fun P ↦ μ P ^ 2) ≤
      C₂ ^ 2 * Cd * (M₂ ^ 2 * j * γ) := by
    have h₁ := layer_band_mean_le (j := j) hCd.le hcan'
    have h₂ := (hσr M hM.2.1 (hγM ▸ hγg₂) (by rw [hγM]; linarith only [hγ₁]) (n - L) (n - 2) L
      (by omega) (by push_cast; linarith only) (hγM ▸ hLγ)).2.2
    rw [hγM] at h₂
    have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le] at h₃
    have h₄ : ((3 : ℝ) ^ (γ * ((n - 2 : ℤ) : ℝ))) ^ 2 = (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2)) := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      congr 1
      push_cast
      ring
    rw [h₄] at h₃
    calc
      _ ≤ σ⁻¹ ^ 2 * (Cd * M₂ ^ 2 * j * (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2))) :=
        mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ = Cd * M₂ ^ 2 * j * (σ⁻¹ ^ 2 * (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2))) := by ring
      _ ≤ Cd * M₂ ^ 2 * j * (C₂ ^ 2 * γ) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by ring
  rw [descendantsAverage_mul_left, descendantsAverage_add, descendantsAverage_add, hsquare,
    descendantsAverage_const, descendantsAverage_mul_left]
  have hY := layerSquare_nonneg M Q L ω
  let T := 3 * C₁ ^ 2
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hTC : T * (1 + C₂ ^ 2 * Cd) ≤ C := hCc
  have hTC' : T ≤ C := (le_mul_of_one_le_right hT (by linarith only [hS])).trans hTC
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hM : M₂ ^ 2 ≤ (1 + M₂) ^ 2 := pow_le_pow_left₀ hM₂.le (by linarith only) 2
  calc
    _ ≤ T * (γ * layerSquare M Q L ω + ((1 + M₂) ^ 2 * γ + C₂ ^ 2 * Cd * (M₂ ^ 2 * j * γ))) := by
      dsimp only [T]
      gcongr
    _ ≤ T * (γ * layerSquare M Q L ω +
        (1 + C₂ ^ 2 * Cd) * ((1 + M₂) ^ 2 * ((j : ℝ) + 1) * γ)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hT
      have h₁ : M₂ ^ 2 * j * γ ≤ (1 + M₂) ^ 2 * ((j : ℝ) + 1) * γ := by
        gcongr
        linarith only
      have h₂ : (1 + M₂) ^ 2 * γ ≤ (1 + M₂) ^ 2 * ((j : ℝ) + 1) * γ := by
        refine mul_le_mul_of_nonneg_right ?_ hγ.le
        exact le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hj₀])
      linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hS]
    _ = T * (γ * layerSquare M Q L ω) +
        T * (1 + C₂ ^ 2 * Cd) * ((1 + M₂) ^ 2 * ((j : ℝ) + 1) * γ) := by ring
    _ ≤ C * (γ * layerSquare M Q L ω) + C * ((1 + M₂) ^ 2 * ((j : ℝ) + 1) * γ) := by gcongr
    _ = _ := by ring

end QuenchedIntermittency
