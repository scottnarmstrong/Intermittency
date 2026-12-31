module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.CountBC.AffineExpansion
import AnomalousScaling.Root.CountBC.CubeShift
import AnomalousScaling.Root.ExpA.Estimate
import AnomalousScaling.Root.ExpA.Shift
import AnomalousScaling.Root.Moments.Weights
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Root.Near.Family
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# An expansion for each ancestor top-cube error

AZ, sections/07-root.tex:452–458. The change of skew gauge is outside
measurable at the ancestor and hence at the descendant.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem topPlus_near {d : ℕ} (W : Window d) {x : Vec d}
    (hx : x ∈ W.family .plus (W.scale + 2)) :
    W.IsNear (rotCube (W.rot : Mat d) x (W.scale + 2)) := by
  let i := W.scale + 2
  obtain ⟨_, ⟨z, hz⟩, w, hsub, hnear⟩ := hx
  let y : Vec d := (3 : ℝ) ^ i • fun j ↦ (w j : ℝ)
  change cube x i ⊆ cube y i at hsub
  have hxy : x ∈ cube y i := hsub (rootNear_mem_cube_iff.2 fun _ ↦ by
    rw [sub_self, abs_zero]
    exact half_pos (zpow_pos three_pos _))
  have he : x = y := by
    ext j
    rw [hz]
    change (3 : ℝ) ^ i * (z j : ℝ) = (3 : ℝ) ^ i * (w j : ℝ)
    have h := rootNear_mem_cube_iff.1 hxy j
    rw [hz] at h
    change |(3 : ℝ) ^ i * (z j : ℝ) - (3 : ℝ) ^ i * (w j : ℝ)| < _ at h
    have hpow : 0 < (3 : ℝ) ^ i := zpow_pos three_pos _
    rw [← mul_sub, abs_mul, abs_of_pos hpow, mul_comm, div_eq_inv_mul,
      mul_lt_mul_iff_left₀ hpow] at h
    have h' : (|(z j - w j : ℤ)| : ℝ) < 1 / 2 := by
      rw [one_div]
      exact_mod_cast h
    have heq : z j = w j := by
      by_contra heq
      have hpos : (0 : ℤ) < |z j - w j| := abs_pos.mpr (sub_ne_zero.mpr heq)
      have h1 : (1 : ℝ) ≤ (|(z j - w j : ℤ)| : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ |z j - w j| by omega)
      linarith only [h1, h']
    rw [heq]
  rw [he]
  exact hnear

/-- Each top-cube error in the canonical plus family of an ancestor has
a rate-zero cubic expansion at the terminal root (AZ 07:452–458). -/
theorem exists_count_chain_cube_expansion_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {cT Ct : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C cRange : ℝ, 1 ≤ C ∧ cRange ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
        ∀ {T : Finset ℤ} {V W : Window d} {cV L : ℤ}, IsRoot h Nstar V cV T →
          V.rot = W.rot → V.scale ≤ W.scale → W.scale - V.scale ≤ (Nstar : ℤ) * h →
          W.scale + 2 ≤ L → outsideSigma M W ≤ outsideSigma M V →
          ∀ x ∈ W.family .plus (W.scale + 2), ∀ CX δcnt ε₀ : ℝ,
          let σ := sigmaBar M
          let rs := rStar cT cstar γ h
          let Y := fun ω ↦ ENNReal.ofReal (homogErrorS (1 / 32 : ℝ) (W.rot : Mat d)
            x (W.scale + 2) (canonicalField M.nu W L .plus ω) (σ W.scale))
          ∃ (ι : Type) (hι : Countable ι),
            let : Countable ι := hι
            ∃ E : RootExpansion M M.nu γ σ CX δcnt ε₀ h T V cV s₀ rs ι Y,
              (∀ j, (E.index j).Admissible 3 0) ∧
              ∀ m ∈ Set.Icc 1 (cRange / (γ * (h : ℝ) ^ 2)),
                E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal m) ≤
                  ENNReal.ofReal (C * Real.sqrt (max p m * γ)) := by
  obtain ⟨Chom, _, hE⟩ := root_expansion_a_pressure d hd cstar κ hc hκ
  obtain ⟨CA, cA, hCA, hcA, hE⟩ := hE Chom le_rfl Nstar s₀ hs₀ cT hcT Ct hCt
  obtain ⟨Cθ, γθ, hCθ, hγθ, hθ⟩ := rootShiftSize_moment d hc.1
  obtain ⟨Cσ, γσ, hCσ, hγσ, hσ⟩ := sigmaBar_root_defect_le d hc.1 hκ.1 hκ.2 (Nstar + 1)
  let cRange := cA / 2
  have hcRange : 0 < cRange := div_pos hcA.1 two_pos
  have hcRangeA : cRange ≤ cA := div_le_self hcA.1.le (by norm_num)
  let B := 18 * Cθ
  let K := Real.sqrt 5 * (1 + B)
  let C := K * (4 * CA) + Real.sqrt 5 * B + 2 * Cσ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC : 1 ≤ C := by dsimp only [C]; nlinarith only [hK, hB, hCσ, hCA, Real.sqrt_nonneg 5]
  obtain ⟨γB, hγB, _, hsmall⟩ := Range.exists_block_length_threshold hκ.1 4
    (a := 1 / 2) (by norm_num) 2 (show 0 < min 1 (1 / (4 * Cσ)) from
      lt_min one_pos (by positivity))
  refine ⟨C, cRange, hC, ⟨hcRange, hcRangeA.trans hcA.2⟩, fun c hc' ↦ ?_⟩
  obtain ⟨γA, hγA, hE⟩ := hE c ⟨hc'.1, hc'.2.trans hcRangeA⟩
  refine ⟨min γA (min γθ (min γσ γB)), ⟨lt_min hγA.1 (lt_min hγθ (lt_min hγσ hγB)),
    (min_le_left ..).trans hγA.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh T V W cV L hroot hR hs hspan hL hout x hx CX δcnt ε₀ σ rs Y
  have hγχ : 0 < γ := hr.1
  have hγ1 : γ ≤ 1 := hr.2.1.trans ((min_le_left ..).trans (hγA.2.trans (by norm_num)))
  have hb := hsmall γ hγχ (hr.2.1.trans
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))) h hh
  have hgsmall := hb.2
  rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hgsmall
  have hh1 : (1 : ℝ) ≤ h := (by norm_num : (1 : ℝ) ≤ 4).trans hb.1
  have hγs : γ ≤ Real.sqrt γ := by
    calc γ = Real.sqrt γ ^ 2 := (Real.sq_sqrt hγχ.le).symm
      _ ≤ Real.sqrt γ := by
        rw [sq]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hγ1)
  have hγh : γ * (h : ℝ) ^ 2 ≤ min 1 (1 / (4 * Cσ)) :=
    (mul_le_mul_of_nonneg_right hγs (sq_nonneg _)).trans hgsmall
  have hγh' : γ * (h : ℝ) ^ 2 ≤ Real.sqrt γ := by
    nth_rw 1 [← Real.sq_sqrt hγχ.le]
    rw [pow_two, mul_assoc]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hgsmall.trans (min_le_left ..))
  let i := W.scale + 2
  let ϑ := Cσ * γ * (h : ℝ) ^ 2
  have hϑ₀ : 0 ≤ ϑ := by dsimp only [ϑ]; positivity
  have hϑ₁ : ϑ ≤ 1 / 4 := by
    rw [show ϑ = Cσ * (γ * (h : ℝ) ^ 2) by dsimp only [ϑ]; ring]
    have := (le_div_iff₀ (show 0 < 4 * Cσ by positivity)).1 (hγh.trans (min_le_right ..))
    nlinarith only [this]
  have hσpos (l : ℤ) : 0 < σ l := Provider.Orlicz.sigmaBar_pos M l
  have hcomp := hσ M hM.2.1
    (hM.1 ▸ hr.2.1.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))) h
    (hM.1.symm ▸ hh) W.scale i (by omega) (by
      have H : (4 : ℤ) ≤ h := by exact_mod_cast hb.1
      have HN : 0 ≤ (Nstar : ℤ) * h := by positivity
      push_cast
      dsimp only [i]
      nlinarith only [H, HN])
  rw [hM.1] at hcomp
  have hrat : |σ W.scale / σ i - 1| ≤ ϑ :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hcomp
  have hR0 : 0 ≤ σ W.scale / σ i := div_nonneg (hσpos _).le (hσpos _).le
  have hR2 : σ W.scale / σ i ≤ 2 := by linarith only [(abs_le.1 hrat).2, hϑ₁]
  let θ := fun ω ↦ ENNReal.ofReal (σ W.scale / σ i) * rootShiftSize M W x i L ω
  let a := fun ω ↦ ENNReal.ofReal (Real.sqrt 5) * (1 + θ ω)
  let b := fun ω ↦ ENNReal.ofReal (Real.sqrt 5) * θ ω + ENNReal.ofReal (2 * ϑ)
  let X := fun ω ↦ ENNReal.ofReal (homogErrorS (1 / 32 : ℝ) (V.rot : Mat d) x i
    (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu (V.rot : Mat d) x i L ω) (σ (min i L)))
  have hθm : Measurable[outsideSigma M W] θ :=
    measurable_const.mul (measurable_rootShiftSize_outside M W x (by omega)
      (by omega))
  have ham : Measurable[outsideSigma M V] a :=
    measurable_const.mul (measurable_const.add (hθm.mono hout le_rfl))
  have hbm : Measurable[outsideSigma M V] b :=
    (measurable_const.mul (hθm.mono hout le_rfl)).add measurable_const
  have hle ω : Y ω ≤ a ω * X ω + b ω := by
    have ht := canonicalPlus_top_shift M.nu_pos W L x hx ω (by norm_num : 0 < (1 / 32 : ℝ))
      le_rfl (hσpos i) (hσpos W.scale) hrat hϑ₁
    let D := matrixOperatorNorm
      (rootCutoffShift M.nu (W.rot : Mat d) x i L ω -
        volumeAverageMat W.bigCube (fun z ↦ coeffField M.nu L ω z - coeffField M.nu W.scale ω z))
    have hD : 0 ≤ D := matrixOperatorNorm_nonneg _
    have hinv := inv_nonneg.2 (hσpos i).le
    have hθ0 : 0 ≤ (σ i)⁻¹ * D := mul_nonneg hinv hD
    have hθr : θ ω = ENNReal.ofReal ((σ i)⁻¹ * D) := by
      change ENNReal.ofReal (σ W.scale / σ i) * ENNReal.ofReal ((σ W.scale)⁻¹ * D) = _
      rw [← ENNReal.ofReal_mul hR0]
      congr 1
      field_simp [(hσpos i).ne', (hσpos W.scale).ne']
    change Y ω ≤ (ENNReal.ofReal (Real.sqrt 5) * (1 + θ ω)) * X ω +
      (ENNReal.ofReal (Real.sqrt 5) * θ ω + ENNReal.ofReal (2 * ϑ))
    dsimp only [X]
    rw [hR, min_eq_left hL]
    rw [hθr, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hθ0,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one hθ0)),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add
        (mul_nonneg (Real.sqrt_nonneg _) hθ0) (mul_nonneg zero_le_two hϑ₀),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg zero_le_one hθ0)) (homogErrorS_nonneg (by norm_num : 0 < (1 / 32 : ℝ)) ..))
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hθ0) (mul_nonneg zero_le_two hϑ₀))]
    exact ENNReal.ofReal_le_ofReal ht
  have hlat : ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun j ↦ (z j : ℝ) := by
    obtain ⟨_, ⟨z, hz⟩, _⟩ := hx
    let n := (i - (V.scale - 2)).toNat
    have hN : (n : ℤ) + (V.scale - 2) = i := by dsimp only [n, i]; omega
    refine ⟨fun j ↦ (3 : ℤ) ^ n * z j, ?_⟩
    rw [hz]
    change (3 : ℝ) ^ i • _ = _
    rw [← hN, zpow_add₀ three_ne_zero, zpow_natCast]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  have hI : i ≤ V.scale + (Nstar : ℤ) * h + 10 := by omega
  have hh' : (blockLength κ γ).toNat = h := by rw [← hh, Int.toNat_natCast]
  have hE' := hE γ p ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩ M hM hrot V cV T
  dsimp only at hE'
  rw [hh'] at hE'
  obtain ⟨ι, hi, E, hEd, _, hEn⟩ := hE' hroot x i L hlat (by omega) hI
    (by omega) (1 / 32) ⟨hs₀.2, by norm_num⟩ CX δcnt ε₀ 3 0 le_rfl
  let : Countable ι := hi
  have hmin : min i L = i := min_eq_left hL
  obtain ⟨F, hF, hnF⟩ := E.exists_affine_majorant (Y := Y) (fun j ↦ (hEd j).1)
    (outsideSigma_le_completedSigma M V) ham hbm (ae_of_all _ hle)
  refine ⟨ι ⊕ Unit, inferInstance, F, hF, ?_⟩
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let μ := completedLaw M
  have hθn (m : ℝ) (hm : 1 ≤ m) : eLpNorm θ (ENNReal.ofReal m) μ ≤
      ENNReal.ofReal (B * Real.sqrt (m * γ)) := by
    have hθ' := hθ M hM.2.1 (hM.1 ▸ hr.2.1.trans ((min_le_right ..).trans (min_le_left ..)))
      W x i L (by omega) (by omega) (topPlus_near W hx) m hm
    rw [hmin, hM.1] at hθ'
    have hpow : (3 : ℝ) ^ (γ * ((i : ℝ) - W.scale)) ≤ 3 := by
      rw [show (i : ℝ) - W.scale = 2 by simp [i]]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [hr.2.1.trans ((min_le_left ..).trans hγA.2)])).trans_eq (Real.rpow_one _)
    have hi' : (i : ℝ) - W.scale = 2 := by simp [i]
    have hr' : eLpNorm (rootShiftSize M W x i L) (ENNReal.ofReal m) μ ≤
        ENNReal.ofReal (9 * Cθ * Real.sqrt (m * γ)) := by
      refine hθ'.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show 1 + (i : ℝ) - W.scale = 3 by linarith only [hi']]
      calc
        _ ≤ Cθ * 3 * 3 * Real.sqrt (m * γ) := by gcongr
        _ = _ := by ring
    rw [rootMoment_const_mul ((measurable_rootShiftSize_outside M W x (by omega)
      (by omega)).mono (outsideSigma_le_completedSigma M W) le_rfl)
      (zero_lt_one.trans_le hm)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hR2) hr').trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp only [B]
    ring
  intro m hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm.1
  have hm₂ : 1 ≤ 2 * m := by linarith only [hm.1]
  have hrange : 2 * m ≤ cA / (γ * (h : ℝ) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hm.2 (show (0 : ℝ) ≤ 2 by norm_num)
    exact h.trans_eq (by dsimp only [cRange]; ring)
  have h2γ : 2 * m * γ ≤ 1 := by
    have hprod := (le_div_iff₀ (show 0 < γ * (h : ℝ) ^ 2 by positivity)).1 hrange
    calc
      _ ≤ 2 * m * (γ * (h : ℝ) ^ 2) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh1)
      _ ≤ cA := hprod
      _ ≤ 1 := hcA.2
  have hmE : 1 ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hm.1
  have hm₂E : 1 ≤ ENNReal.ofReal (2 * m) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hm₂
  have hcst (x q : ℝ) (hq : 0 < q) :
      eLpNorm (fun _ : ℤ → ShellField d ↦ ENNReal.ofReal x) (ENNReal.ofReal q) μ =
        ENNReal.ofReal x := by
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 hq).ne' (NeZero.ne (completedLaw M))]
    simp
  have hAn : eLpNorm a (ENNReal.ofReal (2 * m)) μ ≤ ENNReal.ofReal K := by
    let J : (ℤ → ShellField d) → ℝ≥0∞ := fun _ ↦ 1
    have hJ : Measurable[outsideSigma M W] J := measurable_const
    change eLpNorm (fun ω ↦ ENNReal.ofReal (Real.sqrt 5) * (J + θ) ω) _ μ ≤ _
    rw [rootMoment_const_mul ((hJ.add hθm).mono (outsideSigma_le_completedSigma M W)
      le_rfl) (zero_lt_one.trans_le hm₂)]
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt 5) * (1 + ENNReal.ofReal B) := by
        refine mul_le_mul' le_rfl ((eLpNorm_add_le (f := J) (g := θ) (μ := μ) hm₂E).trans ?_)
        have hθ2 := (hθn (2 * m) hm₂).trans (ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right hB (Real.sqrt_le_one.2 h2γ)))
        have hJn : eLpNorm J (ENNReal.ofReal (2 * m)) μ = 1 := by
          simpa only [J, ENNReal.ofReal_one] using hcst 1 (2 * m) (zero_lt_one.trans_le hm₂)
        rw [hJn]
        exact add_le_add le_rfl hθ2
      _ = _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hB,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hBn : eLpNorm b (ENNReal.ofReal m) μ ≤
      ENNReal.ofReal ((Real.sqrt 5 * B + 2 * Cσ) * Real.sqrt (max p m * γ)) := by
    let U : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.sqrt 5) * θ ω
    let V₀ : (ℤ → ShellField d) → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal (2 * ϑ)
    change eLpNorm (U + V₀) _ μ ≤ _
    refine (eLpNorm_add_le (f := U) (g := V₀) hmE).trans ?_
    change eLpNorm (fun ω ↦ ENNReal.ofReal (Real.sqrt 5) * θ ω) _ μ +
      eLpNorm (fun _ ↦ ENNReal.ofReal (2 * ϑ)) _ μ ≤ _
    rw [rootMoment_const_mul (hθm.mono (outsideSigma_le_completedSigma M W) le_rfl) hm₀,
      hcst _ _ hm₀]
    refine (add_le_add (mul_le_mul' le_rfl (hθn m hm.1)) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hϑ : ϑ ≤ Cσ * Real.sqrt γ := by
      rw [show ϑ = Cσ * (γ * (h : ℝ) ^ 2) by dsimp only [ϑ]; ring]
      exact mul_le_mul_of_nonneg_left hγh' (by positivity)
    have hp1 : 1 ≤ max p m := hm.1.trans (le_max_right ..)
    calc
      _ ≤ Real.sqrt 5 * B * Real.sqrt (max p m * γ) + 2 * (Cσ * Real.sqrt (max p m * γ)) := by
        rw [mul_assoc (Real.sqrt 5)]
        gcongr
        · exact le_max_right .. 
        · exact hϑ.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (le_mul_of_one_le_left hγχ.le hp1)) (by positivity))
      _ = _ := by ring
  have hEn' := hEn (2 * m) ⟨hm₂, hrange⟩
  have hE2 : E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (2 * m)) ≤
      ENNReal.ofReal (4 * CA * Real.sqrt (max p m * γ)) := by
    have hdiff : max (0 : ℝ) ((i : ℝ) - L) = 0 := max_eq_left (sub_nonpos.2 (by exact_mod_cast hL))
    rw [hdiff] at hEn'
    refine hEn'.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [add_zero, mul_zero, Real.rpow_zero, one_mul]
    have hpq : max p (2 * m) ≤ 2 * max p m := by
      refine max_le ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) zero_le_two)
      exact (le_max_left ..).trans (le_mul_of_one_le_left (zero_le_one.trans (hr.2.2.1.trans (le_max_left ..))) (by norm_num))
    have hsq : Real.sqrt (max p (2 * m) * γ) ≤ 2 * Real.sqrt (max p m * γ) := by
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpq hγχ.le)).trans ?_
      rw [mul_assoc, Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
    have hsγ : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
    calc
      _ ≤ CA * (2 * Real.sqrt (max p m * γ)) * 2 := by gcongr; linarith only [hsγ]
      _ = _ := by ring
  have htwo : 2 * ENNReal.ofReal m = ENNReal.ofReal (2 * m) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ENNReal.ofReal_mul zero_le_two]
  refine (hnF CX _ _ hmE ENNReal.ofReal_ne_top).trans ?_
  rw [htwo]
  refine (add_le_add (mul_le_mul' hAn hE2) hBn).trans_eq ?_
  rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [C]
  ring

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem exists_count_chain_cube_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {cT Ct : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C cRange : ℝ, 1 ≤ C ∧ cRange ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
        ∀ {T : Finset ℤ} {V W : Window d} {cV L : ℤ}, IsRoot h Nstar V cV T →
          V.rot = W.rot → V.scale ≤ W.scale → W.scale - V.scale ≤ (Nstar : ℤ) * h →
          W.scale + 2 ≤ L → outsideSigma M W ≤ outsideSigma M V →
          ∀ x ∈ W.family .plus (W.scale + 2), ∀ CX δcnt ε₀ : ℝ,
          let σ := sigmaBar M
          let rs := rStar cT cstar γ h
          let Y := fun ω ↦ ENNReal.ofReal (homogErrorS (1 / 32 : ℝ) (W.rot : Mat d)
            x (W.scale + 2) (canonicalField M.nu W L .plus ω) (σ W.scale))
          ∃ (ι : Type) (hι : Countable ι),
            let : Countable ι := hι
            ∃ E : RootExpansion M M.nu γ σ CX δcnt ε₀ h T V cV s₀ rs ι Y,
              (∀ j, (E.index j).Admissible 3 0) ∧
              ∀ m ∈ Set.Icc 1 (cRange / (γ * (h : ℝ) ^ 2)),
                E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal m) ≤
                  ENNReal.ofReal (C * Real.sqrt (max p m * γ)) := by
  have H := exists_count_chain_cube_expansion_of_one_le d hd hc hκ Nstar hs₀ hcT hCt
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
