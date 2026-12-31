module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.cubeMatrix
public import ScalarMultifractal.Increments.Viscous.Cell
public import ScalarMultifractal.Increments.Viscous.Path
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.RegAB.Skew
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.LLN.Samp
import IntermittentField.Exponents.Second.Det
import QuenchedIntermittency.Ext.Good.Ceiling
import QuenchedIntermittency.Lower.Main.Constants
import QuenchedIntermittency.Lower.Main.GoodScale
import QuenchedIntermittency.Lower.Main.LocalExcess

/-! # The moment on a good cell (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "From `Q` to `P`". The solution is
almost affine on the window of a good cell `Q`, so that its slope on the window of the tested cell `K` in `Q` is
comparable with its slope on the window of `Q`. The moment on `K` is then a lower bound for the moment on `Q`, up
to the fraction of the volume of `Q` that `K` occupies. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted IntermittentField IntermittentField.Corollaries.LLN QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ}

/-- An average over a cell is at least the average over a smaller cell times the fraction of its volume. -/
private theorem cellAvg_le_of_mem {n k : ℤ} {b : ℕ} (hnk : n ≤ k) {w j : Fin d → ℤ}
    (hw : latticePt k w ∈ cube (latticePt (k + b) j) (k + b)) {F : (Fin d → ℤ) → ℝ} (hF : ∀ y, 0 ≤ F y) :
    ((3 : ℝ) ^ (d * b))⁻¹ * (cellAvg (lowCellsOf n k w) fun y ↦ F y) ≤ cellAvg (lowCellsOf n (k + b) j) fun y ↦ F y := by
  have h₁ := lowCellsOf_finite hnk w
  have h₂ := lowCellsOf_finite (show n ≤ k + b by omega) j
  have hsub : lowCellsOf n k w ⊆ lowCellsOf n (k + b) j := fun y hy ↦
    qilowC_aligned_subcell (by omega) hw hy
  have hc₁ : (h₁.toFinset.card : ℝ) = 3 ^ (d * (k - n).toNat) := by
    rw [← Set.ncard_eq_toFinset_card _ h₁, lowCellsOf_ncard hnk, ncard_cellIndex_eq_pow hnk]
    push_cast; rfl
  have hc₂ : (h₂.toFinset.card : ℝ) = 3 ^ (d * b) * 3 ^ (d * (k - n).toNat) := by
    rw [← Set.ncard_eq_toFinset_card _ h₂, lowCellsOf_ncard (by omega), ncard_cellIndex_eq_pow (by omega),
      show (k + b - n).toNat = b + (k - n).toNat by omega, mul_add, pow_add]
    push_cast; rfl
  rw [cellAvg_eq_sum h₁, cellAvg_eq_sum h₂, hc₁, hc₂, ← div_eq_inv_mul, div_div, mul_comm (3 ^ (d * (k - n).toNat) : ℝ)]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Set.Finite.toFinset_subset_toFinset.2 hsub) fun y _ _ ↦ hF y) (by positivity)

/-- The loss in the slope on a cell that is `5 + b` scales below. -/
private noncomputable def slopeLoss (d b : ℕ) : ℝ := 28 * ((3 : ℝ) ^ (5 + b) * Real.sqrt (((3 : ℝ) ^ (5 + b)) ^ d))

/-- **The slope on the tested cell.** If a function is almost affine on the window of `Q`, its oscillation near the tested
cell and its slope on `Q` are at most a multiple of its slope on the tested cell. -/
private theorem slope_transfer {x y : Vec d} {l : ℤ} {b : ℕ} (hy : y ∈ cube x l) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube x (l + 2)))) {c c' s : ℝ} {ζ ζ' : Vec d}
    (h : IsAffineMinimizer (cube x (l + 2)) F c ζ) (h' : IsAffineMinimizer (cube y (l - 3 - b)) F c' ζ')
    (hs : affineExcessScaled (l + 2) (cube x (l + 2)) F ≤ s * vecNorm ζ) (hs0 : 0 ≤ s) (hs1 : slopeLoss d b * s ≤ 1) :
    vecNorm ζ ≤ 2 * vecNorm ζ' ∧
      cubeOscillation (cube y (l - 3)) (l - 3) F ≤ 4 * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * vecNorm ζ' := by
  have hsub : cube y (l - 3) ⊆ cube x (l + 2) := by
    intro v hv
    have h₁ := mem_cube_iff_norm_sub_lt.1 hv
    have h₂ := mem_cube_iff_norm_sub_lt.1 hy
    have h₃ := norm_sub_le_norm_sub_add_norm_sub v y x
    have h₄ : (3 : ℝ) ^ (l - 3) ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [mem_cube_iff_norm_sub_lt, zpow_add₀ three_ne_zero]
    norm_num
    linarith only [h₁, h₂, h₃, h₄, zpow_pos (three_pos : (0 : ℝ) < 3) l]
  have hsub' : cube y (l - 3 - b) ⊆ cube x (l + 2) := (chainA_cube_subset y (by omega)).trans hsub
  have hz := vecNorm_nonneg ζ
  have hex : 0 ≤ affineExcessScaled (l + 2) (cube x (l + 2)) F :=
    mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have h1 : s ≤ 1 := by
    refine le_trans ?_ hs1
    have h3 : (1 : ℝ) ≤ 3 ^ (5 + b) := one_le_pow₀ (by norm_num)
    have h4 : 1 ≤ Real.sqrt (((3 : ℝ) ^ (5 + b)) ^ d) := Real.one_le_sqrt.2 (one_le_pow₀ h3)
    have h5 : 1 ≤ slopeLoss d b := by
      unfold slopeLoss
      linarith only [one_le_mul_of_one_le_of_one_le h3 h4]
    exact le_mul_of_one_le_left hs0 h5
  have hdiff := vecNorm_slope_sub_le_of_subset_box (isBox_cube x (l + 2)) (isBox_cube y (l - 3 - b)) hsub' hF h h'
  rw [chain_volume_cube, chain_volume_cube, ← div_pow, ← zpow_sub₀ three_ne_zero,
    show l + 2 - (l - 3 - (b : ℤ)) = ((5 + b : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at hdiff
  have hd2 : vecNorm (ζ' - ζ) ≤ 1 / 2 * vecNorm ζ := by
    have h₁ : vecNorm (ζ' - ζ) ≤ slopeLoss d b / 2 * affineExcessScaled (l + 2) (cube x (l + 2)) F :=
      hdiff.trans_eq (by unfold slopeLoss; ring)
    have h₂ : 0 ≤ slopeLoss d b / 2 := by unfold slopeLoss; positivity
    have h₃ := mul_le_mul_of_nonneg_left hs h₂
    have h₄ := mul_le_mul_of_nonneg_right hs1 hz
    linarith only [h₁, h₃, h₄]
  have hζ : vecNorm ζ ≤ 2 * vecNorm ζ' := by
    have h₁ : vecNorm ζ ≤ vecNorm ζ' + vecNorm (ζ' - ζ) := by
      have := norm_sub_le (WithLp.toLp 2 ζ') (WithLp.toLp 2 (ζ' - ζ))
      rwa [← WithLp.toLp_sub, sub_sub_cancel] at this
    linarith only [h₁, hd2]
  refine ⟨hζ, ?_⟩
  have hosc := LocalStability.collar_cubeOscillation_le hsub hF
  rw [show ((l + 2 : ℤ) : ℝ) - ((l - 3 : ℤ) : ℝ) = 5 by push_cast; ring] at hosc
  have hO : cubeOscillation (cube x (l + 2)) (l + 2) F ≤ 2 * vecNorm ζ := by
    have h₁ := (two_pyth (isBox_cube x (l + 2)) hF h).2
    rw [← vecNorm_sq_eq_vecNormSq] at h₁
    have h₂ : affineExcessScaled (l + 2) (cube x (l + 2)) F ≤ vecNorm ζ := hs.trans (mul_le_of_le_one_left hz h1)
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith only [h₁, pow_le_pow_left₀ hex h₂ 2, sq_nonneg (vecNorm ζ)]
  refine hosc.trans ?_
  have : (0 : ℝ) < 3 ^ ((1 + (d : ℝ) / 2) * 5) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left (hO.trans (mul_le_mul_of_nonneg_left hζ zero_le_two)) this.le]

/-- The skew part of the shells above a cell, on a subset of the window of the cell. -/
private theorem skewSize_band_le [NeZero d] {M : ABKModel d} {γ cstar : ℝ} (hM : IsShellModel M γ cstar) (hγ : γ ≤ 1)
    {ω : ℤ → ShellField d} {l : ℤ} {j : Fin d → ℤ} (h : LowTopSkew M ω 0 l j) {V : Set (Vec d)}
    (hV : V ⊆ cube (latticePt l j) (l + 2)) :
    skewSize 1 (l + 2) V (shellBand ω (l + 2) 0) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) * γ ^ (-(3 / 8) : ℝ)) := by
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hd : 1 ≤ (d : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast Nat.pos_of_neZero d) (by norm_num)
  have h₁ := regSkewSize_le_of_subset (K := shellBand ω (l + 2) 0) one_pos one_pos hV (le_refl (l + 2))
  rw [sub_self, zpow_zero, mul_one, div_one, ENNReal.ofReal_one, one_mul] at h₁
  refine h₁.trans ?_
  unfold LowTopSkew lowSkewTop at h
  rw [hM.1] at h
  set t := (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) with ht
  have ht0 : 0 < t := by positivity
  have hinv : (3 : ℝ) ^ (-γ * ((l + 2 : ℤ) : ℝ)) = t⁻¹ := by rw [ht, neg_mul, Real.rpow_neg zero_le_three]
  rw [hinv] at h
  calc skewSize 1 (l + 2) (cube (latticePt l j) (l + 2)) (shellBand ω (l + 2) 0)
      = ENNReal.ofReal (t * t⁻¹) * skewSize 1 (l + 2) (cube (latticePt l j) (l + 2)) (shellBand ω (l + 2) 0) := by
        rw [mul_inv_cancel₀ ht0.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal t * (ENNReal.ofReal ((d : ℝ) ^ (3 / 2 : ℝ) * t⁻¹) *
          skewSize 1 (l + 2) (cube (latticePt l j) (l + 2)) (shellBand ω (l + 2) 0)) := by
        rw [ENNReal.ofReal_mul ht0.le, mul_assoc]
        gcongr
        exact le_mul_of_one_le_left (inv_nonneg.2 ht0.le) hd
    _ ≤ ENNReal.ofReal t * ENNReal.ofReal (γ ^ (-(1 / 8 : ℝ))) := by gcongr; exact h
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul ht0.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ (by norm_num)) ht0.le)

variable [NeZero d]

omit [NeZero d] in
/-- The energy of a function with the gradient `g` on a cell. -/
private theorem energy_average_eq {ν : ℝ} {W : Set (Vec d)} {u g : Vec d → Vec d}
    (hu : u =ᵐ[volume.restrict W] g) (x : Vec d) {s : ℤ} (hs : cube x s ⊆ W) :
    ν * volumeAverage (cube x s) (fun p ↦ vecNormSq (u p)) =
      (∫ y in cube x s, ν * vecNormSq (g y)) / ((3 : ℝ) ^ s) ^ d := by
  have h : ∫ y in cube x s, vecNormSq (u y) = ∫ y in cube x s, vecNormSq (g y) :=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs hu).mono fun y hy ↦ by simp only [hy])
  rw [volumeAverage, chain_volume_cube, h, integral_const_mul, mul_div_assoc, div_eq_inv_mul]

/-- The elementary comparison of the constants at the end of the proof. -/
private theorem moment_const_le {a K q r N cw p : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hq : 0 < q) (hq1 : q ≤ 1) (hr : 0 ≤ r)
    (hN : r ≤ K * N) (hcw0 : 0 ≤ cw) (hcw : cw ≤ 2 * (a / K * q)) (hp : 2 ≤ p) :
    4 / 5 * (cw * r / 2) ^ p ≤ q * (a * N) ^ p := by
  have h₁ : cw * r / 2 ≤ q * (a * N) := by
    have h : cw * r ≤ 2 * (a / K * q) * (K * N) := mul_le_mul hcw hN hr (by positivity)
    have h' : 2 * (a / K * q) * (K * N) = 2 * (q * (a * N)) := by field_simp
    linarith only [h, h']
  have hN0 : 0 ≤ N := nonneg_of_mul_nonneg_right (hr.trans hN) hK
  have h₂ : (cw * r / 2) ^ p ≤ (q * (a * N)) ^ p := Real.rpow_le_rpow (by positivity) h₁ (by linarith only [hp])
  rw [Real.mul_rpow hq.le (by positivity)] at h₂
  have h₃ : q ^ p ≤ q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq hq1 (show 1 ≤ p by linarith only [hp])
  have h₄ : 0 ≤ (cw * r / 2) ^ p := by positivity
  linarith only [h₂, h₄, mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (a * N) ^ p by positivity)]

/-- **The numbers of a good cell.** The solution has a slope `r` and an oscillation `m` on a good cell which control its
energy; if the oscillation is at most a multiple of the slope, the moment in the directions close to `e` is at
least a multiple of `r ^ p S`. -/
theorem exists_cell_numbers (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {T : TestConstants d}
    (hT : T.Admissible) (hreg : IsRegularityTriple d cstar T.ε₀ T.δcnt T.CX) :
    ∃ (B Cc cw ε₁ : ℝ) (b bQ : ℕ) (ε εQ γ₀ H : ℝ), 0 < B ∧ 0 < Cc ∧ 16 * Cc * B * ε₁ ^ 2 ≤ 1 / 25 ∧ 0 < cw ∧ cw ≤ 1 ∧
      0 < ε ∧ εQ ∈ Set.Ioc 0 (1 / 4) ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ {h : ℕ}, H ≤ (h : ℝ) → ∀ {p : ℝ}, 2 ≤ p →
      ∀ {ω : ℤ → ShellField d} {e : Vec d} {n k l : ℤ} {j : Fin d → ℤ} {S : ℝ≥0∞}
        {bad : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d)},
      n ≤ k → k + 7 + 2 * b ≤ l → γ * (((l - 5 - b : ℤ) : ℝ) - k) ≤ 1 → l + 2 + bQ ≤ 0 →
      sigmaBar M (l + 2) ≤ 2 * sigmaBar M (l + 2 + bQ) → cube (latticePt l j) (l + 2 + bQ) ⊆ cube 0 0 →
      ω ∈ goodEvent M εQ bQ b bad l j →
      (∀ w ω', ω' ∉ bad l w → ∃ f : Vec d, vecNorm f = 1 ∧
        LargeCell T M ε b h p n (l + 2) k (l - 5 - b) e f S w ω') →
      ∀ ξ v : Vec d, vecNorm v = 1 → vecNorm (v - e) ≤ T.δ →
      let g := solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0
      ∃ r m : ℝ, 0 ≤ r ∧ 0 ≤ m ∧
        ∫ x in cube (latticePt l j) l, M.nu * vecNormSq (g x) ≤
          16 * Cc * (sigmaBar M (l + 2) * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r ^ 2 + ε₁ ^ 2 * m ^ 2)) ∧
        sigmaBar M (l + 2) * m ^ 2 ≤
          B * ((∫ x in cube (latticePt l j) (l + 2 + bQ), M.nu * vecNormSq (g x)) / ((3 : ℝ) ^ (l + 2 + bQ)) ^ d) ∧
        (m ^ 2 ≤ B / (3 / (200 * Cc)) * r ^ 2 → ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * S ≤
          ENNReal.ofReal (cellAvg (lowCellsOf n l j) fun z ↦
            |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n z) n) ω) ξ)| ^ p)) := by
  obtain ⟨B, Cc, hB, hCc, Hloc⟩ := qilowC_local_energy d
  have hA : 1 ≤ 4 * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) := by
    linarith only [Real.one_le_rpow (show (1 : ℝ) ≤ 3 by norm_num) (show 0 ≤ (1 + (d : ℝ) / 2) * 5 by positivity)]
  obtain ⟨b, -, ε, γ₁, H, hε, hγ₁, Hmom⟩ := exists_largeCell_moment hd hcstar hT hreg hA
  set A : ℝ := 4 * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hloss : 0 < slopeLoss d b := by unfold slopeLoss; positivity
  set AQ : ℝ := B / (3 / (200 * Cc)) with hAQ
  have hAQ0 : 0 < AQ := by positivity
  obtain ⟨ε₁, hε₁, hε₁B, hε₁s, -⟩ := qilowC_choose_tolerances (C := 1) (εstar := 1) (q := 1) hB hCc hAQ0 hloss one_pos
    one_pos one_pos 0
  obtain ⟨bQ, εQ, -, hεQ, Hex⟩ := qilowC_actual_excess d hε₁.1
  let K : ℝ := 2 * Real.sqrt (192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)))
  have hK : 0 < K := by positivity
  let a : ℝ := T.cdir * T.δ₀ / (2 * A)
  have ha : 0 < a := div_pos (mul_pos hT.cdir hT.δ₀) (by positivity)
  let q : ℝ := ((3 : ℝ) ^ (d * (5 + b)))⁻¹
  have hq : 0 < q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine ⟨B, Cc, min 1 (2 * (a / K * q)), ε₁, b, bQ, ε, εQ, min γ₁ 1, H, hB, hCc, hε₁B,
    lt_min one_pos (by positivity), min_le_left .., hε, hεQ, lt_min hγ₁ one_pos, ?_⟩
  intro γ M hM hγ h hh p hp ω e n k l j S bad hnk hkl hγk hl hσ hV hω hbad ξ v hv hve g
  obtain ⟨htop, hskew, w, ω', hw, hag, hw'⟩ := hω
  obtain ⟨f, hf, hcell⟩ := hbad w ω' hw'
  set x := latticePt l j
  obtain ⟨u, -, hug, hu, -⟩ := exists_twoLevel_affine_h1 (LocalStability.isOpenBoundedConvexDomain_cube (0 : Vec d) 0)
    (cube_isDomain 0 0) (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ
  have hW : cube x (l + 2) ⊆ cube 0 0 := (chainA_cube_subset x (by omega)).trans hV
  have hF : MemLp u.toFun 2 (volume.restrict (cube x (l + 2))) :=
    u.memL2.mono_measure (Measure.restrict_mono hW le_rfl)
  obtain ⟨c, hc⟩ := affineMinimizer_toLp (isBox_cube x (l + 2)).affineDomain hF
  generalize affineSlope (cube x (l + 2)) (isBox_cube x (l + 2)).affineDomain (hF.toLp u.toFun) = ζ at hc
  have hVo := (cube_isDomain x (l + 2 + bQ)).1
  have huV := isDivFormWeakSolutionOn_restrict hVo hV hu
  obtain ⟨hen₁, hen₂⟩ := Hloc M ω hl (hεQ.2.trans (by norm_num)) htop (u.restrict hVo hV) huV c ζ hc hσ
  have hexc := Hex M ω hl ⟨hεQ.1, le_rfl⟩ htop (u.restrict hVo hV) huV
  change _ ≤ B * (M.nu * volumeAverage (cube x (l + 2 + bQ)) fun p ↦ vecNormSq (u.grad p)) at hen₁
  change M.nu * volumeAverage (cube x l) (fun p ↦ vecNormSq (u.grad p)) ≤ _ at hen₂
  rw [energy_average_eq hug x hV] at hen₁
  rw [energy_average_eq hug x ((chainA_cube_subset x (by omega)).trans hV), div_le_iff₀ (by positivity)] at hen₂
  have hE0 : 0 ≤ affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun :=
    mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  change affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun ≤
    ε₁ * cubeOscillation (cube x (l + 2 + bQ)) (l + 2 + bQ) u.toFun at hexc
  refine ⟨vecNorm ζ, cubeOscillation (cube x (l + 2 + bQ)) (l + 2 + bQ) u.toFun, vecNorm_nonneg ζ,
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _), ?_, hen₁, fun hm ↦ ?_⟩
  · refine hen₂.trans ?_
    have h₁ := pow_le_pow_left₀ hE0 hexc 2
    have hσ0 : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
    have h₂ : 0 ≤ 16 * Cc * (sigmaBar M (l + 2) * ((3 : ℝ) ^ l) ^ d) := by positivity
    rw [← vecNorm_sq_eq_vecNormSq]
    have h₃ := mul_le_mul_of_nonneg_left h₁ h₂
    rw [mul_pow] at h₃
    refine le_trans (le_of_eq ?_) ((add_le_add_left h₃
      (16 * Cc * (sigmaBar M (l + 2) * ((3 : ℝ) ^ l) ^ d) * (vecNorm ζ ^ 2 / 12))).trans_eq ?_)
    · change 16 * Cc * sigmaBar M (l + 2) * (vecNorm ζ ^ 2 / 12 +
        affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun ^ 2) * ((3 : ℝ) ^ l) ^ d = _
      ring
    · ring
  -- the slope on the tested cell
  have hs : affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun ≤ ε₁ * Real.sqrt AQ * vecNorm ζ := by
    refine hexc.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (by have := vecNorm_nonneg ζ; positivity)) hε₁.1.le
    rw [mul_pow, Real.sq_sqrt hAQ0.le]
    exact hm
  set y := latticePt (l - 5 - b) w
  have e₁ : l - 5 - (b : ℤ) + 2 + b = l - 3 := by ring
  have e₂ : l - 5 - (b : ℤ) + 2 = l - 3 - b := by ring
  have hyW : cube y (l - 3) ⊆ cube x (l + 2) := by
    intro z hz
    have h₁ := mem_cube_iff_norm_sub_lt.1 hz
    have h₂ := mem_cube_iff_norm_sub_lt.1 hw
    have h₃ := norm_sub_le_norm_sub_add_norm_sub z y x
    have h₄ : (3 : ℝ) ^ (l - 3) ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [mem_cube_iff_norm_sub_lt, zpow_add₀ three_ne_zero]
    norm_num
    linarith only [h₁, h₂, h₃, h₄, zpow_pos (three_pos : (0 : ℝ) < 3) l]
  have htrans {c' : ℝ} {ζ' : Vec d} (h' : IsAffineMinimizer (cube y (l - 5 - b + 2)) u.toFun c' ζ') :=
    slope_transfer hw hF hc (by rwa [e₂] at h') hs (mul_nonneg hε₁.1.le (Real.sqrt_nonneg _))
      (by linarith only [hε₁s, mul_assoc (slopeLoss d b) ε₁ (Real.sqrt AQ)])
  have hKV : cube y (l - 5 - b + 2 + b) ⊆ cube 0 0 := by rw [e₁]; exact hyW.trans hW
  have hKo := (cube_isDomain y (l - 5 - b + 2 + b)).1
  have hKF : MemLp u.toFun 2 (volume.restrict (cube y (l - 5 - b + 2 + b))) :=
    u.memL2.mono_measure (Measure.restrict_mono hKV le_rfl)
  have key := Hmom γ M hM (hγ.trans (min_le_left ..)) hh ω ω' (n := n) (k := k) (l := l - 5 - b) (L := l + 2) w hnk
    (by omega) hγk (by omega) (by omega) (by rw [e₁]; exact hag)
    (skewSize_band_le hM (hγ.trans (min_le_right ..)) hskew (by rw [e₁]; exact hyW)) (p := p) (by linarith only [hp])
    (e := e) hf hcell (u.restrict hKo hKV) (isDivFormWeakSolutionOn_restrict hKo hKV hu)
    (fun c' ζ' h' ↦ by
      have := (htrans h').2
      rwa [← e₁] at this) v hv hve
  change ENNReal.ofReal ((a * cubeOscillation (cube y (l - 5 - b + 2 + b)) (l - 5 - b + 2 + b) u.toFun) ^ p) * S ≤ _ at key
  set N := cubeOscillation (cube y (l - 5 - b + 2 + b)) (l - 5 - b + 2 + b) u.toFun
  have hN0 : 0 ≤ N := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hrN : vecNorm ζ ≤ K * N := by
    obtain ⟨c', ζ', hc'⟩ : ∃ (c' : ℝ) (ζ' : Vec d), IsAffineMinimizer (cube y (l - 5 - b + 2)) u.toFun c' ζ' :=
      (affineMinimizer_toLp (isBox_cube y (l - 5 - b + 2)).affineDomain
      (hKF.mono_measure (Measure.restrict_mono (chainA_cube_subset y (by omega)) le_rfl))).imp
        fun _ h ↦ ⟨_, h⟩
    have h₁ := qgood_affine_slope_sq_le y (l - 5 - b) b hKF hc'
    have h₂ := (htrans hc').1
    have h₃ := le_of_sq_le_sq (a := vecNorm ζ') (b := Real.sqrt (192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ))) * N)
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact h₁) (by positivity)
    exact h₂.trans ((mul_le_mul_of_nonneg_left h₃ zero_le_two).trans_eq (mul_assoc _ _ _).symm)
  have hread (z : lowCellsOf n (l - 5 - b) w) : volumeAverageVec (cube (latticePt n z.1) n) u.grad =
      matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n z.1) n) ω) ξ := by
    have hz : cube (latticePt n z.1) n ⊆ cube 0 0 := (qilowC_aligned_subcell (by omega) z.2).trans
      ((chainA_cube_subset y (by omega)).trans hKV)
    exact (extwo_cubeMatrix_eq_volumeAverage M 0 0 ω ξ hz (ae_restrict_of_ae_restrict_of_subset hz hug)).symm
  have havg := cellAvg_le_of_mem (n := n) (k := l - 5 - b) (b := 5 + b) (by omega) (w := w) (j := j)
    (by rw [show l - 5 - (b : ℤ) + ((5 + b : ℕ) : ℤ) = l by push_cast; ring]; exact hw)
    (F := fun z ↦ |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n z) n) ω) ξ)| ^ p)
    fun z ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [show l - 5 - (b : ℤ) + ((5 + b : ℕ) : ℤ) = l by push_cast; ring] at havg
  have key' : ENNReal.ofReal ((a * N) ^ p) * S ≤ ENNReal.ofReal (cellAvg (lowCellsOf n (l - 5 - b) w) fun z ↦
      |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n z) n) ω) ξ)| ^ p) := by
    refine key.trans_eq (congrArg (fun F ↦ ENNReal.ofReal (cellAvg (lowCellsOf n (l - 5 - b) w) F)) (funext fun z ↦ ?_))
    exact congrArg (fun t ↦ |vecDot v t| ^ p) (hread z)
  calc _ ≤ ENNReal.ofReal (q * (a * N) ^ p) * S := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact moment_const_le ha.le hK hq hq1 (vecNorm_nonneg ζ) hrN
          (le_min zero_le_one (by positivity)) (min_le_right 1 _) hp
    _ = ENNReal.ofReal q * (ENNReal.ofReal ((a * N) ^ p) * S) := by rw [ENNReal.ofReal_mul hq.le, mul_assoc]
    _ ≤ ENNReal.ofReal q * _ := mul_le_mul' le_rfl key'
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hq.le]
        exact ENNReal.ofReal_le_ofReal havg

end ScalarMultifractal.Viscous
