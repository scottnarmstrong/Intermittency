module

public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Frozen.Defs.cubeMatrix
public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Increments.Viscous.Forcing
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Exports.ABKInputsP3
import IntermittentField.Frozen.eq_cubeMatrix_iff
import QuenchedIntermittency.Moments.Window.Spatial.Cells
import QuenchedIntermittency.Window.Lower.Main.Gradient
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Dimension.Local.Dirichlet
import ScalarMultifractal.Dimension.Local.Oscillation
import ScalarMultifractal.Dimension.Local.Setting.GoodScale
import ScalarMultifractal.Dimension.Local.Solution
import ScalarMultifractal.Increments.Viscous.Slope

/-! # The comparison on the window of a fine cell (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "The comparison on `W_P`". On a cell of scale `k`
whose scales up to `k + 2 + b` are good, a solution `u` with the cutoff `0` is close to the solution on the window
`W` of the cell with the affine data of the slope closest to `u`: the mean gradient on the cell is close to
the slope, and the cell averages of the gradients differ by little in the average of any order. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted IntermittentField QuenchedIntermittency QuenchedIntermittency.Window
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ} [NeZero d]

/-- **A fine cell.** The scales `k + 1, …, k + 2 + b` around the cell of scale `k` with the centre `3^k z` have
small errors at the matching cutoffs and small bands of shells up to the top scale `L`, and the
window of the cell has few bad scales. -/
structure FineCell (M : ABKModel d) (ε ε₀ δcnt CX : ℝ) (h b : ℕ) (L k : ℤ) (z : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Prop where
  /-- The errors at the matching cutoffs are small. -/
  error : ∀ r ∈ Finset.Icc (k + 1) (k + 2 + b),
    homogErrorS (1 / 32) 1 (latticePt k z) r (coeffField M.nu r ω) (sigmaBar M r) ≤ ε
  /-- The bands of shells up to the top scale are small. -/
  band : ∀ r ∈ Finset.Icc (k + 1) (k + 2 + b), skewSize 1 r (cube (latticePt k z) r) (shellBand ω r L) ≤
    ENNReal.ofReal ((3 : ℝ) ^ (M.gamma * r) * M.gamma ^ (-(3 / 8) : ℝ))
  /-- There are few bad scales. -/
  count : windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ (cellWindow k z) L ω ≤
    ENNReal.ofReal (|Real.log M.gamma| / (16 * CX))

/-- The gradient bound of *Quenched intermittency* on the window of a cell. -/
private theorem cell_gradient_le {n k top : ℤ} (hn : n ≤ k) (htop : k + 2 ≤ top) (z : Fin d → ℤ) {p B : ℝ}
    (Cδ : ℝ) (hp : 0 < p) (hB : 0 ≤ B) (M : ABKModel d) (ω : ℤ → ShellField d) :
    ∀ (ψ : H1Function (cube (latticePt k z) (k + 2))) (g : Vec d → Vec d),
      MemVectorL2 (cube (latticePt k z) (k + 2)) g →
      IsDivFormWeakSolutionOn (coeffField M.nu (k + 2) ω) (cube (latticePt k z) (k + 2)) ψ g →
      normalizedSize (sigmaBar M) Cδ (k + 2) (cube (latticePt k z) (k + 2)) ψ.toFun g ≤ ENNReal.ofReal B →
      ENNReal.ofReal (cellAvg (lowCellsOf n k z) fun y ↦
        vecNorm (volumeAverageVec (cube (latticePt n y) n) ψ.grad) ^ p) ≤
        ENNReal.ofReal ((Real.sqrt d * B) ^ p) *
          ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top (cellWindow k z) ω := by
  have hn' : n + 2 ≤ (cellWindow k z).scale := add_le_add_left hn 2
  obtain ⟨z₀, hz₀⟩ := Moments.qiwinB2_centre_lattice (cellWindow k z) hn'
  have key := fun (ψ : H1Function (cellWindow k z).carrier) (g : Vec d → Vec d)
      (ha : IsUniformlyElliptic (cellWindow k z).carrier (coeffField M.nu (k + 2) ω))
      (hg : MemVectorL2 (cellWindow k z).carrier g)
      (hψ : IsDivFormWeakSolutionOn (coeffField M.nu (k + 2) ω) (cellWindow k z).carrier ψ g) ↦
    qiwinlowB_window_gradient_error_of_pos (V := cellWindow k z) rfl hn' htop hz₀ hp hB M Cδ ω ha ⟨hg, hψ⟩
  rw [cellWindow_carrier] at key
  have hs : lowCellsOf n k z = {y | latticePt n y ∈ cube (cellWindow k z).centre ((cellWindow k z).scale - 2)} := by
    change {y | latticePt n y ∈ cube (latticePt k z) k} = {y | latticePt n y ∈ cube (latticePt k z) (k + 2 - 2)}
    rw [add_sub_cancel_right]
  intro ψ g hg hψ hsize
  rw [hs]
  exact key ψ g (coeffField_isUniformlyElliptic M.nu_pos _ ω (cube_isDomain _ _).2.1) hg hψ hsize

/-- **The comparison on a fine cell.** The constant `C` does not depend on the precision `τ`; the number `b` of
good scales does. The second bound is the Caccioppoli inequality on the inner cube `x + □_{k+1}`. -/
theorem exists_fine_comparison (hd : 2 ≤ d) {cstar ε₀ δcnt CX Cδ : ℝ} (hCδ : 0 < Cδ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hCX : 1 ≤ CX) (hT : IsRegularityTriple d cstar ε₀ δcnt CX) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ b : ℕ, 1 ≤ b ∧ ∃ ε γ₀ H : ℝ, 0 < ε ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ {h : ℕ}, H ≤ (h : ℝ) →
      ∀ (ω ω' : ℤ → ShellField d) {k L : ℤ} (z : Fin d → ℤ), k + 2 + b ≤ L → L ≤ 0 →
      let x := latticePt k z
      let V := cube x (k + 2 + b)
      CutoffsAgree M L V ω ω' → FineCell M ε ε₀ δcnt CX h b L k z ω' →
      skewSize 1 L V (shellBand ω L 0) ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * L) * γ ^ (-(3 / 8) : ℝ)) →
      ∀ u : H1Function V, IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) V u 0 →
      let N := cubeOscillation V (k + 2 + b) u.toFun
      sigmaBar M (k + 2) * N ^ 2 ≤ C * volumeAverage V (fun y ↦ M.nu * vecNormSq (u.grad y)) ∧
      volumeAverage (cube x (k + 1)) (fun y ↦ M.nu * vecNormSq (u.grad y)) ≤ C * sigmaBar M (k + 2) * N ^ 2 ∧
      ∃ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (k + 2)) u.toFun c ζ ∧ vecNorm ζ ≤ C * N ∧
        vecNorm (volumeAverageVec (cube x k) u.grad - ζ) ≤ τ * N ∧
        ∀ {n top : ℤ}, n ≤ k → k + 2 ≤ top → ∀ p : ℝ, 0 < p →
          ENNReal.ofReal (cellAvg (lowCellsOf n k z) fun y ↦
            vecNorm (volumeAverageVec (cube (latticePt n y) n) u.grad -
              matVecMul (cubeMatrix M.nu_pos (k + 2) x (cube (latticePt n y) n) ω') ζ) ^ p) ≤
          ENNReal.ofReal ((τ * N) ^ p) *
            ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top (cellWindow k z) ω' := by
  obtain ⟨-, εs, C', Cch, -, hεs, hC', hCch, H₁⟩ := Dimension.Local.exists_localComparison_solution d hd
  obtain ⟨C, γ₁, hC, hγ₁, H₁⟩ := H₁ cstar hcstar
  obtain ⟨Cd, hCd, H₂⟩ := Dimension.Local.exists_affine_dirichlet d hd
  obtain ⟨Cs, γ₂, hCs, hγ₂, H₃⟩ := exists_mean_gradient_sub_slope_le d hd hcstar.1
  obtain ⟨Ce, hCe, H₆⟩ := exists_energy_le_oscillation d
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₅, hγ₅, hdiff⟩ := hdiff cstar hcstar.1
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hCC : C ≤ C + 18 * Ce * C ^ 2 := le_add_of_nonneg_right (by positivity)
  refine ⟨C + 18 * Ce * C ^ 2, hC.trans hCC, fun τ hτ hτ1 ↦ ?_⟩
  let D : ℝ := 1 + Cs * (3 * C) + Real.sqrt d * ((3 + Cd) * C)
  have hD : 1 ≤ D := by
    have : 0 ≤ Cs * (3 * C) + Real.sqrt d * ((3 + Cd) * C) := by positivity
    dsimp only [D]
    linarith only [this]
  let t : ℝ := τ / D
  have ht : 0 < t := by positivity
  have htD : D * t = τ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (3 : ℝ)⁻¹ < 1)
  let b : ℕ := 4 * (m + 1)
  have hb : (3 : ℝ) ^ (-((b : ℝ) / 4)) ≤ t := by
    refine le_trans ?_ hm.le
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg three_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    dsimp only [b]
    push_cast
    linarith only
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let ε₂ : ℝ := min (min εs t) (min 1 (1 / (2 * C' * Cch * b)))
  have hε₂ : 0 < ε₂ := lt_min (lt_min hεs.1 ht) (lt_min one_pos (by positivity))
  have hε₂t : ε₂ ≤ t := (min_le_left _ _).trans (min_le_right _ _)
  have hε₂1 : ε₂ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : 2 * C' * Cch * b * ε₂ ≤ 1 :=
    (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε, γ₃, hε, hεε, hγ₃, H₄⟩ := exists_cubeError_zero_le d hd hcstar.1 hε₂
  obtain ⟨γ₄, H, hγ₄, H₅⟩ := exists_forcing_size_le d hcstar.1 hCX hT (div_pos ht hCδ)
  refine ⟨b, by omega, ε, min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), H, hε,
    lt_min (lt_min hγ₁.1 hγ₂) (lt_min hγ₃ (lt_min hγ₄ hγ₅.1)), ?_⟩
  intro γ M hM hγ h hh ω ω' k L z hkL hL x V hagree hfine hup u hu N
  simp only [le_min_iff] at hγ
  obtain ⟨⟨hγa, hγb⟩, hγc, hγd, hγe⟩ := hγ
  have hγ1 : γ ≤ 1 := hγa.trans (hγ₁.2.trans (by norm_num))
  have hq : 0 ≤ γ ^ (-(3 / 8) : ℝ) := Real.rpow_nonneg (hM.1 ▸ M.shellPrefix.gamma_pos.le) _
  have hosc (i : ℤ) (f : Vec d → ℝ) : 0 ≤ cubeOscillation (cube x i) i f :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hN : 0 ≤ N := hosc _ _
  have hsub {i : ℤ} (hi : i ≤ k + 2 + b) : cube x i ⊆ V := chainA_cube_subset x hi
  have hmeas (i : ℤ) : MeasurableSet (cube x i) := (cube_isDomain x i).1.measurableSet
  have hell (i : ℤ) (j : ℤ) (ω : ℤ → ShellField d) : IsUniformlyElliptic (cube x i) (coeffField M.nu j ω) :=
    coeffField_isUniformlyElliptic M.nu_pos j ω (cube_isDomain x i).2.1
  -- the errors at the cutoff `0`
  have hself : ∀ r ∈ Finset.Icc (k + 1) (k + 2 + b),
      homogErrorS (1 / 32) 1 x r (coeffField M.nu r ω) (sigmaBar M r) ≤ ε := fun r hr ↦ by
    have hr' := Finset.mem_Icc.1 hr
    exact (homogErrorS_congr_on (by norm_num) (Annealed.sigmaBar M r).2 (hell r r ω) (hell r r ω')
      ((hagree r (hr'.2.trans hkL)).mono (hsub hr'.2))).trans_le (hfine.error r hr)
  have hzero : ∀ r ∈ Finset.Icc (k + 1) (k + 2 + b), cubeError M 0 x r (1 / 32) ω ≤ ε₂ := fun r hr ↦ by
    have hr' := Finset.mem_Icc.1 hr
    refine H₄ γ M hM hγc ω x (hr'.2.trans hkL) hL (hself r hr) ?_ ?_
    · rw [skewSize_congr_on (cube_isDomain x r).1
        ((hagree.shellBand (hr'.2.trans hkL) le_rfl).mono (hsub hr'.2)), ← hM.1]
      exact hfine.band r hr
    · simpa only [sub_self, zpow_zero, div_one, mul_one, ENNReal.ofReal_one, one_mul] using
        (regSkewSize_le_of_subset one_pos one_pos (hsub hr'.2) (le_refl L)).trans (mul_le_mul_right hup _)
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb1
  obtain ⟨c, hc⟩ := affineMinimizer_toLp (cube_isDomain x (k + 2))
    (u.memL2.mono_measure (Measure.restrict_mono (hsub (by omega : k + 2 ≤ k + 2 + b)) le_rfl))
  set ζ := affineSlope (cube x (k + 2)) (cube_isDomain x (k + 2)) _ with hζ
  have hself' (ω : ℤ → ShellField d) : cubeError M (k + 2) x (k + 2) (1 / 32) ω =
      homogErrorS (1 / 32) 1 x (k + 2) (coeffField M.nu (k + 2) ω) (sigmaBar M (k + 2)) :=
    Dimension.Local.cubeError_self M x (k + 2) (1 / 32) ω
  obtain ⟨h₁, h₂, h₃, -⟩ := H₁ γ M hM hγa b k (by omega) x ε₂ ⟨hε₂, (min_le_left _ _).trans (min_le_left _ _)⟩
    hsmall ω (fun r hr ↦ hzero r (Finset.Icc_subset_Icc_left (by omega) hr))
    ((hself' ω).trans_le ((hself (k + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).trans hεε)) u hu c ζ hc
  have hslope : vecNorm ζ ≤ C * N :=
    (le_add_of_nonneg_right (hosc _ _)).trans (h₂ (k + 2) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩))
  have hosc₃ : cubeOscillation (cube x (k + 3)) (k + 3) u.toFun ≤ C * N :=
    (le_add_of_nonneg_left (vecNorm_nonneg _)).trans (h₂ (k + 3) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have hexc : affineExcessScaled (k + 2) (cube x (k + 2)) u.toFun ≤ 2 * C * t * N := by
    refine h₃.trans (mul_le_mul_of_nonneg_right ?_ hN)
    have := mul_le_mul_of_nonneg_left (add_le_add hb hε₂t) hC0.le
    linarith only [this]
  have hσ := (Annealed.sigmaBar M (k + 2)).2
  have hUV₃ : cube x (k + 3) ⊆ V := hsub (by omega)
  have hen := H₆ M ω x (k + 3) ((hzero (k + 3) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).trans hε₂1)
    (u.restrict (cube_isDomain x (k + 3)).1 hUV₃)
    (isDivFormWeakSolutionOn_restrict (cube_isDomain x (k + 3)).1 hUV₃ hu) x (by rw [sub_self, norm_zero]; positivity)
  have hratio : sigmaBar M (k + 3) ≤ 18 * sigmaBar M (k + 2) := by
    refine ((hdiff γ M hM).2 hγe (k + 2) (k + 3) (by omega)).2.1.trans (mul_le_mul_of_nonneg_right ?_ hσ.le)
    have : (3 : ℝ) ^ (γ * (((k + 3 : ℤ) : ℝ) - ((k + 2 : ℤ) : ℝ))) ≤ (3 : ℝ) ^ (2 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      linarith only [hγ1]
    norm_num at this ⊢
    linarith only [this]
  have henergy : volumeAverage (cube x (k + 1)) (fun y ↦ M.nu * vecNormSq (u.grad y)) ≤
      18 * Ce * C ^ 2 * (sigmaBar M (k + 2) * N ^ 2) := by
    have h : volumeAverage (cube x (k + 1)) (fun y ↦ M.nu * vecNormSq (u.grad y)) =
        M.nu * volumeAverage (cube x (k + 3 - 2)) (fun y ↦ vecNormSq (u.grad y)) := by
      rw [show k + 3 - 2 = k + 1 by ring, volumeAverage, volumeAverage, integral_const_mul]
      ring
    rw [h]
    refine hen.trans ?_
    have h' := mul_le_mul hratio (pow_le_pow_left₀ (hosc _ _) hosc₃ 2) (sq_nonneg _) (by positivity)
    have h'' := mul_le_mul_of_nonneg_left h' hCe.le
    refine le_trans (le_of_eq ?_) (h''.trans_eq ?_)
    · rw [mul_assoc]
      rfl
    · ring
  have hN2 : 0 ≤ sigmaBar M (k + 2) * N ^ 2 := mul_nonneg hσ.le (sq_nonneg _)
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hCC (Dimension.Local.volumeAverage_energy_nonneg M.nu_pos.le _ _)),
    ?_, c, ζ, hc, hslope.trans (mul_le_mul_of_nonneg_right hCC hN), ?_, ?_⟩
  · linarith only [henergy, mul_nonneg hC0.le hN2]
  · -- the mean gradient
    let u₃ := u.restrict (cube_isDomain x (k + 3)).1 (hsub (by omega))
    have h := H₃ γ M hM hγb ω x k ((hzero (k + 3) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).trans hε₂1) u₃
      (isDivFormWeakSolutionOn_restrict (cube_isDomain x (k + 3)).1 (hsub (by omega)) hu) c ζ hc
    refine h.trans ?_
    have h' := mul_le_mul ((hzero (k + 1) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)).trans hε₂t) hosc₃ (hosc _ _) ht.le
    have h'' := mul_le_mul_of_nonneg_left (add_le_add hexc h') hCs.le
    refine h''.trans ?_
    rw [← htD]
    have : 0 ≤ (1 + Real.sqrt d * ((3 + Cd) * C)) * t * N := by positivity
    dsimp only [D]
    linarith only [this]
  · intro n top hn htop p hp
    have hWV : cube x (k + 2) ⊆ V := hsub (by omega)
    have hUV : cube x (k + 3) ⊆ V := hsub (by omega)
    have hdom := (isBox_cube x (k + 2)).isDomain
    obtain ⟨F, hF, hFg, hosF⟩ := H₂ M ω' x (k + 2)
      (((hself' ω').trans_le (hfine.error (k + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))).trans (hεε.trans hε₂1)) ζ
    let w := u.restrict (cube_isDomain x (k + 2)).1 hWV
    let g : Vec d → Vec d := fun y ↦ (u.toFun y - volumeAverage (cube x (k + 2)) u.toFun) • bandForcing ω 0 (k + 2) y
    have hg : MemVectorL2 (cube x (k + 2)) g := band_forcing_memL2 hdom ω 0 (k + 2) w.memL2 _
    have hw : IsDivFormWeakSolutionOn (coeffField M.nu (k + 2) ω') (cube x (k + 2)) w g := by
      have h := weak_change_cutoff hdom M.nu_pos ω 0 (k + 2) MemLp.zero
        (isDivFormWeakSolutionOn_restrict (cube_isDomain x (k + 2)).1 hWV hu)
        (Filter.EventuallyEq.refl _ w.toFun) (volumeAverage (cube x (k + 2)) u.toFun)
      simp only [Pi.zero_apply, zero_add] at h
      exact isDivFormWeakSolutionOn_congr_on (hmeas _) ((hagree (k + 2) (by omega)).mono hWV) h
    have hψ : IsDivFormWeakSolutionOn (coeffField M.nu (k + 2) ω') (cube x (k + 2)) (w - F) g := by
      simpa only [sub_zero] using weak_sub (hell _ _ ω') hg MemLp.zero hw hF
    have hforce := H₅ γ M hM hγd hh ω ω' z (show k + 2 ≤ L by omega) (hagree.mono hUV) (hM.1 ▸ hfine.count)
      (by
        rw [skewSize_congr_on (cube_isDomain x (k + 2)).1
          ((hagree.shellBand (by omega) le_rfl).mono hWV), ← hM.1]
        exact hfine.band (k + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      (by
        simpa only [sub_self, zpow_zero, div_one, mul_one, ENNReal.ofReal_one, one_mul] using
          (regSkewSize_le_of_subset one_pos one_pos hUV (le_refl L)).trans (mul_le_mul_right hup _))
      (u.restrict (cube_isDomain x (k + 3)).1 hUV)
      (isDivFormWeakSolutionOn_restrict (cube_isDomain x (k + 3)).1 hUV hu)
    let B : ℝ := (3 + Cd) * C * t * N
    have hB : 0 ≤ B := by positivity
    have hsize : normalizedSize (sigmaBar M) Cδ (k + 2) (cube x (k + 2)) (w - F).toFun g ≤ ENNReal.ofReal B := by
      have ho : cubeOscillation (cube x (k + 2)) (k + 2) (w - F).toFun ≤ (2 + Cd) * C * t * N := by
        rw [show (w - F).toFun = fun y ↦ u.toFun y - F.toFun y from H1Function.sub_toFun _ _]
        refine (hosF u.toFun w.memL2 c hc).trans ?_
        have h' := mul_le_mul (mul_le_mul_of_nonneg_left (((hself' ω').trans_le
          (hfine.error (k + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))).trans (hεε.trans hε₂t)) hCd.le) hslope
          (vecNorm_nonneg _) (by positivity)
        linarith only [hexc, h']
      have hf := hforce.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hosc₃ (div_pos ht hCδ).le))
      rw [normalizedSize]
      refine (add_le_add (ENNReal.ofReal_le_ofReal ho) (mul_le_mul_right hf _)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hCδ.le, ← mul_assoc, mul_div_cancel₀ _ hCδ.ne',
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [B]
      ring
    have hmain := cell_gradient_le hn htop z Cδ hp hB M ω' (w - F) g hg hψ hsize
    refine le_trans (le_of_eq ?_) (hmain.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) ?_ hp.le)) _))
    · congr 2
      funext y
      have hy : cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube x (k + 2) :=
        (Cells.cube_subset_of_mem hn y.2 (Cells.latticePt_mem_cube n y.1)).trans (chainA_cube_subset _ (by omega))
      have hQ := cube_isDomain (latticePt n (y : Fin d → ℤ)) n
      have : IsFiniteMeasure (volume.restrict (cube (latticePt n (y : Fin d → ℤ)) n)) :=
        isFiniteMeasure_restrict.2 hQ.2.1.measure_lt_top.ne
      have hint (v : H1Function (cube x (k + 2))) (i : Fin d) :
          Integrable (fun p ↦ v.grad p i) (volume.restrict (cube (latticePt n (y : Fin d → ℤ)) n)) :=
        ((v.grad_memL2 i).mono_measure (Measure.restrict_mono hy le_rfl)).integrable one_le_two
      congr 2
      rw [(eq_cubeMatrix_iff M.nu_pos (k + 2) x _ hQ hy ω' _).1 rfl ζ, AnomalousScaling.cubeAverage,
        H1Function.sub_grad]
      funext i
      refine Eq.trans (congrArg (volumeAverage _ (fun p ↦ w.grad p i) - ·) (congrArg (_ * ·) (integral_congr_ae ?_)))
        (volumeAverage_sub (hint w i) (hint F i)).symm
      exact (ae_restrict_of_ae_restrict_of_subset hy hFg.symm).mono fun p hp' ↦ congrFun hp' i
    · rw [← htD]
      have : 0 ≤ (1 + Cs * (3 * C)) * t * N := by positivity
      dsimp only [D, B]
      linarith only [this]

end ScalarMultifractal.Viscous
