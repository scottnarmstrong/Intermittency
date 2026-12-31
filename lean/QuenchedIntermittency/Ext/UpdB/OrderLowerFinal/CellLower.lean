module

public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.Root.Defs.Expansion
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.FarEvent
public import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.CellBound
public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
public import QuenchedIntermittency.Frozen.Defs.Separation_qibTilde
public import QuenchedIntermittency.Separation.Background.Errors.Jbound
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.TwoLevel.WindowAB.Faces
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockErrors
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Comparison
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.FieldErrors
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Forcing
import QuenchedIntermittency.Moments.Window.Spatial.Geometry

/-!
# The cells of the copy on the good event

Section 11, Step 6h(1)–(4) (`12-order.tex:392–398`). `exists_good_cell_le`: for a sample `ω'` with the bounds
of Step 6d and the growth of Step 6f, and a sample `ω` with the same shells above `l` and off `Q_f`, small
errors on the far cubes, a small canonical error of the root window and the bound `γ^{-1/16}` for its count
exponential, the cell moment `Z_b(ω, ζ̂)` of the root window is at most `2^p` times the cell moment of the
solution cube divided by `a^p`, where `a` is a lower bound of the slope of the solution for `ω'` on `U_*`,
plus `(2κ)^p S*_w`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.OrderBlock QuenchedIntermittency.OrderLowerCopy
open QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

private theorem rpow_seven_sixteenth {γ : ℝ} (hγ : 0 < γ) :
    Real.sqrt γ * γ ^ (-(1 / 16) : ℝ) = Real.sqrt (γ ^ (7 / 8 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_add hγ, ← Real.rpow_mul hγ.le]
  norm_num

/-- **The cells of the copy on the good event** (`12-order.tex:392–398`). -/
theorem exists_good_cell_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    {ε₀ δcnt CX : ℝ} (hCX : 1 ≤ CX) (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX) {Cδ : ℝ}
    (hCδ : 0 ≤ Cδ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 128) {jd N : ℕ} (hN : jd + 4 = 2 * N) (hjd1 : 1 ≤ jd)
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ H δ₀ : ℝ, 0 < δ₀ ∧ ∀ T : ℝ, 1 ≤ T → ∀ C : ℝ, ∃ e₁ γ₀ : ℝ, 0 < e₁ ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, H ≤ (h : ℝ) → ∀ Tm : Finset ℤ, IsMarkedScales h Tm → ∀ n l : ℤ, n + 2 ≤ l →
      l + jd + 4 ≤ 0 → ∀ rs : ℝ, 0 ≤ rs → ∀ p : ℝ, 0 < p →
      ∀ ω ω' : ℤ → ShellField d, Cutoff.LowerTailGood ω → Cutoff.LowerTailGood ω' →
      (∀ k, l < k → ω' k = ω k) → (∀ k ≤ l, ∀ x ∈ (cube (0 : Vec d) (l + jd))ᶜ, ω' k x = ω k x) →
      (∀ k ≤ 0, countShellSup M.gamma k (cube 0 (l + jd + 4)) (ω' k) ≤
        ENNReal.ofReal (qibZetaBound T (l + jd + 4) k)) →
      homogErrorS (1 / 128) 1 0 (l + jd + 4) (qibTilde M.nu ω' 0 (l + jd + 4))
        (sigmaBar M (l + jd + 4)) ≤ C * Real.sqrt M.gamma →
      canonicalError M.nu M.gamma (sigmaBar M) (baseWindow d l) l .plus s rs ω ≤ ENNReal.ofReal e₁ →
      ω ∉ farEvent M jd l e₁ →
      rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h Tm (baseWindow d l) l ω ≤
        ENNReal.ofReal (γ ^ (-(1 / 16) : ℝ)) →
      ∀ y : Vec d, cube 0 (l + jd + 4) ⊆ cube y 0 → ∀ (e : Vec d) (ψ ψ' : H10Function (cube y 0)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube y 0) (affineSolution e ψ) 0 →
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω') (cube y 0) (affineSolution e ψ') 0 →
      (∀ Q : Set (Vec d), Q ⊆ cube y 0 → (IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) →
        matVecMul (cubeMatrix M.nu_pos 0 y Q ω) e = volumeAverageVec Q (affineSolution e ψ).grad) →
      let ξ := cubeSlope 0 (l + jd + 4) (affineSolution e ψ').toFun
      ∀ a : ℝ, 0 < a → a ≤ vecNorm ξ →
      cubeExcess 0 (l + jd + 4) (affineSolution e ψ').toFun ≤ δ₀ * vecNorm ξ →
      ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p (cube 0 (l - 2)) ω ((vecNorm ξ)⁻¹ • ξ)) ≤
        ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (a⁻¹ ^ p) *
          ENNReal.ofReal (lowCellMoment M.nu_pos 0 y n p (cube 0 (l - 2)) ω e) +
          ENNReal.ofReal (κ ^ p) * rootMaximal M Cδ n p l ω) := by
  obtain ⟨A, hA, hcell⟩ := rootCellMoment_le_of_close d hd
  obtain ⟨Cs, δs, hCs, hδs, hslope⟩ := exists_copy_slope_le d hd
  obtain ⟨H, Cf, -, hCf, hforce⟩ := exists_bandForcing_size_le (d := d) hcstar hCX hTriple
  have hd0 : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_neZero d)
  set ε : ℝ := min (1 / 4) (κ / (Real.sqrt d * (2 + 2 * A))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεκ : Real.sqrt d * ((2 + 2 * A) * ε) ≤ κ := by
    have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 4) (κ / (Real.sqrt d * (2 + 2 * A))))
    rw [← hε] at h1
    linarith only [h1]
  set D : ℝ := Cs * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * jd) with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hCs
    (Real.one_le_rpow (by norm_num) (by positivity))
  have hD0 : 0 < D := by linarith only [hD1]
  set δ₀ : ℝ := min (1 / 4) (ε / (2 * D)) with hδ₀
  set δ₁ : ℝ := min δs (ε / (2 * D)) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδs (by positivity)
  refine ⟨H, δ₀, lt_min (by norm_num) (by positivity), fun T hT C ↦ ?_⟩
  obtain ⟨e₁, γ₁, he₁, hγ₁, herr⟩ := exists_copy_error_le d hd hcstar hs hs' hN hT
    (lt_min hε0 hδ₁0)
  set S : ℝ := 6 * (Real.sqrt T * 3 ^ (jd + 4)) with hS
  have hS0 : 0 < S := by have := Real.sqrt_pos.2 (zero_lt_one.trans_le hT); positivity
  obtain ⟨γ₂, hγ₂, hforce⟩ := hforce S hS0
  obtain ⟨γ₃, hγ₃, h3⟩ := OrderLowerBlock.exists_mul_sqrt_le C hδ₁0
  obtain ⟨g₄, hg₄, h4⟩ := OrderLowerBlock.exists_mul_sqrt_le (Cδ * (Cf * S * (1 + ε))) hε0
  refine ⟨e₁, min (1 / 2) (min γ₁ (min γ₂ (min γ₃ (g₄ ^ (8 / 7 : ℝ))))), he₁,
    lt_min (by norm_num) (lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ (by positivity)))), ?_⟩
  intro M γ hM hγ h hh Tm hTm n l hn hl rs hrs p hp ω ω' hω hω' hup hlow hzeta herr' hcan hfar hcount y hy
    e ψ ψ' hu hu' hread ξ a ha haξ hex
  obtain ⟨hg0, hγ⟩ := le_min_iff.1 hγ
  obtain ⟨hg1, hγ⟩ := le_min_iff.1 hγ
  obtain ⟨hg2, hγ⟩ := le_min_iff.1 hγ
  obtain ⟨hg3, hg4⟩ := le_min_iff.1 hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hξ : 0 < vecNorm ξ := ha.trans_le haξ
  set c := (vecNorm ξ)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hξ
  -- the errors of the copy
  have hzω (k : ℤ) (h1 : l < k) (h2 : k ≤ 0) : countShellSup M.gamma k (cube 0 (l + jd + 4)) (ω k) ≤
      ENNReal.ofReal (qibZetaBound T (l + jd + 4) k) := hup k h1 ▸ hzeta k h2
  obtain ⟨hE1, hE2⟩ := herr M γ hM hg1 l hl rs hrs ω hzω hcan hfar
  have hE3 := h3 γ hg3
  rw [hM.1] at herr'
  -- the comparison on the cubes `□_j`, `j ≤ l + 1`
  have hosc (j : ℤ) (h1 : l ≤ j) (h2 : j ≤ l + jd) :
      cubeOscillation (cube 0 j) j (fun x ↦ (c • affineSolution e ψ).toFun x - vecDot (c • ξ) x) ≤ ε := by
    refine (hslope M l jd hl ω ω' hω hω' hup hlow y hy _ _ hu hu' (exists_affineSolution_sub e ψ ψ')
      δ₀ δ₁ (min_le_left _ _) (min_le_left _ _) (hE2.trans (min_le_right _ _)) (herr'.trans hE3) hξ hex
      j h2).trans ?_
    have h3 : Cs * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (((l + jd : ℤ) : ℝ) - j)) ≤ D := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by linarith only [hCs])
      have : ((l : ℝ)) ≤ j := by exact_mod_cast h1
      push_cast
      linarith only [this]
    have h4 : δ₀ + δ₁ ≤ ε / D := by
      have h5 : ε / (2 * D) + ε / (2 * D) = ε / D := by field_simp; ring
      linarith only [h5, min_le_right (1 / 4) (ε / (2 * D)), min_le_right δs (ε / (2 * D))]
    have h0 : 0 ≤ δ₀ + δ₁ := add_nonneg (le_min (by norm_num) (by positivity)) hδ₁0.le
    calc _ ≤ D * (ε / D) := mul_le_mul h3 h4 h0 hD0.le
      _ = ε := by field_simp
  -- the forcing
  have hsub1 : cube (0 : Vec d) (l + 1) ⊆ cube y 0 := (compare_cube_mono _ (by lia)).trans hy
  have hζ : vecNorm (c • ξ) = 1 := by
    change ‖WithLp.toLp 2 (c • ξ)‖ = 1
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc0.le]
    exact inv_mul_cancel₀ hξ.ne'
  have hdom := (compare_cube_domain (0 : Vec d) (l + 1)).1
  have hbig : cubeOscillation (cube 0 (l + 1)) (l + 1) (c • affineSolution e ψ).toFun ≤ 1 + ε := by
    have hL : MemLp (fun x ↦ (c • affineSolution e ψ).toFun x - vecDot (c • ξ) x) 2
        (volume.restrict (cube 0 (l + 1))) := by
      refine ((c • affineSolution e ψ).memL2.mono_measure (Measure.restrict_mono hsub1 le_rfl)).sub ?_
      refine (memLp_affine 0 (l + 1) 0 (c • ξ)).ae_eq (.of_forall fun x ↦ ?_)
      exact zero_add _
    have h1 := two_window_oscillation_add_datum (isBox_cube 0 (l + 1)) hL (c • ξ) hζ
    simp only [sub_add_cancel] at h1
    exact h1.trans (add_le_add le_rfl (hosc (l + 1) (by lia) (by lia)))
  have hshell : windowShellSum γ 0 (baseWindow d l) ω ≤ S := by
    have hV : (baseWindow d l).nbhd (rhoC d + 3) ⊆ cube 0 (l + jd + 4) := by
      refine (Moments.qiwinB6_window_geometry hjd (baseWindow d l) rfl 0 ?_).2.1.trans
        (compare_cube_mono _ (by change l + jd ≤ _; lia))
      change ‖(0 : Vec d) - 0‖ ≤ _
      rw [sub_zero, norm_zero]
      positivity
    refine windowShellSum_le_of_shellSup hg0 (by positivity) hV fun k h1 h2 ↦ ?_
    rw [← hM.1]
    exact (hzω k h1 h2).trans (ENNReal.ofReal_le_ofReal (qibZetaBound_le T (by push_cast; lia) h1))
  have hfr := hforce M γ hM hg2 h hh Tm hTm l 0 (by lia) ω hshell _ (by positivity) hcount
    ((c • affineSolution e ψ).restrict hdom.isOpen hsub1)
    (isDivFormWeakSolutionOn_restrict hdom.isOpen hsub1 (isDivFormWeakSolutionOn_const_smul c hu))
  have hF : ENNReal.ofReal Cδ * sizeDelta (sigmaBar M) l (cube 0 l)
      (fun x ↦ ((c • affineSolution e ψ).toFun x -
        volumeAverage (cube 0 l) (c • affineSolution e ψ).toFun) • bandForcing ω 0 l x) ≤
          ENNReal.ofReal ε := by
    refine (mul_le_mul' le_rfl hfr).trans ?_
    rw [← ENNReal.ofReal_mul hCδ]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : γ ^ (7 / 8 : ℝ) ≤ g₄ := by
      refine (Real.rpow_le_rpow hγ0.le hg4 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hg₄.le]
      norm_num
    refine le_trans ?_ (h4 _ h1)
    rw [← rpow_seven_sixteenth hγ0]
    have h2 : cubeOscillation (cube 0 (l + 1)) (l + 1)
        ((c • affineSolution e ψ).restrict hdom.isOpen hsub1).toFun ≤ 1 + ε := hbig
    calc _ ≤ Cδ * (Cf * Real.sqrt γ * S * γ ^ (-(1 / 16) : ℝ) * (1 + ε)) := by gcongr
      _ = _ := by ring
  -- the cells
  have hmain := hcell M Cδ hCδ n l hn p hp ω (c • ξ) hζ y e ((compare_cube_mono _ (by lia)).trans hy) ψ hu
    hread c hc0.le ε (min_le_left _ _)
    ((homogErrorS_antitone (by norm_num) (by norm_num) _ _ _ _ _).trans (hE1.trans (min_le_left _ _)))
    (hosc l le_rfl (by lia)) hF
  refine hmain.trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' ?_ le_rfl)))
  · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc0.le (inv_anti₀ ha haξ) hp.le)
  · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hεκ hp.le)

end QuenchedIntermittency.OrderLowerFinal
