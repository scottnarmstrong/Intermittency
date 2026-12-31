module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import QuenchedIntermittency.Window.Descent.Far.Main

/-! # Oscillation of the window comparison in Proposition 6.3

The descent and the comparison on the local window both use the same imposed unit affine datum
(`04-window.tex:79`). Their difference is controlled directly by the two oscillation bounds. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Window

/-- The solution of a cube with unit affine data is close to its datum in oscillation, by the homogenization
error of the cube. -/
theorem qiwinlowB_affine_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (k : ℤ) {ε : ℝ}, ε ≤ 1 / 4 →
      homogErrorS (1 / 16) 1 x k (coeffField M.nu k ω) (sigmaBar M k) ≤ ε →
    ∀ e : Vec d, vecNorm e = 1 → ∀ v : H1Function (cube x k),
      IsDivFormWeakSolutionOn (coeffField M.nu k ω) (cube x k) v 0 →
      (∃ w : H10Function (cube x k), w.toH1Function.toFun =ᵐ[volume.restrict (cube x k)]
        fun y ↦ v.toFun y - vecDot e y) →
      MemLp (fun y ↦ v.toFun y - vecDot e y) 2 (volume.restrict (cube x k)) ∧
      cubeOscillation (cube x k) k (fun y ↦ v.toFun y - vecDot e y) ≤ 2 * A * ε := by
  obtain ⟨A, hA, haff⟩ := osa_oscillation_affine d hd
  refine ⟨A, hA, fun M ω x k ε hε₄ hbottom e he v hv hbv ↦ ?_⟩
  let a := coeffField M.nu k ω
  let σ := sigmaBar M k
  have hσ : 0 < σ := (Annealed.sigmaBar M k).2
  have hell : IsUniformlyElliptic (cube x k) a :=
    coeffField_isUniformlyElliptic M.nu_pos k ω (isBox_cube x k).isBounded
  have hsym : ∀ᵐ y ∂volume.restrict (cube x k), symmPart (a y) = M.nu • (1 : Mat d) :=
    .of_forall fun y ↦ osa_symmPart_coeffField M.nu k ω y
  have ⟨hvL, hvosc⟩ := haff x k a hell M.nu M.nu_pos hsym σ hσ e v hv hbv
  have hE : foError (1 / 16) σ x k a ≤ ε := by
    have H := foError_le (show (0 : ℝ) < 1 / 16 by norm_num) σ x k a
      (H := 0) (by simp [matTranspose])
    rw [show (fun y ↦ a y - (0 : Mat d)) = a.toFun from funext fun y ↦ sub_zero _] at H
    exact H.trans hbottom
  have hε : 0 ≤ ε := (homogErrorS_nonneg (by norm_num) ..).trans hbottom
  have henergy := fo_affine hell M.nu_pos.le hsym hσ (s := 1 / 2) (by norm_num) e v hv hbv
  rw [he, mul_one, show (1 / 2 : ℝ) / 8 = 1 / 16 by norm_num] at henergy
  refine ⟨hvL, hvosc.trans ?_⟩
  have henergy' : foEnergy σ M.nu (cube x k) v.grad ≤ 2 := by linarith only [henergy, hE, hε₄]
  have hprod := mul_le_mul hE henergy' (foEnergy_nonneg ..) hε
  linarith only [mul_le_mul_of_nonneg_left hprod hA.le]

/-- At a localization point, the two homogeneous affine-data solutions differ in oscillation
by at most `Cr * ε` if the descent sum and both homogenization errors are at most `ε`.
The original solution also has oscillation at most one on the cube two scales larger. -/
theorem qiwinlowB_comparison_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ t C Cr : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧ 0 < C ∧ 0 < Cr ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ t → C * ε ≤ 1 / 2 →
    ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (z x : Vec d) (l k : ℤ),
      x ∈ cube z (l - 2) → k + 3 ≤ l → cube x k ⊆ cube z l →
      homogErrorS (1 / 16) 1 z l (coeffField M.nu l ω) (sigmaBar M l) ≤ ε →
      (∑ r ∈ Finset.Icc k (l - 1), pathError M.nu (sigmaBar M) ∅ 1 ω x r l) ≤ ε →
      homogErrorS (1 / 16) 1 x k (coeffField M.nu k ω) (sigmaBar M k) ≤ ε →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (u : H1Function (cube z l)) (v : H1Function (cube x k)),
      IsDivFormWeakSolutionOn (coeffField M.nu l ω) (cube z l) u 0 →
      IsDivFormWeakSolutionOn (coeffField M.nu k ω) (cube x k) v 0 →
      (∃ w : H10Function (cube z l), w.toH1Function.toFun =ᵐ[volume.restrict (cube z l)]
        fun y ↦ u.toFun y - vecDot e y) →
      (∃ w : H10Function (cube x k), w.toH1Function.toFun =ᵐ[volume.restrict (cube x k)]
        fun y ↦ v.toFun y - vecDot e y) →
      cubeOscillation (cube x k) k (fun y ↦ u.toFun y - v.toFun y) ≤ Cr * ε ∧
      cubeOscillation (cube x (k + 2)) (k + 2) u.toFun ≤ 1 := by
  obtain ⟨t, C, ht, ht₄, hC, hdesc⟩ := qidesB_far d hd
  obtain ⟨A, hA, haff⟩ := qiwinlowB_affine_oscillation d hd
  refine ⟨t, C, C + 2 * A, ht, ht₄, hC, by positivity, ?_⟩
  intro ε hε hεt hCε M ω z x l k hx hk hsub htop hpath hbottom e he u v hu hv hbu hbv
  have ⟨hvL, hvsmall⟩ := haff M ω x k (hεt.trans ht₄) hbottom e he v hv hbv
  have huL : MemLp (fun y ↦ u.toFun y - vecDot e y) 2 (volume.restrict (cube x k)) := by
    let B := isBox_cube x k
    let : IsFiniteMeasure (volumeMeasureOn (cube x k)) :=
      B.isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
    exact (u.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
      ((H1Function.affineOnIsSobolevRegularDomain B.isDomain.isSobolevRegularDomain e).memL2.ae_eq
        (.of_forall fun y ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ y))
  obtain ⟨hosc, _, hlarge⟩ := hdesc ε hεt M ω z x l k hx hk htop hpath e he u hu hbu
  have hs := hosc k (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) huL
  have husmall := le_of_add_le_of_nonneg_left hs (vecNorm_nonneg _)
  have heq : (fun y ↦ (u.toFun y - vecDot e y) - (v.toFun y - vecDot e y)) =
      (fun y ↦ u.toFun y - v.toFun y) := funext fun _ ↦ by ring
  have hdiff := osa_cubeOscillation_sub_le x k huL hvL
  rw [heq] at hdiff
  exact ⟨by linarith only [hdiff, husmall, hvsmall], hlarge hCε⟩

end QuenchedIntermittency.Window
