module

public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
import Mathlib.Analysis.MeanInequalitiesPow
public import AnomalousScaling.Frozen.Defs.IsShellModel
import LagrangianIntermittency.Laws.Joint.Law
import LagrangianIntermittency.Paths.Measurable.Grad
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Indep
import LagrangianIntermittency.Peclet.Faces.Linear
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainB.Gagliardo

/-! # Midpoint estimates for the Lagrangian moments

Apply the two-point power mean inequality to the squared increment and the path energy,
using the slope-linear representatives of the potential and its gradient.
-/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open MarkovProcess SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem axis_lagExpect_midpoint (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar) (hcstar : 0 < cstar) (m : ℤ)
    {F G H : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hH : Measurable (Function.uncurry H)) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ω w, c * H ω w ≤ (1 / 2) * (F ω w + G ω w)) :
    c * lagExpect M hd hγ m H ≤ (1 / 2) * (lagExpect M hd hγ m F + lagExpect M hd hγ m G) := by
  rw [Laws.lljoint_lagExpect_eq M hM hcstar hd hγ m hF,
    Laws.lljoint_lagExpect_eq M hM hcstar hd hγ m hG,
    Laws.lljoint_lagExpect_eq M hM hcstar hd hγ m hH]
  let μ := Laws.lljoint_law M hd hγ m
  change c * (∫⁻ z, Function.uncurry H z ∂μ) ≤
    (1 / 2) * ((∫⁻ z, Function.uncurry F z ∂μ) + (∫⁻ z, Function.uncurry G z ∂μ))
  rw [← lintegral_add_left hF (Function.uncurry G), ← lintegral_const_mul' _ _ hc,
    ← lintegral_const_mul' _ _ (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤)]
  exact lintegral_mono fun z ↦ h z.1 z.2

private theorem axis_sq_rpow (p x : ℝ) (hp : 0 ≤ p) :
    ENNReal.ofReal (x ^ 2) ^ (p / 2) = ENNReal.ofReal (|x| ^ p) := by
  rw [show x ^ 2 = |x| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs],
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]

private theorem axis_rpow_midpoint {p a : ℝ} (hp : 2 ≤ p) {A B C : ℝ≥0∞}
    (h : ENNReal.ofReal (a ^ 2) * A ≤ (1 / 2) * (B + C)) :
    ENNReal.ofReal (|a| ^ p) * A ^ (p / 2) ≤ (1 / 2) * (B ^ (p / 2) + C ^ (p / 2)) := by
  rw [← axis_sq_rpow p a (by linarith), ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans ?_
  simpa only [mul_add] using ENNReal.rpow_arith_mean_le_arith_mean2_rpow (1 / 2) (1 / 2) B C
    (ENNReal.add_halves 1) (show 1 ≤ p / 2 by linarith)

private theorem axis_ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private theorem axis_pathDissipation_midpoint {U : Set (Vec d)} {ν : ℝ} (hν : 0 ≤ ν)
    {g f h : Vec d → Vec d} (hf : Measurable f) {a : ℝ}
    (hg : ∀ x, a • g x = (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • h x)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    ENNReal.ofReal (a ^ 2) * pathDissipation U ν g t w ≤
      (1 / 2) * (pathDissipation U ν f t w + pathDissipation U ν h t w) := by
  unfold pathDissipation
  let E (v : Vec d → Vec d) (s : ℝ) := ENNReal.ofReal (2 * ν * vecNormSq (v (w s.toNNReal)))
  let μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (stoppedTime U t w))
  change ENNReal.ofReal (a ^ 2) * (∫⁻ s, E g s ∂μ) ≤
    (1 / 2) * ((∫⁻ s, E f s ∂μ) + (∫⁻ s, E h s ∂μ))
  have hm : Measurable (E f) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (TwoLevel.chain_continuous_vecNormSq.measurable.comp
        (hf.comp (w.continuous.measurable.comp measurable_real_toNNReal))))
  rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_mono fun s ↦ ?_
  have hne (v : Vec d → Vec d) : 0 ≤ 2 * ν * vecNormSq (v (w s.toNNReal)) :=
    mul_nonneg (by positivity) (vecNormSq_nonneg _)
  simp only [E, ← axis_ofReal_half, ← ENNReal.ofReal_add (hne f) (hne h),
    ← ENNReal.ofReal_mul (show 0 ≤ a ^ 2 by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hle := vecNormSq_add_le ((1 / 2 : ℝ) • f (w s.toNNReal))
    ((1 / 2 : ℝ) • h (w s.toNNReal))
  rw [← hg, vecNormSq_smul, vecNormSq_smul, vecNormSq_smul] at hle
  calc
    _ = (2 * ν) * (a ^ 2 * vecNormSq (g (w s.toNNReal))) := by ring
    _ ≤ (2 * ν) * (2 * ((1 / 2) ^ 2 * vecNormSq (f (w s.toNNReal)) +
        (1 / 2) ^ 2 * vecNormSq (h (w s.toNNReal)))) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

/-- The midpoint estimate for the increment moments. -/
theorem axis_lagStructureFn_midpoint (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar) (hcstar : 0 < cstar)
    {m n : ℤ} {p : ℝ} (hp : 2 ≤ p)
    {e ξ η : Vec d} {a : ℝ} (he : a • e = (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • η) :
    ENNReal.ofReal (|a| ^ p) * lagStructureFn M hd hγ p m n e ≤
      (1 / 2) * (lagStructureFn M hd hγ p m n ξ + lagStructureFn M hd hγ p m n η) := by
  have : NeZero d := ⟨by omega⟩
  let U := cube (0 : Vec d) m
  let t := (diffusiveTime M n).toNNReal
  have hU : IsOpen U := (cube_isDomain (0 : Vec d) m).1
  let I (v : Vec d) (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) :=
    pathIncrement U (continuousSolution M m v ω) t w
  let J (v : Vec d) (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) :=
    ENNReal.ofReal (|I v ω w| ^ p)
  have hJ (v : Vec d) : Measurable (Function.uncurry (J v)) := by
    have hprod : Measurable fun z : (ℤ → ShellField d) × Vec d ↦ (z.1, v, z.2) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have hm : Measurable fun z : (ℤ → ShellField d) × Vec d ↦ continuousSolution M m v z.1 z.2 := by
      have h := (Paths.measurable_continuousSolution M m).comp hprod
      simpa only [Function.comp_def] using h
    have hI : Measurable (Function.uncurry (I v)) :=
      Paths.measurable_pathIncrement hU (u := fun ω ↦ continuousSolution M m v ω) hm t
    exact ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hI).pow_const p)
  change ENNReal.ofReal (|a| ^ p) * lagExpect M hd hγ m (J e) ≤
    (1 / 2) * (lagExpect M hd hγ m (J ξ) + lagExpect M hd hγ m (J η))
  refine axis_lagExpect_midpoint M hd hγ hM hcstar m (hJ ξ) (hJ η) (hJ e) ENNReal.ofReal_ne_top fun ω w ↦ ?_
  have hu0 : continuousSolution M m (0 : Vec d) ω = 0 := by
    simpa only [zero_smul, zero_add] using lifaces_cs_linear M m ω 0 0 e e
  have hmid := lifaces_cs_linear M m ω (1 / 2) (1 / 2) ξ η
  rw [← he] at hmid
  have haxis : continuousSolution M m (a • e) ω = a • continuousSolution M m e ω := by
    simpa only [one_smul, add_zero, hu0] using lifaces_cs_linear M m ω a 1 e (0 : Vec d)
  have hu := haxis.symm.trans hmid
  have hI : a * I e ω w = (I ξ ω w + I η ω w) / 2 := by
    unfold I pathIncrement
    have h := congrFun hu (w (stoppedTime U t w))
    have h' := congrFun hu (w 0)
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h h'
    linarith only [h, h']
  have hle : ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (I e ω w ^ 2) ≤
      (1 / 2) * (ENNReal.ofReal (I ξ ω w ^ 2) + ENNReal.ofReal (I η ω w ^ 2)) := by
    rw [← axis_ofReal_half, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ← mul_pow, hI]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (I ξ ω w - I η ω w)])
  simpa only [J, axis_sq_rpow p _ (show 0 ≤ p by linarith)] using axis_rpow_midpoint hp hle

/-- The midpoint estimate for the dissipation moments. -/
theorem axis_lagDissipationFn_midpoint (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar) (hcstar : 0 < cstar)
    {m n : ℤ} {p : ℝ} (hp : 2 ≤ p)
    {e ξ η : Vec d} {a : ℝ} (he : a • e = (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • η) :
    ENNReal.ofReal (|a| ^ p) * lagDissipationFn M hd hγ p m n e ≤
      (1 / 2) * (lagDissipationFn M hd hγ p m n ξ + lagDissipationFn M hd hγ p m n η) := by
  have : NeZero d := ⟨by omega⟩
  let U := cube (0 : Vec d) m
  let t := (diffusiveTime M n).toNNReal
  have hU : IsOpen U := (cube_isDomain (0 : Vec d) m).1
  obtain ⟨G, hG, hadd, hsmul, _, hae⟩ := Paths.exists_gradRepresentative M m
  let A (v : Vec d) (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) :=
    pathDissipation U M.nu (G ω v) t w
  let J (v : Vec d) (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) := A v ω w ^ (p / 2)
  have hGv (v : Vec d) : Measurable fun z : (ℤ → ShellField d) × Vec d ↦ G z.1 v z.2 := by
    have hprod : Measurable fun z : (ℤ → ShellField d) × Vec d ↦ (z.1, v, z.2) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    exact hG.comp hprod
  have hJ (v : Vec d) : Measurable (Function.uncurry (J v)) :=
    (Paths.measurable_pathDissipation hU M.nu (g := fun ω ↦ G ω v) (hGv v) t).pow_const _
  have hD (v : Vec d) : lagDissipationFn M hd hγ p m n v = lagExpect M hd hγ m (J v) := by
    unfold lagDissipationFn quenchedLagDissipationFn lagExpect
    exact lintegral_congr fun ω ↦ Paths.startAverage_pathDissipation_congr hd hγ _ m ω hU
      (cube_sub_two_subset 0 m) M.nu (hae ω v).symm t _
  rw [hD e, hD ξ, hD η]
  refine axis_lagExpect_midpoint M hd hγ hM hcstar m (hJ ξ) (hJ η) (hJ e) ENNReal.ofReal_ne_top fun ω w ↦ ?_
  have hξ : Measurable (G ω ξ) := (hGv ξ).comp (measurable_const.prodMk measurable_id)
  exact axis_rpow_midpoint hp
    (axis_pathDissipation_midpoint (g := G ω e) (h := G ω η) M.nu_pos.le hξ
      (fun x ↦ by rw [← hsmul, he, hadd, hsmul, hsmul]) t w)

end LagrangianIntermittency
