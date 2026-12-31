module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Laws.Joint.Law
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import LagrangianIntermittency.Common.Elementary
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.PathLaw.MixtureBind.Window
import LagrangianIntermittency.PathLaw.SimilarityBind.Data
import LagrangianIntermittency.PathLaw.Moments.Rescale
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.Tree.Reduction.Defs
import LagrangianIntermittency.Tree.Reduction.Measurable

/-!
# The rescaled path observables of Corollary 3.19(b) as random variables

`sections/11-law.tex:77–81`. For one shell model, the three variables `3^{−n}𝖬_{τ_n}`,
`3^{−n}𝖬*_{τ_n}`, `3^{−2n}A_{τ_n}` are realized as measurable functions `X, Y, V` on the joint law
of (shells, path), such that
* the values at `s = 1` of the rescaled windows `𝖬̃`, `Ã` of Theorem 3.18 (and the sup norm of
  `𝖬̃`) have the laws of `X`, `V` (and `Y`), in the test-function form;
* `3^{−np} S^L_p`, `3^{−np} S^{L,*}_p`, `3^{−np} D^L_p` are `𝔼|X|^p`, `𝔼|Y|^p`, `𝔼|V|^{p/2}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- Constants come out of `𝔼`, for every functional. -/
private theorem llcmom_const_mul (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (G : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) :
    c * lagExpect M hd hγ m G = lagExpect M hd hγ m (fun ω w ↦ c * G ω w) := by
  unfold lagExpect startAverage
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun ω ↦ ?_
  simp_rw [lintegral_const_mul' c _ hc]
  ring

/-- `𝔼[G]` is the integral of a measurable `Z` against the joint law as soon as `G = Z` quenched
almost surely. -/
private theorem llcmom_lagExpect_eq (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    {G : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞}
    {Z : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0∞} (hZ : Measurable Z)
    (h : llsim_Quenched M hd hγ m fun ω w ↦ G ω w = Z (ω, w)) :
    lagExpect M hd hγ m G = ∫⁻ q, Z q ∂(Laws.lljoint_law M hd hγ m) :=
  (llsim_lagExpect_congr M hd hγ m (H := fun ω w ↦ Z (ω, w)) h).trans
    (Laws.lljoint_lagExpect_eq M hM hc hd hγ m (G := fun ω w ↦ Z (ω, w)) hZ)

/-- `3^{−np} A^{p/2} = (3^{−2n} A)^{p/2}`. -/
private theorem llcmom_three_rpow_two (n : ℤ) (p : ℝ) :
    ((3 : ℝ) ^ (-(2 * n))) ^ (p / 2) = (3 : ℝ) ^ (-(n : ℝ) * p) := by
  rw [Common.three_zpow_neg_rpow]
  congr 1
  push_cast
  ring

section Model

variable [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d)

/-- `X = 3^{−n}𝖬_{τ_n}` on (shells, path). -/
private noncomputable def llcmomX (q : (ℤ → ShellField d) × ContinuousPath (Vec d)) : ℝ :=
  (3 : ℝ) ^ (-n) * pathIncrement (cube 0 m) (continuousSolution M m ξ q.1)
    (diffusiveTime M n).toNNReal q.2

/-- `Y = 3^{−n}𝖬*_{τ_n}` on (shells, path). -/
private noncomputable def llcmomY (q : (ℤ → ShellField d) × ContinuousPath (Vec d)) : ℝ :=
  (ENNReal.ofReal ((3 : ℝ) ^ (-n)) * pathMaxIncrement (cube 0 m) (continuousSolution M m ξ q.1)
    (diffusiveTime M n).toNNReal q.2).toReal

/-- `V = 3^{−2n}A_{τ_n}` on (shells, path), with the gradient field `g'`. -/
private noncomputable def llcmomV (g' : (ℤ → ShellField d) → Vec d → Vec d)
    (q : (ℤ → ShellField d) × ContinuousPath (Vec d)) : ℝ :=
  (3 : ℝ) ^ (-(2 * n)) * (pathDissipation (cube 0 m) M.nu (g' q.1)
    (diffusiveTime M n).toNNReal q.2).toReal

private theorem llcmom_measurable_X : Measurable (llcmomX M m n ξ) :=
  (Paths.measurable_pathIncrement (cube_isDomain (0 : Vec d) m).1
    (Tree.lltree2_measurable_solution M m ξ) _).const_mul _

private theorem llcmom_measurable_Y : Measurable (llcmomY M m n ξ) :=
  ((Paths.measurable_pathMaxIncrement (cube_isDomain (0 : Vec d) m).1
    (Tree.lltree2_measurable_solution M m ξ)
    (fun ω ↦ (Paths.isContinuousRep_continuousSolution M m ξ ω).1) _).const_mul
      _).ennreal_toReal

/-- The window `𝖬̃` is continuous for every path, so it has no junk value. -/
private theorem llcmom_window_increment (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d))
    (s : Icc (0 : ℝ) 1) :
    windowOf 0 1 (diffusiveTime M n) (fun t ↦ (3 : ℝ) ^ (-n) *
        pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w) s =
      (3 : ℝ) ^ (-n) * pathIncrement (cube 0 m) (continuousSolution M m ξ ω)
        ((s : ℝ) * diffusiveTime M n).toNNReal w := by
  have h : Continuous fun s : Icc (0 : ℝ) 1 ↦ (fun t ↦ (3 : ℝ) ^ (-n) *
      pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w)
        ((s : ℝ) * diffusiveTime M n).toNNReal :=
    continuous_const.mul (((Paths.isContinuousRep_continuousSolution M m ξ ω).1.comp
      (w.continuous.comp ((llpath1_continuous_stoppedTime _ w).comp (continuous_real_toNNReal.comp
        (continuous_subtype_val.mul continuous_const))))).sub continuous_const)
  exact windowOf_apply h s

private theorem llcmom_window_increment_one (ω : ℤ → ShellField d)
    (w : ContinuousPath (Vec d)) :
    windowOf 0 1 (diffusiveTime M n) (fun t ↦ (3 : ℝ) ^ (-n) *
        pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w)
        ⟨1, right_mem_Icc.2 zero_le_one⟩ = llcmomX M m n ξ (ω, w) := by
  rw [llcmom_window_increment]
  simp only [one_mul, llcmomX]

/-- `3^{−n}𝖬*_{τ_n}` is finite for every path, the window `𝖬̃` being continuous. -/
private theorem llcmom_max_ne_top (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) :
    ENNReal.ofReal ((3 : ℝ) ^ (-n)) *
      pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω) (diffusiveTime M n).toNNReal w ≠
        ⊤ := by
  have h := lllaw1_mul_pathMaxIncrement_eq (cube 0 m) (continuousSolution M m ξ ω)
    (c := (3 : ℝ) ^ (-n)) (zpow_pos (by norm_num) _).le (Tree.lltree2_diffusiveTime_pos M n)
    zero_le_one w
  rw [one_mul] at h
  rw [h]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖windowOf 0 1 (diffusiveTime M n)
    (fun t ↦ (3 : ℝ) ^ (-n) * pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w)‖))
    (iSup₂_le fun s hs ↦ ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.norm_eq_abs, ← llcmom_window_increment M m n ξ ω w ⟨s, hs⟩]
  exact ContinuousMap.norm_coe_le_norm _ _

private theorem llcmom_norm_window (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) :
    ‖windowOf 0 1 (diffusiveTime M n) (fun t ↦ (3 : ℝ) ^ (-n) *
        pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w)‖ = llcmomY M m n ξ (ω, w) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  rw [llcmix_norm_window (Paths.isContinuousRep_continuousSolution M m ξ ω).1
    (Tree.lltree2_diffusiveTime_pos M n) h3, llcmomY, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h3.le]

omit [NeZero d] in
private theorem llcmom_abs_Y (q : (ℤ → ShellField d) × ContinuousPath (Vec d)) :
    |llcmomY M m n ξ q| = llcmomY M m n ξ q :=
  abs_of_nonneg ENNReal.toReal_nonneg

private theorem llcmom_abs_X_le (q : (ℤ → ShellField d) × ContinuousPath (Vec d)) :
    |llcmomX M m n ξ q| ≤ |llcmomY M m n ξ q| := by
  rw [llcmom_abs_Y, ← llcmom_window_increment_one, ← llcmom_norm_window, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm _ _

private theorem llcmom_moment_increment {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * lagStructureFn M hd hγ p m n ξ =
      ∫⁻ q, ENNReal.ofReal |llcmomX M m n ξ q| ^ p ∂(Laws.lljoint_law M hd hγ m) := by
  change _ * lagExpect M hd hγ m (fun ω w ↦ ENNReal.ofReal
    (|pathIncrement (cube 0 m) (continuousSolution M m ξ ω)
      (diffusiveTime M n).toNNReal w| ^ p)) = _
  rw [llcmom_const_mul M hd hγ m ENNReal.ofReal_ne_top]
  refine llcmom_lagExpect_eq M hM hc hd hγ m
    ((ENNReal.measurable_ofReal.comp (llcmom_measurable_X M m n ξ).norm).pow_const p)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ ?_)
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-n) := (zpow_pos (by norm_num) _).le
  change _ = ENNReal.ofReal |llcmomX M m n ξ (ω, w)| ^ p
  rw [llcmomX, abs_mul, abs_of_nonneg h3, ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg h3 (abs_nonneg _)) hp.le, Real.mul_rpow h3 (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg h3 _), Common.three_zpow_neg_rpow]

private theorem llcmom_moment_max {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * lagMaxStructureFn M hd hγ p m n ξ =
      ∫⁻ q, ENNReal.ofReal |llcmomY M m n ξ q| ^ p ∂(Laws.lljoint_law M hd hγ m) := by
  change _ * lagExpect M hd hγ m (fun ω w ↦ pathMaxIncrement (cube 0 m)
    (continuousSolution M m ξ ω) (diffusiveTime M n).toNNReal w ^ p) = _
  rw [llcmom_const_mul M hd hγ m ENNReal.ofReal_ne_top]
  refine llcmom_lagExpect_eq M hM hc hd hγ m
    ((ENNReal.measurable_ofReal.comp (llcmom_measurable_Y M m n ξ).norm).pow_const p)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ ?_)
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-n) := (zpow_pos (by norm_num) _).le
  change _ = ENNReal.ofReal |llcmomY M m n ξ (ω, w)| ^ p
  rw [llcmom_abs_Y, llcmomY, ENNReal.ofReal_toReal (llcmom_max_ne_top M m n ξ ω w),
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg h3 hp.le,
    Common.three_zpow_neg_rpow]

end Model

/-- The observables of Corollary 3.19 for one model: measurable `X, Y, V` on the joint law with
`X = 3^{−n}𝖬_{τ_n}`, `Y = 3^{−n}𝖬*_{τ_n}`, `V = 3^{−2n}A_{τ_n}` (`11-law.tex:77–81`). -/
theorem llcmom_observables (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m n : ℤ) (ξ : Vec d)
    (hξ : Book.Ch02.vecNorm ξ = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let τ : ℝ := diffusiveTime M n
    let U : Set (Vec d) := cube 0 m
    let u : (ℤ → ShellField d) → Vec d → ℝ := continuousSolution M m ξ
    let g : (ℤ → ShellField d) → Vec d → Vec d := fun ω ↦
      solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    let Mt : (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
      fun ω w ↦ windowOf 0 1 τ fun t ↦ (3 : ℝ) ^ (-n) * pathIncrement U (u ω) t w
    let At : (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
      fun ω w ↦ windowOf 0 1 τ fun t ↦
        (3 : ℝ) ^ (-(2 * n)) * (pathDissipation U M.nu (g ω) t w).toReal
    let s1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
    let μ := Laws.lljoint_law M hd hγ m
    ∃ X Y V : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ,
      Measurable X ∧ Measurable Y ∧ Measurable V ∧ (∀ q, |X q| ≤ |Y q|) ∧
      (∀ h : ℝ →ᵇ ℝ≥0, lagExpect M hd hγ m (fun ω w ↦ h (Mt ω w s1)) = ∫⁻ q, h (X q) ∂μ) ∧
      (∀ h : ℝ →ᵇ ℝ≥0, lagExpect M hd hγ m (fun ω w ↦ h ‖Mt ω w‖) = ∫⁻ q, h (Y q) ∂μ) ∧
      (∀ h : ℝ →ᵇ ℝ≥0, lagExpect M hd hγ m (fun ω w ↦ h (At ω w s1)) = ∫⁻ q, h (V q) ∂μ) ∧
      (∀ p : ℝ, 0 < p → ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) *
        lagStructureFn M hd hγ p m n ξ = ∫⁻ q, ENNReal.ofReal |X q| ^ p ∂μ) ∧
      (∀ p : ℝ, 0 < p → ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) *
        lagMaxStructureFn M hd hγ p m n ξ = ∫⁻ q, ENNReal.ofReal |Y q| ^ p ∂μ) ∧
      (∀ p : ℝ, 0 < p → ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) *
        lagDissipationFn M hd hγ p m n ξ = ∫⁻ q, ENNReal.ofReal |V q| ^ (p / 2) ∂μ) := by
  have : NeZero d := ⟨by omega⟩
  intro τ U u g Mt At s1 μ
  obtain ⟨g', hgm, hA⟩ := llsim_exists_grad M hd hγ m hM hc ξ hξ
  have hVm : Measurable (llcmomV M m n g') :=
    (Paths.measurable_pathDissipation (cube_isDomain (0 : Vec d) m).1 M.nu
      (g := g') hgm _).ennreal_toReal.const_mul _
  have htest : ∀ (h : ℝ →ᵇ ℝ≥0) (Z : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ),
      Measurable Z → Measurable fun q ↦ (h (Z q) : ℝ≥0∞) := fun h Z hZ ↦
    h.continuous.measurable.coe_nnreal_ennreal.comp hZ
  refine ⟨llcmomX M m n ξ, llcmomY M m n ξ, llcmomV M m n g', llcmom_measurable_X M m n ξ,
    llcmom_measurable_Y M m n ξ, hVm, llcmom_abs_X_le M m n ξ, fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ ?_, fun p hp ↦ llcmom_moment_increment M m n ξ hM hc hd hγ hp,
    fun p hp ↦ llcmom_moment_max M m n ξ hM hc hd hγ hp, fun p hp ↦ ?_⟩
  · refine llcmom_lagExpect_eq M hM hc hd hγ m (htest h _ (llcmom_measurable_X M m n ξ))
      (ae_of_all _ fun ω ↦ ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ ?_)
    exact congrArg (fun y ↦ (h y : ℝ≥0∞)) (llcmom_window_increment_one M m n ξ ω w)
  · refine llcmom_lagExpect_eq M hM hc hd hγ m (htest h _ (llcmom_measurable_Y M m n ξ))
      (ae_of_all _ fun ω ↦ ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ ?_)
    exact congrArg (fun y ↦ (h y : ℝ≥0∞)) (llcmom_norm_window M m n ξ ω w)
  · refine llcmom_lagExpect_eq M hM hc hd hγ m (htest h _ hVm) (hA.mono fun ω hω ↦
      hω.mono fun x hx ↦ hx.mono fun w hw ↦ ?_)
    refine congrArg (fun y ↦ (h y : ℝ≥0∞)) ?_
    have e : At ω w = llsim_winA M m n g' 1 ω w := by
      refine congrArg (windowOf 0 1 τ) (funext fun t ↦ ?_)
      exact congrArg (fun a : ℝ≥0∞ ↦ (3 : ℝ) ^ (-(2 * n)) * a.toReal) (hw t).1.symm
    rw [e, llsim_winA_apply M m n hgm fun t ↦ (hw t).2]
    change (3 : ℝ) ^ (-(2 * n)) *
      (pathDissipation U M.nu (g' ω) ((1 : ℝ) * τ).toNNReal w).toReal = _
    rw [one_mul]
    rfl
  · change _ * lagExpect M hd hγ m (fun ω w ↦ pathDissipation U M.nu (g ω) τ.toNNReal w ^
      (p / 2)) = _
    rw [llcmom_const_mul M hd hγ m ENNReal.ofReal_ne_top]
    refine llcmom_lagExpect_eq M hM hc hd hγ m
      ((ENNReal.measurable_ofReal.comp hVm.norm).pow_const (p / 2)) (hA.mono fun ω hω ↦
      hω.mono fun x hx ↦ hx.mono fun w hw ↦ ?_)
    have hp2 : 0 ≤ p / 2 := by positivity
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-(2 * n)) := (zpow_pos (by norm_num) _).le
    change ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) *
        pathDissipation U M.nu (g ω) τ.toNNReal w ^ (p / 2) =
      ENNReal.ofReal |llcmomV M m n g' (ω, w)| ^ (p / 2)
    rw [show pathDissipation U M.nu (g ω) τ.toNNReal w =
        pathDissipation U M.nu (g' ω) τ.toNNReal w from (hw _).1.symm, llcmomV,
      abs_of_nonneg (mul_nonneg h3 ENNReal.toReal_nonneg), ENNReal.ofReal_mul h3,
      ENNReal.ofReal_toReal (hw _).2.ne, ENNReal.mul_rpow_of_nonneg _ _ hp2,
      ENNReal.ofReal_rpow_of_nonneg h3 hp2, llcmom_three_rpow_two]

end LagrangianIntermittency.PathLaw
