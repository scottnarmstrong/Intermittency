module

public import AnomalousScaling.Frozen.Defs.coeffField
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
public import Mathlib.Probability.Martingale.Basic
import LagrangianIntermittency.Paths.Rotation.Law.Law
import LagrangianIntermittency.Paths.Rotation.Reg
import LagrangianIntermittency.Process.Dirichlet.Axis
import LagrangianIntermittency.Process.Negate.Sample
import LagrangianIntermittency.Process.Rotation.Dirichlet

/-! Proof of `LagrangianIntermittency.cutoffDiffusion_dirichlet`.

Proposition 4.4(b) (`01-statements.tex:505`; 07:23–26, 07:32). On `U = R V` with `V` an
axis-parallel cube, the data are moved to `V` and the sample `ω^R`, the axis-parallel case is
applied there, and the conclusions are moved back along the path map `X ↦ Rᵗ X`. The statement for
`−ω` and `a_mᵗ` is the statement at the sample `−ω`, whose coefficient field is `a_mᵗ`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

open LagrangianIntermittency.Paths LagrangianIntermittency.Process

open scoped Classical in
/-- Proposition 4.4(b) on a rotated cube, for any regular sample. -/
private theorem ljdirb_rotCube (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : ↥(matVecMul R '' openCube z r) →ᵇ ℝ) (g : Vec d → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (w : H1Function (matVecMul R '' openCube z r))
    (hw0 : ∃ v : H10Function (matVecMul R '' openCube z r),
      ∀ᵐ x ∂volume.restrict (matVecMul R '' openCube z r),
        w.toFun x = g x + v.toH1Function.toFun x)
    (hw : IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (matVecMul R '' openCube z r)
      (fun x ↦ if hx : x ∈ matVecMul R '' openCube z r then f ⟨x, hx⟩ else 0) w) :
    ∃ W : Vec d → ℝ, ContinuousOn W (closure (matVecMul R '' openCube z r)) ∧
      (∀ x ∈ frontier (matVecMul R '' openCube z r), W x = g x) ∧
      (∀ᵐ x ∂volume.restrict (matVecMul R '' openCube z r), W x = w.toFun x) ∧
      ∀ x ∈ matVecMul R '' openCube z r,
        (∫⁻ p, ContinuousPath.exitTime (matVecMul R '' openCube z r) p
          ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure) < ⊤ ∧
        Martingale (fun (t : ℝ≥0) (p : ContinuousPath (Vec d)) ↦
            W (p (stoppedTime (matVecMul R '' openCube z r) t p)) +
              ∫ s in Set.Ico (0 : ℝ) (stoppedTime (matVecMul R '' openCube z r) t p),
                (if hs : p s.toNNReal ∈ matVecMul R '' openCube z r
                  then f ⟨p s.toNNReal, hs⟩ else 0))
          ContinuousPath.canonicalFiltration
          (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure := by
  have : NeZero d := ⟨by omega⟩
  have hV : IsOpen (openCube z r) := (Viscous.viscousCube_domain z r).isOpen
  obtain ⟨f', w', hf', hg', hww, hv', hw'⟩ :=
    ljrot_dirichlet_data hR (openCube z r) M.nu m ω f g hg w hw0 hw
  obtain ⟨W, hWc, hWg, hWae, hWx⟩ := ljdir_axis hd hγ M m (envPull_zero_mem_omegaReg hω hR) z hr
    f' (fun x ↦ g (matVecMul R x)) hg' w' hv' hw'
  have hRR := matVecMul_transpose_matVecMul hR
  refine ⟨fun y ↦ W (matVecMul (matTranspose R) y),
    (hWc.comp (Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional).continuousOn,
    ?_, ?_, ?_⟩
  · rw [ljrot_frontier_image hR]
    rintro _ ⟨y, hy, rfl⟩
    rw [hV.frontier_eq] at hy
    simp only [hRR]
    exact hWg y hy.2
  · rw [ljrot_ae_image hR]
    filter_upwards [hWae] with y hy
    rw [hRR, hy, hww]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hT, hY⟩ := hWx y hy
    have hlaw : (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω (matVecMul R y)).toMeasure.map
          (rotPath R) =
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (envPull R 0 ω) y).toMeasure := by
      have h := congrArg (fun Q : PathLaw d ↦ Q.toMeasure)
        (cutoffDiffusion_rotation hd hγ ⟨M.nu, M.nu_pos⟩ m hR ω (matVecMul R y))
      rw [hRR] at h
      exact h
    rw [← hlaw] at hT hY
    refine ⟨?_, ?_⟩
    · simp only [ljrot_exitTime hR]
      rwa [ljrot_lintegral_comp_rotPath hR]
    · have hback (x : Vec d) : matVecMul R (matVecMul (matTranspose R) x) = x :=
        matVecMul_matVecMul_transpose hR x
      have hmem (x : Vec d) :
          matVecMul (matTranspose R) x ∈ openCube z r ↔ x ∈ matVecMul R '' openCube z r :=
        ⟨fun h ↦ ⟨_, h, hback x⟩, by
          rintro ⟨u, hu, rfl⟩
          rwa [hRR]⟩
      convert ljrot_martingale hR hY using 1
      funext t p
      have hst : stoppedTime (matVecMul R '' openCube z r) t p =
          stoppedTime (openCube z r) t (rotPath R p) := by
        rw [← lirot_stoppedTime_rotPath hR (openCube z r) t (rotPath R p),
          ljrot_rotPath_transpose_rotPath hR]
      simp only [hst, rotPath_apply]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : p s.toNNReal ∈ matVecMul R '' openCube z r
      · simp only [(hmem _).2 hs, hs, dite_true, hf', hback]
      · dsimp only
        rw [dite_eq_right hs, eq_comm]
        exact dite_eq_right ((hmem _).not.2 hs)

open scoped Classical in
/-- Proposition 4.4(b) (`01-statements.tex:505`). -/
theorem cutoffDiffusion_dirichlet (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    let U : Set (Vec d) := matVecMul R '' openCube z r
    let P : (ℤ → ShellField d) → (Vec d → Mat d) → Prop := fun ω' a ↦
      ∀ (f : U →ᵇ ℝ) (g : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ w : H1Function U,
        (∃ v : H10Function U, ∀ᵐ x ∂volume.restrict U, w.toFun x = g x + v.toH1Function.toFun x) →
        IsScalarForcedWeakSolution a U (fun x ↦ if hx : x ∈ U then f ⟨x, hx⟩ else 0) w →
        ∃ W : Vec d → ℝ, ContinuousOn W (closure U) ∧ (∀ x ∈ frontier U, W x = g x) ∧
          (∀ᵐ x ∂volume.restrict U, W x = w.toFun x) ∧
          ∀ x ∈ U,
            (∫⁻ p, ContinuousPath.exitTime U p
              ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure) < ⊤ ∧
            Martingale (fun (t : ℝ≥0) (p : ContinuousPath (Vec d)) ↦
                W (p (stoppedTime U t p)) +
                  ∫ s in Set.Ico (0 : ℝ) (stoppedTime U t p),
                    (if hs : p s.toNNReal ∈ U then f ⟨p s.toNNReal, hs⟩ else 0))
              ContinuousPath.canonicalFiltration
              (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
    P ω (coeffField M.nu m ω).toFun ∧
      P (ShellField.negateSequence ω) (fun x ↦ ((coeffField M.nu m ω).toFun x).transpose) := by
  intro U P
  have h : ∀ ω' ∈ OmegaReg d γ, P ω' (coeffField M.nu m ω').toFun :=
    fun _ hω' f g hg w hw0 hw ↦ ljdirb_rotCube hd hγ M m hω' hR z hr f g hg w hw0 hw
  have ht : (fun x ↦ ((coeffField M.nu m ω).toFun x).transpose) =
      (coeffField M.nu m (ShellField.negateSequence ω)).toFun :=
    funext fun x ↦ (ljnegs_coeffField M.nu m ω x).symm
  rw [ht]
  exact ⟨h ω hω, h _ (ljnegs_mem_omegaReg hω)⟩

end

end LagrangianIntermittency.Provider
