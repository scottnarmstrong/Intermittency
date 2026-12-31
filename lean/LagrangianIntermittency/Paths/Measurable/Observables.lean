module

public import LagrangianIntermittency.Paths.Measurable.Kernel
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import AnomalousScaling.Frozen.Defs.solutionGrad
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Paths.Measurable.Grad
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Indep
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Bridge.Cutoff

/-!
# Measurability of the integrands of (e.path.SL) (*Lagrangian intermittency*, Lemma 7.3, 07:64–82)

For every `p`, the expectations `𝔼^x_ω |𝖬_t|^p`, `𝔼^x_ω (𝖬*_t)^p` and `𝔼^x_ω A_t^{p/2}` are Borel
in `(ω, ξ, x)`; hence the quenched quantities `S^L_p(m,n;ξ,ω)`, `S^{L,*}_p`, `D^L_p` are Borel in
`(ω, ξ)` and the annealed ones are Borel in `ξ`.
-/

public section

open MeasureTheory MarkovProcess SpontaneousStochasticity AnomalousScaling
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Homogenization
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Paths

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The three integrands, for an abstract observable of a parameter `(ω, ξ, x)` and the path. -/
theorem measurable_lintegral_observable (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ)
    {Φ : ((ℤ → ShellField d) × Vec d × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦
      ∫⁻ w, Φ (q, w) ∂(cutoffDiffusion hd hγ ν m q.1 q.2.2).toMeasure :=
  measurable_lintegral_cutoffDiffusion M hM hc hd hγ ν m
    (f := fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ (q.1, q.2.2))
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hΦ

/-- Joint measurability of `((ω, ξ, x), y) ↦ u_m[ξ](ω)(y)`. -/
private theorem measurable_continuousSolution_param (M : ABKModel d) (m : ℤ) :
    Measurable fun z : ((ℤ → ShellField d) × Vec d × Vec d) × Vec d ↦
      continuousSolution M m z.1.2.1 z.1.1 z.2 := by
  have hf : Measurable fun z : ((ℤ → ShellField d) × Vec d × Vec d) × Vec d ↦
      (z.1.1, z.1.2.1, z.2) := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have h := (measurable_continuousSolution M m).comp hf
  simpa only [Function.comp_def] using h

/-- `𝔼^x_ω |𝖬_t|^p` is Borel in `(ω, ξ, x)`. -/
theorem measurable_lintegral_pathIncrement (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (t : ℝ≥0) (p : ℝ) :
    Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦
      ∫⁻ w, ENNReal.ofReal (|pathIncrement (cube 0 m) (continuousSolution M m q.2.1 q.1) t w| ^ p)
        ∂(cutoffDiffusion hd hγ ν m q.1 q.2.2).toMeasure := by
  have hΦ := measurable_pathIncrement (cube_isDomain (0 : Vec d) m).1
    (u := fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ continuousSolution M m q.2.1 q.1)
    (measurable_continuousSolution_param M m) t
  exact measurable_lintegral_observable M hM hc hd hγ ν m
    (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hΦ).pow_const p))

/-- `𝔼^x_ω (𝖬*_t)^p` is Borel in `(ω, ξ, x)`. -/
theorem measurable_lintegral_pathMaxIncrement (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (t : ℝ≥0) (p : ℝ) :
    Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦
      ∫⁻ w, pathMaxIncrement (cube 0 m) (continuousSolution M m q.2.1 q.1) t w ^ p
        ∂(cutoffDiffusion hd hγ ν m q.1 q.2.2).toMeasure := by
  have hΦ := measurable_pathMaxIncrement (cube_isDomain (0 : Vec d) m).1
    (u := fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ continuousSolution M m q.2.1 q.1)
    (measurable_continuousSolution_param M m)
    (fun q ↦ (isContinuousRep_continuousSolution M m q.2.1 q.1).1) t
  exact measurable_lintegral_observable M hM hc hd hγ ν m (hΦ.pow_const p)

omit [NeZero d] in
/-- `𝔼^x_ω A_t^q` is Borel in `(ω, ξ, x)`, for any jointly Borel gradient field `G`
(e.g. `exists_gradRepresentative`). -/
theorem measurable_lintegral_pathDissipation (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (t : ℝ≥0) (νA q' : ℝ)
    {G : (ℤ → ShellField d) → Vec d → Vec d → Vec d}
    (hG : Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ G q.1 q.2.1 q.2.2) :
    Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦
      ∫⁻ w, pathDissipation (cube 0 m) νA (G q.1 q.2.1) t w ^ q'
        ∂(cutoffDiffusion hd hγ ν m q.1 q.2.2).toMeasure := by
  have hg : Measurable fun z : ((ℤ → ShellField d) × Vec d × Vec d) × Vec d ↦ G z.1.1 z.1.2.1 z.2 :=
    hG.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have hΦ := measurable_pathDissipation (cube_isDomain (0 : Vec d) m).1 νA
    (g := fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ G q.1 q.2.1) hg t
  exact measurable_lintegral_observable M hM hc hd hγ ν m (hΦ.pow_const q')

omit [NeZero d] in
/-- `⨍_S 𝔼^x[·] dx` of an integrand Borel in `(ω, ξ, x)` is Borel in `(ω, ξ)`. -/
theorem measurable_startAverage {A : Type*} [MeasurableSpace A] {S : Set (Vec d)}
    {L : A → Vec d → PathLaw d} {G : A → ContinuousPath (Vec d) → ℝ≥0∞}
    (h : Measurable fun q : A × Vec d ↦ ∫⁻ w, G q.1 w ∂(L q.1 q.2).toMeasure) :
    Measurable fun a ↦ startAverage (L a) S (G a) :=
  measurable_const.mul (h.lintegral_prod_right' (ν := volume.restrict S))

omit [NeZero d] in
/-- The re-association `((ω, ξ), x) ↦ (ω, ξ, x)`. -/
theorem measurable_assoc :
    Measurable fun q : ((ℤ → ShellField d) × Vec d) × Vec d ↦ (q.1.1, q.1.2, q.2) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

/-- **Lemma 7.3, the gradient representative as in the paper** (07:66–68): jointly Borel, linear in
`ξ`, zero off `Ω_♮` and off `□_m`, representing `∇u_m[ξ]` on `□_m` for every `ω ∈ Ω_♮`. -/
theorem exists_gradRepresentative_omegaReg (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (m : ℤ) :
    ∃ G : (ℤ → ShellField d) → Vec d → Vec d → Vec d,
      Measurable (fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ G q.1 q.2.1 q.2.2) ∧
      (∀ ω x ξ η, G ω (ξ + η) x = G ω ξ x + G ω η x) ∧
      (∀ ω x (c : ℝ) ξ, G ω (c • ξ) x = c • G ω ξ x) ∧
      (∀ ω, ω ∉ OmegaReg d γ → ∀ ξ x, G ω ξ x = 0) ∧
      (∀ ω ξ, ∀ x ∉ cube (0 : Vec d) m, G ω ξ x = 0) ∧
      ∀ ω ∈ OmegaReg d γ, ∀ ξ, G ω ξ =ᵐ[volume.restrict (cube 0 m)]
        solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 := by
  classical
  obtain ⟨G, hG, hadd, hsmul, hoff, hae⟩ := exists_gradRepresentative M m
  have hreg : MeasurableSet (OmegaReg d γ) := by
    obtain rfl : M.gamma = γ := hM.1
    exact (IntermittentField.ivbridge_regEvent_properties M hM hc).1
  refine ⟨fun ω ξ x ↦ if ω ∈ OmegaReg d γ then G ω ξ x else 0,
    Measurable.ite (measurable_fst hreg) hG measurable_const, fun ω x ξ η ↦ ?_,
    fun ω x c ξ ↦ ?_, fun ω hω ξ x ↦ ite_eq_right_iff.2 fun h ↦ absurd h hω,
    fun ω ξ x hx ↦ by simp [hoff ω ξ x hx], fun ω hω ξ ↦ by simpa [hω] using hae ω ξ⟩
  · by_cases h : ω ∈ OmegaReg d γ <;> simp [h, hadd]
  · by_cases h : ω ∈ OmegaReg d γ <;> simp [h, hsmul]

variable (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
  (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ)
include hM hc

/-- `(ω, ξ) ↦ S^L_p(m,n;ξ,ω)` is Borel. -/
theorem measurable_quenchedLagStructureFn :
    Measurable fun q : (ℤ → ShellField d) × Vec d ↦
      quenchedLagStructureFn M hd hγ p m n q.2 q.1 := by
  have h : Measurable fun q : ((ℤ → ShellField d) × Vec d) × Vec d ↦
      ∫⁻ w, ENNReal.ofReal (|pathIncrement (cube 0 m) (continuousSolution M m q.1.2 q.1.1)
        (diffusiveTime M n).toNNReal w| ^ p)
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1.1 q.2).toMeasure := by
    have hA := (measurable_lintegral_pathIncrement M hM hc hd hγ ⟨M.nu, M.nu_pos⟩ m
      (diffusiveTime M n).toNNReal p).comp measurable_assoc
    simpa only [Function.comp_def] using hA
  unfold quenchedLagStructureFn
  exact measurable_startAverage (S := cube 0 (m - 2))
    (L := fun q : (ℤ → ShellField d) × Vec d ↦ cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1)
    (G := fun q w ↦ ENNReal.ofReal (|pathIncrement (cube 0 m) (continuousSolution M m q.2 q.1)
      (diffusiveTime M n).toNNReal w| ^ p)) h

/-- `(ω, ξ) ↦ S^{L,*}_p(m,n;ξ,ω)` is Borel. -/
theorem measurable_quenchedLagMaxStructureFn :
    Measurable fun q : (ℤ → ShellField d) × Vec d ↦
      quenchedLagMaxStructureFn M hd hγ p m n q.2 q.1 := by
  have h : Measurable fun q : ((ℤ → ShellField d) × Vec d) × Vec d ↦
      ∫⁻ w, pathMaxIncrement (cube 0 m) (continuousSolution M m q.1.2 q.1.1)
        (diffusiveTime M n).toNNReal w ^ p
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1.1 q.2).toMeasure := by
    have hA := (measurable_lintegral_pathMaxIncrement M hM hc hd hγ ⟨M.nu, M.nu_pos⟩ m
      (diffusiveTime M n).toNNReal p).comp measurable_assoc
    simpa only [Function.comp_def] using hA
  unfold quenchedLagMaxStructureFn
  exact measurable_startAverage (S := cube 0 (m - 2))
    (L := fun q : (ℤ → ShellField d) × Vec d ↦ cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1)
    (G := fun q w ↦ pathMaxIncrement (cube 0 m) (continuousSolution M m q.2 q.1)
      (diffusiveTime M n).toNNReal w ^ p) h

/-- `(ω, ξ) ↦ D^L_p(m,n;ξ,ω)` is Borel. -/
theorem measurable_quenchedLagDissipationFn :
    Measurable fun q : (ℤ → ShellField d) × Vec d ↦
      quenchedLagDissipationFn M hd hγ p m n q.2 q.1 := by
  obtain ⟨G, hG, -, -, -, hae⟩ := exists_gradRepresentative M m
  have h : (fun q : (ℤ → ShellField d) × Vec d ↦ quenchedLagDissipationFn M hd hγ p m n q.2 q.1) =
      fun q ↦ startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2))
        fun w ↦ pathDissipation (cube 0 m) M.nu (G q.1 q.2) (diffusiveTime M n).toNNReal w ^
          (p / 2) := by
    funext q
    exact startAverage_pathDissipation_congr hd hγ _ m q.1 (cube_isDomain (0 : Vec d) m).1
      (cube_sub_two_subset 0 m) M.nu (hae q.1 q.2).symm _ _
  have h' : Measurable fun q : ((ℤ → ShellField d) × Vec d) × Vec d ↦
      ∫⁻ w, pathDissipation (cube 0 m) M.nu (G q.1.1 q.1.2) (diffusiveTime M n).toNNReal w ^ (p / 2)
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1.1 q.2).toMeasure := by
    have hA := (measurable_lintegral_pathDissipation M hM hc hd hγ ⟨M.nu, M.nu_pos⟩ m
      (diffusiveTime M n).toNNReal M.nu (p / 2) hG).comp measurable_assoc
    simpa only [Function.comp_def] using hA
  rw [h]
  exact measurable_startAverage (S := cube 0 (m - 2))
    (L := fun q : (ℤ → ShellField d) × Vec d ↦ cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1)
    (G := fun q w ↦ pathDissipation (cube 0 m) M.nu (G q.1 q.2) (diffusiveTime M n).toNNReal w ^
      (p / 2)) h'

/-- `ξ ↦ S^L_p(m,n;ξ)` is Borel. -/
theorem measurable_lagStructureFn : Measurable (lagStructureFn M hd hγ p m n) :=
  (measurable_quenchedLagStructureFn M hM hc hd hγ p m n).lintegral_prod_left'
    (μ := M.P.toMeasure)

/-- `ξ ↦ S^{L,*}_p(m,n;ξ)` is Borel. -/
theorem measurable_lagMaxStructureFn : Measurable (lagMaxStructureFn M hd hγ p m n) :=
  (measurable_quenchedLagMaxStructureFn M hM hc hd hγ p m n).lintegral_prod_left'
    (μ := M.P.toMeasure)

/-- `ξ ↦ D^L_p(m,n;ξ)` is Borel. -/
theorem measurable_lagDissipationFn : Measurable (lagDissipationFn M hd hγ p m n) :=
  (measurable_quenchedLagDissipationFn M hM hc hd hγ p m n).lintegral_prod_left'
    (μ := M.P.toMeasure)

end LagrangianIntermittency.Paths
