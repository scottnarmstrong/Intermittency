module

public import SpontaneousStochasticity.Reinsert.Close.EvenLoadSlack
import SpontaneousStochasticity.Reinsert.BlockLoadEquations
import SpontaneousStochasticity.Reinsert.Close.Centering
import SpontaneousStochasticity.Reinsert.Close.FirstFluxIdentity
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The weak equation for the chosen even load representatives -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem reinsertion_even_weak_of_gradient_eq {d : ℕ} {U : Set (Vec d)}
    (A : CoeffField d) (u v : H1Function U) (F G : Vec d → Vec d)
    (huv : u.grad =ᵐ[volumeMeasureOn U] v.grad) (hFG : F =ᵐ[volumeMeasureOn U] G)
    (hu : IsDivFormWeakSolutionOn A U u F) : IsDivFormWeakSolutionOn A U v G := by
  intro φ
  rw [← integral_congr_ae (huv.mono fun x hx =>
    congrArg (fun y => vecDot (matVecMul (A x) y) (φ.toH1Function.grad x)) hx),
    hu φ, integral_congr_ae (hFG.mono fun x hx =>
      congrArg (fun y => vecDot y (φ.toH1Function.grad x)) hx)]

/-- The centered even load built from any local signed correction
representatives satisfies the cutoff equation on their observation cube.
The choice of local potential cannot affect the centered load or the weak
equation. -/
theorem reinsertion_even_cutoff_equation_of_corrections {d : ℕ} {γ cstar : ℝ} (hg : 0 < γ)
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ j : ℤ) (hh₀ : 0 ≤ h₀) (h₀h : h₀ ≤ h) (e z : Vec d)
    (F : Option Bool → ShellGradientL2 P)
    (hF : ∀ s, IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s))
    (adjoint : Bool) :
    let U := openCube z ((3 : ℝ) ^ j)
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let a : OmegaReg d γ → CoeffField d :=
      fun ω => coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    let k : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 m (m + h₀)
    let b : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    ∀ δ : Bool → OmegaReg d γ → H1Function U,
    (∀ᵐ ω ∂μ, ∀ s : Bool, (δ s ω).grad =ᵐ[volumeMeasureOn U] fun x =>
      (shellRealization (F (some s)) (T ω).1 x).toVec -
      (shellRealization (F none) (T ω).1 x).toVec) →
    let w (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + δ true ω)
    let v (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)
    let G (ω : OmegaReg d γ) := reinsertionCenteredLoad U (k ω) (v ω).toFun +
      reinsertionCenteredLoad U (b ω) (w ω).toFun
    ∀ᵐ ω ∂μ, IsDivFormWeakSolutionOn (a ω) U (w ω) (G ω) := by
  intro U μ T a k b δ hδ w v G
  have H (s : Option Bool) := SpontaneousStochasticity.Blocksetup.blocksetup_ae_harmonic_potential
    hP (reinsertion_block_skew_class hP m h h₀ hh₀ h₀h s) ν e (F s) (hF s)
  have hpres := reinsertion_regular_orientation_preserving P hP adjoint
  filter_upwards [hδ, hpres.quasiMeasurePreserving.ae (H (some false)),
    hpres.quasiMeasurePreserving.ae (H (some true)), hpres.quasiMeasurePreserving.ae (H none)]
      with ω hδω hp hn hneutral
  obtain ⟨⟨up, hup⟩, hp'⟩ := hp z j
  obtain ⟨⟨un, hun⟩, hn'⟩ := hn z j
  obtain ⟨⟨u₀, hu₀⟩, h₀'⟩ := hneutral z j
  have hP' := hp' up hup
  have hN' := hn' un hun
  have h₀'' := h₀' u₀ hu₀
  change IsDivFormWeakSolutionOn
    (fun x => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ (some false) (T ω).1 x) U up 0 at hP'
  change IsDivFormWeakSolutionOn
    (fun x => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ (some true) (T ω).1 x) U un 0 at hN'
  change IsDivFormWeakSolutionOn
    (fun x => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ none (T ω).1 x) U u₀ 0 at h₀''
  rw [← reinsertion_physical_block_coefficients hg ν.1 m h h₀ hh₀ h₀h (T ω) (some false)] at hP'
  rw [← reinsertion_physical_block_coefficients hg ν.1 m h h₀ hh₀ h₀h (T ω) (some true)] at hN'
  rw [← reinsertion_physical_block_coefficients hg ν.1 m h h₀ hh₀ h₀h (T ω) none] at h₀''
  have hW := (reinsertion_shell_load_equations hg (T ω) ν.1 m h h₀ j z up un u₀ hP' hN' h₀'').2.2
  let dp := up - u₀
  let dn := un - u₀
  let w' := (1 / 2 : ℝ) • (dp + dn)
  let v' := (1 / 2 : ℝ) • (dp - dn)
  have hdp : dp.grad =ᵐ[volumeMeasureOn U] (δ false ω).grad :=
    (reinsertion_local_correction_gradient e (F (some false)) (F none) (T ω).1 up u₀ hup hu₀).trans (hδω false).symm
  have hdn : dn.grad =ᵐ[volumeMeasureOn U] (δ true ω).grad :=
    (reinsertion_local_correction_gradient e (F (some true)) (F none) (T ω).1 un u₀ hun hu₀).trans (hδω true).symm
  have hwg : w'.grad =ᵐ[volumeMeasureOn U] (w ω).grad := by
    change ((1 / 2 : ℝ) • (dp + dn)).grad =ᵐ[volumeMeasureOn U]
      ((1 / 2 : ℝ) • (δ false ω + δ true ω)).grad
    rw [H1Function.smul_grad, H1Function.smul_grad, H1Function.add_grad, H1Function.add_grad]
    exact (hdp.add hdn).fun_comp ((1 / 2 : ℝ) • ·)
  have hvg : v'.grad =ᵐ[volumeMeasureOn U] (v ω).grad := by
    change ((1 / 2 : ℝ) • (dp - dn)).grad =ᵐ[volumeMeasureOn U]
      ((1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)).grad
    rw [neg_one_smul, ← sub_eq_add_neg]
    simp only [H1Function.smul_grad, H1Function.sub_grad]
    exact (hdp.sub hdn).fun_comp ((1 / 2 : ℝ) • ·)
  have hvol : (volume U).toReal ≠ 0 := by
    change (volume (openCube z ((3 : ℝ) ^ j))).toReal ≠ 0
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hU := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
  have hwc := reinsertion_centered_values_ae_eq hU w' (w ω) hwg hvol
  have hvc := reinsertion_centered_values_ae_eq hU v' (v ω) hvg hvol
  refine reinsertion_even_weak_of_gradient_eq (a ω) w' (w ω) _ (G ω) hwg ?_ hW
  filter_upwards [hwc, hvc] with x hxw hxv
  change _ = reinsertionCenteredLoad U (k ω) (v ω).toFun x + reinsertionCenteredLoad U (b ω) (w ω).toFun x
  exact congrArg₂ (· + ·) (congrArg (· • blockColumnDivergence (k ω) x) hxv)
    (congrArg (· • blockColumnDivergence (b ω) x) hxw)

end SpontaneousStochasticity.Reinsert
