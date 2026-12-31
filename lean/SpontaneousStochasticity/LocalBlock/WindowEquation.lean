module

public import SpontaneousStochasticity.LocalBlock.RecenteredLoad
public import SpontaneousStochasticity.Pairing.RandomScore
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import SpontaneousStochasticity.Perturb.SmoothLoad
import Algsuperdiff.Section5.Support.SkewTransfer
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The change of cutoff on a local window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Interfaces.Blocksetup Pairing
open scoped ENNReal Matrix.Norms.Elementwise

/-- On every window contained in the top solution cube, moving the upper
band to the load gives the weak equation at the lower cutoff. The signed
version keeps the same original solution and load for either orientation. -/
theorem localBlock_windowEquation {d : ℕ} {gamma : ℝ} (hg : 0 < gamma)
    (ω : OmegaReg d gamma) (ν : ℝ) (m h : ℤ) (hh : 0 ≤ h)
    (zt z : Vec d) (j : ℤ)
    (b : Bool)
    (u : H1Function (openCube zt ((3 : ℝ) ^ (m + h + 1))))
    (F : Vec d → Vec d)
    (hF : ContinuousOn F (closure (openCube zt ((3 : ℝ) ^ (m + h + 1))))) :
    let V := openCube zt ((3 : ℝ) ^ (m + h + 1))
    let U := openCube z ((3 : ℝ) ^ j)
    let topK := pairingLocalCutoffField (m + h) zt ω.1
    let topK := if b then pairingAdjoint topK else topK
    let s : ℝ := if b then -1 else 1
    let ω₀ := Gauge.cutoffSampleOfOmegaReg hg ω
    let H : CoeffField d := fun x => s • finiteShellIncrement ω.1 m (m + h) x
    ∀ hUV : U ⊆ V,
      let uU := u.restrict (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)).isOpen hUV
      IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + pairingSkewExtension topK x)
        V u F →
      IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + s • cutoff m ω₀ x)
        U uU (fun x => F x + (u.toFun x - volumeAverage U u.toFun) • blockColumnDivergence H x) := by
  intro V U topK signed s ω₀ H hUV uU he
  let domain := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
  let A : CoeffField d := fun x => ν • (1 : Mat d) + s • cutoff m ω₀ x
  have hU : IsOpen U := domain.isOpen
  have hcl : IsCompact (closure U) := domain.isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict U) := domain.isFiniteMeasure_restrict_volume
  have hF₂ : MemVectorL2 U F :=
    (Perturb.perturb_memLp_top_of_continuousOn_closure hU.measurableSet hcl
      (hF.mono (closure_mono hUV))).mono_exponent le_top
  have hA (i l : Fin d) : MemLpOn U ∞ (fun x => A x i l) := by
    refine Perturb.perturb_memLp_top_of_continuousOn_closure hU.measurableSet hcl ?_
    exact (continuous_const.add ((continuous_cutoff_entry m ω₀ i l).const_mul s)).continuousOn
  have hH : ContDiff ℝ 1 H := by
    apply ContDiff.const_smul
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro l
    simp only [finiteShellIncrement_apply_entry]
    exact ContDiff.sum fun k _ => Algsuperdiff.Section5.Support.contDiff_one_shellField_entry (ω.1 k) i l
  have hskew (x : Vec d) : (H x).transpose = -H x := by
    change (s • finiteShellIncrement ω.1 m (m + h) x).transpose = _
    rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]
  have hsum (x : Vec d) : cutoff m ω₀ x + finiteShellIncrement ω.1 m (m + h) x =
      cutoff (m + h) ω₀ x := by
    exact congrArg (fun f : RegCoeffField d => f x)
      (cutoff_add_finiteShellIncrement ω₀ (by omega : m ≤ m + h))
  have hsigned (x : Vec d) (hx : x ∈ U) :
      pairingSkewExtension signed x = s • cutoff (m + h) ω₀ x := by
    rw [pairingSkewExtension, dite_eq_left (subset_closure (hUV hx))]
    have hcut := pairingLocalCutoffField_apply_omegaReg hg (m + h) zt ω
      ⟨x, subset_closure (hUV hx)⟩
    cases b
    · simpa [signed, topK, s] using hcut
    · simpa [signed, topK, s, pairingAdjoint] using congrArg Neg.neg hcut
  have hlocal := isDivFormWeakSolutionOn_restrict hU hUV he
  have hpert : IsDivFormWeakSolutionOn (fun x => A x + H x) U uU F := by
    intro t
    refine (integral_congr_ae ?_).trans (hlocal t)
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    congr 2
    rw [hsigned x hx, ← hsum x, smul_add]
    dsimp [A, H]
    abel
  exact (localBlock_recenteredLoad domain A hA H hH hskew F hF₂ uU).mp hpert

end SpontaneousStochasticity.LocalBlock
