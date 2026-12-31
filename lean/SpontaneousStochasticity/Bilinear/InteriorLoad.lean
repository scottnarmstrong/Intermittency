module

public import SpontaneousStochasticity.ABKHomogenization.UpperShells
public import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
public import Algsuperdiff.Section5.Support.SkewTransfer
public import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift

/-! # The centered upper-shell load on an interior cell -/

public section

namespace SpontaneousStochasticity.Bilinear

open ABKHomogenization Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open Homogenization MeasureTheory Resolvent Set
open scoped ENNReal Matrix.Norms.Elementwise

private theorem upper_shell_skew {d : ℕ} {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (n : ℤ) (z x : Vec d) :
    matTranspose (upperShellField j n z x) = -upperShellField j n z x := by
  let k := Cutoff.cutoff n (Gauge.cutoffSampleOfOmegaReg hγ.1 j)
  let c := anchoredStream hγ j z - k z
  obtain ⟨hc, h⟩ := anchoredStream_sub_cutoff_sub_upperShellField hγ j n z
  have hx : upperShellField j n z x = anchoredStream hγ j x - k x - c := by
    change ∀ x, anchoredStream hγ j x = k x + upperShellField j n z x + c at h
    rw [h x]
    abel
  have h₁ := killed_anchoredStream_skew hγ j x
  have h₂ : matTranspose (k x) = -k x :=
    Cutoff.cutoff_skew n (Gauge.cutoffSampleOfOmegaReg hγ.1 j) x
  change matTranspose c = -c at hc
  rw [hx, matTranspose, Matrix.transpose_sub, Matrix.transpose_sub, ← matTranspose,
    ← matTranspose, ← matTranspose, h₁, h₂, hc]
  abel

/-- Restriction, removal of the constant gauge, and column divergence give
the signed local equation of sections/06-rate.tex:374–378. The load uses
the chosen representative of the solution on the interior cube. -/
theorem bilinear_interior_load {d : ℕ} {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (n : ℤ) (z : Vec d) (ν : ℝ) (adjoint : Bool)
    {W : Set (Vec d)} (u : H1Function W) (g : Vec d → Vec d) :
    let U := openCube z ((3 : ℝ) ^ (n + 1))
    let s : ℝ := if adjoint then -1 else 1
    let κ := Cutoff.cutoff n (Gauge.cutoffSampleOfOmegaReg hγ.1 j)
    let h : CoeffField d := fun x => s • upperShellField j n z x
    ∀ hsub : U ⊆ W,
      let uU := u.restrict (killed_openCube_domain z ((3 : ℝ) ^ (n + 1))).isOpen hsub
      ∀ v : Vec d → ℝ, v =ᵐ[volume.restrict U] uU.toFun → MemVectorL2 U g →
        IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + s • anchoredStream hγ j x) W u g →
        IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + s • κ x) U uU
          (fun x => g x + (v x - volumeAverage U v) • matFieldDiv h x) := by
  intro U s κ h hsub uU v hv hg hu
  have hU := killed_openCube_domain z ((3 : ℝ) ^ (n + 1))
  have hUc := hU.isBoundedDomain.isBounded.isCompact_closure
  let A : CoeffField d := fun x => ν • (1 : Mat d) + s • κ x
  let c := anchoredStream hγ j z - κ z
  obtain ⟨hc, he⟩ := anchoredStream_sub_cutoff_sub_upperShellField hγ j n z
  have hsc : matTranspose (s • c) = -(s • c) := by
    change matTranspose c = -c at hc
    change (s • c).transpose = _
    rw [Matrix.transpose_smul, ← matTranspose, hc, smul_neg]
  have hlocal := isDivFormWeakSolutionOn_sub_const_of_skew hsc
    (isDivFormWeakSolutionOn_restrict hU.isOpen hsub hu)
  have hadd (x : Vec d) : ν • (1 : Mat d) + s • anchoredStream hγ j x - s • c =
      A x + h x := by
    rw [he x]
    change ν • (1 : Mat d) + s • (κ x + upperShellField j n z x + c) - s • c =
      (ν • (1 : Mat d) + s • κ x) + s • upperShellField j n z x
    rw [smul_add, smul_add]
    abel
  have hfull : IsDivFormWeakSolutionOn (fun x => A x + h x) U uU g :=
    (funext hadd) ▸ hlocal
  have hγ' : γ < 1 := hγ.2.trans_lt (by norm_num)
  have hh : ContDiff ℝ 1 h :=
    ((upperShellField_contDiff hγ' j n z).of_le (by norm_num)).const_smul s
  have hskew (x : Vec d) (_ : x ∈ univ) : matTranspose (h x) = -h x := by
    change (s • upperShellField j n z x).transpose = _
    rw [Matrix.transpose_smul, ← matTranspose, upper_shell_skew hγ, smul_neg]
  refine Perturb.perturb_recenter_smooth_load isOpen_univ hU.isOpen hUc (subset_univ _)
    hh.contDiffOn hskew (fun i l => ?_) hg hfull hv _
  apply Perturb.perturb_memLp_top_of_continuousOn_closure hU.isOpen.measurableSet hUc
  change ContinuousOn (fun x => (ν • (1 : Mat d)) i l + s * κ x i l) (closure U)
  exact (continuous_const.add
    ((Cutoff.continuous_cutoff_entry n (Gauge.cutoffSampleOfOmegaReg hγ.1 j) i l).const_mul s)).continuousOn

end SpontaneousStochasticity.Bilinear
