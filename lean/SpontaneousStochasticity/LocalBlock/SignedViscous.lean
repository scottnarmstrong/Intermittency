module

public import SpontaneousStochasticity.Frozen.Defs.OmegaReg
public import Algsuperdiff.Section3.Cutoff.Limit
public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.Resolvent.Killed.Resolvent

/-! # Ellipticity of either sign of the physical lower cutoff -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization
open Algsuperdiff.Section3.Cutoff
open scoped Matrix.Norms.Elementwise

/-- On each bounded cube the signed cutoff is elliptic with molecular
lower bound and with a finite upper bound on the same regular sample. -/
theorem localBlock_signedCutoff_elliptic {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
    (m j : ℤ) (z : Vec d) (b : Bool) :
    let U := openCube z ((3 : ℝ) ^ j)
    let A : CoeffField d := fun x => ν.1 • (1 : Mat d) +
      (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x
    (∀ x, symmPart (A x) = ν.1 • (1 : Mat d)) ∧ ∃ L, IsEllipticFieldOn ν.1 L U A := by
  intro U A
  let s : ℝ := if b then -1 else 1
  let κ : CoeffField d := fun x => s • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x
  have hκ (x : Vec d) : (κ x).transpose = -κ x := by
    change (s • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x).transpose = _
    rw [Matrix.transpose_smul, cutoff_skew, smul_neg]
  have hc : Continuous κ := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_cutoff_entry m (Gauge.cutoffSampleOfOmegaReg hγ ω) i j).const_mul s
  exact ⟨fun x => Resolvent.killed_viscous_symmPart (hκ x) ν,
    Resolvent.killed_exists_viscous_ellipticity (Resolvent.killed_openCube_domain z _) ν.2 hκ hc.continuousOn⟩

end SpontaneousStochasticity.LocalBlock
