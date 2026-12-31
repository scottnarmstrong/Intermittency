module

public import SpontaneousStochasticity.Energy.KernelSupport
public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Blocks.SignedAgreement
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The untruncated flux residual on the base cube -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Compare ZeroTraceNegativeNorm Radial
open scoped ENNReal Matrix.Norms.Elementwise

/-- The omitted coefficient on regular samples is the base cutoff plus
the upper increment, in either orientation. -/
theorem block_omitted_coeff_split {d : ℕ} {γ cstar : ℝ} (hγ : 0 < γ)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hh0 : 0 ≤ h0) (hh : h0 ≤ h)
    (ω : OmegaReg d γ) (adjoint : Bool) (x : Vec d) :
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let B := Blocks.normalizedUpperBlock P hP ν m h h0 ω.1
    comparisonOrient adjoint (ν.1 • (1 : Mat d) +
        Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω.1 x) =
      comparisonOrient adjoint (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x) +
        σ • comparisonOrient adjoint (B x) := by
  intro σ B
  have he := Blocks.neutralBlockCoefficient_eq_normalized P hP ν hγ m h h0 ω x
  rw [Blocks.neutralBlockCoefficient_eq_retained hγ ν.1 m h h0 hh0 hh ω x, coefficientCutoff_apply,
    ← Blocks.retainedShellSum_eq_abk_cutoff hγ ω] at he
  rw [he]
  cases adjoint
  · rfl
  · change (_ + σ • B x).transpose = _ + σ • (B x).transpose
    rw [Matrix.transpose_add, Matrix.transpose_smul]
    rfl

private theorem energy_integrable_weighted_flux {d : ℕ} {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) {k : Vec d → ℝ}
    (hk : Continuous k) {A : Vec d → Mat d} (hA : Continuous A) {g : Vec d → Vec d}
    (hg : MemVectorL2 Q g) :
    IntegrableOn (fun x => k x • matToHilbertOperator d (A x) (HilbertVec.ofVec (g x))) Q := by
  let μ := volume.restrict Q
  let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  let L := matToHilbertOperator d
  let F := fun x => k x • L (A x)
  have hc : Continuous F := hk.smul (L.continuous.comp hA)
  obtain ⟨C, hC⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  have hF : MemLp F ∞ μ := MemLp.of_bound hc.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hQ.isOpen.measurableSet fun x hx => hC x (subset_closure hx))
  let v : Vec d → HilbertVec d := fun x => HilbertVec.ofVec (g x)
  have hv : MemLp v 2 μ := (HilbertVec.ofVecL d).comp_memLp' hg
  have hh : MemLp (fun x => F x (v x)) 2 μ :=
    hF.of_bilin (fun f a => f a) 1 hv (continuous_fst.clm_apply continuous_snd)
      (ae_of_all _ fun x => by simpa only [one_mul] using (F x).le_opNNNorm (v x))
  exact hh.integrable (by norm_num)

/-- If the skew increment is frozen at the origin, the residual separates
into the base flux defect and the coefficient-variation commutator. -/
theorem block_flux_residual_split {d : ℕ} {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) {k : Vec d → ℝ} (hk : Continuous k)
    (hs : tsupport k ⊆ Q) {A B : Vec d → Mat d} (hA : Continuous A) (hB : Continuous B)
    {g : Vec d → Vec d} (hg : MemVectorL2 Q g) {σ : ℝ} (hσ : 0 < σ) :
    let v := fun x => HilbertVec.ofVec (g x)
    let L := matToHilbertOperator d
    let G := ∫ x, k x • v x
    let J := ∫ x, k x • L (A x + σ • B x) (v x)
    let R₁ := ∫ x in Q, k x • L (A x - scalarMatrix σ) (v x)
    let R₂ := ∫ x in Q, k x • L (B x - B 0) (v x)
    σ⁻¹ • J - (G + L (B 0) G) = σ⁻¹ • R₁ + R₂ := by
  intro v L G J R₁ R₂
  let μ := volume.restrict Q
  have hzero (x : Vec d) (hx : x ∉ Q) : k x = 0 := by
    by_contra hf
    exact hx (hs (subset_tsupport (f := k) hf))
  have hG : G = ∫ x, k x • v x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, zero_smul])).symm
  have hJ : J = ∫ x, k x • L (A x + σ • B x) (v x) ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, zero_smul])).symm
  have hId (x : Vec d) : L (1 : Mat d) (v x) = v x := by
    apply HilbertVec.ext
    intro i
    simp [L, matToHilbertOperator_apply, HilbertVec.applyMat_apply, matVecMul, Matrix.one_apply]
  have hi : Integrable (fun x => k x • v x) μ := by
    have hh : Integrable (fun x => k x • L (1 : Mat d) (v x)) μ :=
      energy_integrable_weighted_flux hQ hk continuous_const hg
    simpa only [hId] using hh
  have hA' : Integrable (fun x => k x • L (A x) (v x)) μ := energy_integrable_weighted_flux hQ hk hA hg
  have hB' : Integrable (fun x => k x • L (B x) (v x)) μ := energy_integrable_weighted_flux hQ hk hB hg
  have hB0 : Integrable (fun x => k x • L (B 0) (v x)) μ :=
    energy_integrable_weighted_flux hQ hk continuous_const hg
  have hBJ : (∫ x, k x • L (B 0) (v x) ∂μ) = L (B 0) G := by
    rw [hG, ← (L (B 0)).integral_comp_comm hi]
    simp only [map_smul]
  have h₁ : R₁ = (∫ x, k x • L (A x) (v x) ∂μ) - σ • G := by
    change (∫ x, k x • L (A x - scalarMatrix σ) (v x) ∂μ) = _
    simp_rw [scalarMatrix, map_sub, map_smul, sub_apply, smul_apply, hId, smul_sub,
      smul_comm (k _) σ]
    have hs' : Integrable (fun x => σ • k x • v x) μ := hi.smul σ
    rw [integral_sub hA' hs', integral_smul, ← hG]
  have h₂ : R₂ = (∫ x, k x • L (B x) (v x) ∂μ) - L (B 0) G := by
    change (∫ x, k x • L (B x - B 0) (v x) ∂μ) = _
    simp_rw [map_sub, sub_apply, smul_sub]
    rw [integral_sub hB' hB0, hBJ]
  have h₃ : J = (∫ x, k x • L (A x) (v x) ∂μ) + σ • (∫ x, k x • L (B x) (v x) ∂μ) := by
    rw [hJ]
    simp_rw [map_add, map_smul, add_apply, smul_apply, smul_add, smul_comm (k _) σ]
    have hs' : Integrable (fun x => σ • k x • L (B x) (v x)) μ := hB'.smul σ
    rw [integral_add hA' hs', integral_smul]
  rw [h₁, h₂, h₃, smul_add, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, one_smul]
  abel

end SpontaneousStochasticity.Energy
