module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Reinsert.WeakEquations
import SpontaneousStochasticity.Perturb.SkewDivergence
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceExistence
import Algsuperdiff.Section5.Support.SkewTransfer
import Homogenization.Sobolev.NegativeSobolev

/-! # The centered correction loads for the actual finite shell increments -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch03 MeasureTheory Blocks Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Interfaces.Blocksetup
open scoped ENNReal

private theorem reinsertion_load_cutoff_continuous {d : ℕ} {gamma : ℝ} (hg : 0 < gamma)
    (j : OmegaReg d gamma) (ν : ℝ) (m : ℤ) (i l : Fin d) :
    Continuous (fun x => coefficientCutoff ν m (cutoffSampleOfOmegaReg hg j) x i l) := by
  simp only [coefficientCutoff_apply, Matrix.add_apply]
  exact continuous_const.add (continuous_cutoff_entry m (cutoffSampleOfOmegaReg hg j) i l)

private theorem reinsertion_increment_contDiff_one {d : ℕ} (j : ShellSequence d) (m n : ℤ)
    (i l : Fin d) : ContDiff ℝ 1 (fun x => finiteShellIncrement j m n x i l) := by
  simp only [finiteShellIncrement_apply_entry]
  exact ContDiff.sum fun k _ => contDiff_one_shellField_entry (j k) i l

private theorem reinsertion_smooth_entry_memLp_top {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {f : Vec d → ℝ} (hf : Continuous f) :
    MemLpOn U ∞ f := by
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  have hCae : ∀ᵐ x ∂volume.restrict U, ‖f x‖ ≤ C := by
    rw [ae_restrict_iff' hU.isOpen.measurableSet]
    exact Filter.Eventually.of_forall fun x hx => hC x (subset_closure hx)
  exact MemLp.of_bound hf.aestronglyMeasurable C hCae

private theorem reinsertion_classical_centered_equations {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (A B K : CoeffField d)
    (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℝ 1 (fun x => B x i j))
    (hK : ∀ i j, ContDiff ℝ 1 (fun x => K x i j))
    (hBs : ∀ x, (B x).transpose = -B x) (hKs : ∀ x, (K x).transpose = -K x)
    (uPos uNeg u₀ : H1Function U)
    (hp : IsDivFormWeakSolutionOn (fun x => A x + B x + K x) U uPos 0)
    (hn : IsDivFormWeakSolutionOn (fun x => A x + B x - K x) U uNeg 0)
    (h₀ : IsDivFormWeakSolutionOn (fun x => A x + B x) U u₀ 0) :
    let dp := uPos - u₀
    let dn := uNeg - u₀
    let w := (1 / 2 : ℝ) • (dp + dn)
    let v := (1 / 2 : ℝ) • (dp - dn)
    let load (H : CoeffField d) (f : H1Function U) (x : Vec d) :=
      (f x - volumeAverage U f.toFun) • blockColumnDivergence H x
    IsDivFormWeakSolutionOn A U dp (fun x => load K uPos x + load B dp x) ∧
    IsDivFormWeakSolutionOn A U dn (fun x => -load K uNeg x + load B dn x) ∧
    IsDivFormWeakSolutionOn A U w (fun x => load K v x + load B w x) := by
  intro dp dn w v load
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  let D (H : CoeffField d) (hH : ∀ i j, ContDiff ℝ 1 (fun x => H x i j))
      (i j : Fin d) : W1pFunction U ∞ :=
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hU (hH i j)
  have hval (H : CoeffField d) (hH : ∀ i j, ContDiff ℝ 1 (fun x => H x i j)) (x : Vec d) :
      (show Mat d from fun i j => D H hH i j x) = H x := by
    funext i j
    rfl
  have hD (H : CoeffField d) (hH : ∀ i j, ContDiff ℝ 1 (fun x => H x i j)) (x : Vec d) :
      (fun j => ∑ i, (D H hH i j).grad x i) = blockColumnDivergence H x := rfl
  have hmove (H : CoeffField d) (hH : ∀ i j, ContDiff ℝ 1 (fun x => H x i j))
      (hHs : ∀ x, (H x).transpose = -H x) (f : H1Function U) :
      ∀ φ : H10Function U,
      (∫ x in U, vecDot (matVecMul (H x) (f.grad x)) (φ.toH1Function.grad x)) =
        ∫ x in U, vecDot (load H f x) (φ.toH1Function.grad x) := by
    intro φ
    have hs : ∀ᵐ x ∂volume.restrict U,
        matTranspose (fun i j => D H hH i j x) = -(show Mat d from fun i j => D H hH i j x) :=
      Filter.Eventually.of_forall hHs
    simpa only [hval, hD, load, vecDot_smul_left] using
      Perturb.perturb_skew_divergence_integral hU.isOpen hU.isBoundedDomain.isBounded
        (D H hH) hs (volumeAverage U f.toFun) f φ
  have hloadMem (H : CoeffField d) (hH : ∀ i j, ContDiff ℝ 1 (fun x => H x i j))
      (f : H1Function U) : MemVectorL2 U (load H f) := by
    rw [MemVectorL2, memLp_pi_iff]
    intro j
    have hf : MemLpOn U 2 (fun x => f x - volumeAverage U f.toFun) :=
      f.memL2.sub (memLp_const _)
    have hd : MemLpOn U ∞ (fun x => blockColumnDivergence H x j) := by
      simp only [← hD H hH]
      exact memLp_finsetSum (s := Finset.univ) (f := fun i x => (D H hH i j).grad x i)
        (fun i _ => (D H hH i j).gradMemLp i)
    simpa only [load, Pi.smul_apply, smul_eq_mul, mul_comm] using hd.fun_mul (r := 2) hf
  let A₀ : CoeffField d := fun x => A x + B x
  have ha₀ : ∀ i j, MemLpOn U ∞ (fun x => A₀ x i j) :=
    fun i j => (hA i j).add (D B hB i j).memLp
  have hk : ∀ i j, MemLpOn U ∞ (fun x => K x i j) := fun i j => (D K hK i j).memLp
  have hplus := reinsertion_signed_correction_equation A₀ K uPos u₀ ha₀ hk hp h₀
  have hminus := reinsertion_signed_correction_equation A₀ (fun x => -K x) uNeg u₀ ha₀
    (fun i j => (hk i j).neg) (by simpa only [sub_eq_add_neg] using hn) h₀
  have heven := reinsertion_even_correction_equation A₀ K uPos uNeg u₀ ha₀ hk hp hn h₀
  have hadd (f : H1Function U) (F : Vec d → Vec d) (hF : MemVectorL2 U F)
      (hf : IsDivFormWeakSolutionOn A₀ U f F) :
      IsDivFormWeakSolutionOn A U f (fun x => F x + load B f x) := by
    have hs : ∀ᵐ x ∂volume.restrict U,
        matTranspose (fun i j => D B hB i j x) = -(show Mat d from fun i j => D B hB i j x) :=
      Filter.Eventually.of_forall hBs
    have he := Perturb.perturb_skew_divergence hU.isOpen hU.isBoundedDomain.isBounded
      (D B hB) hs (volumeAverage U f.toFun) f A F hA hF
    simp only [hval, hD] at he
    exact he.mp hf
  refine ⟨hadd dp _ (hloadMem K hK uPos) ?_, hadd dn _ (hloadMem K hK uNeg).neg ?_,
    hadd w _ (hloadMem K hK v) ?_⟩
  · intro φ
    rw [← hmove K hK hKs uPos φ]
    exact hplus φ
  · intro φ
    simp only [vecDot_neg_left, integral_neg]
    rw [← hmove K hK hKs uNeg φ]
    simpa only [neg_matVecMul, vecDot_neg_left, integral_neg] using hminus φ
  · intro φ
    rw [← hmove K hK hKs v φ]
    exact heven φ

/-- On each physical cube of the regular shell sample, the two restored
corrections and their even part satisfy the cutoff equations with the centered
loads in sections/05-contraction.tex:303–311. Applying the same statement to
the negated sample gives the adjoint equations. -/
theorem reinsertion_shell_load_equations {d : ℕ} {gamma : ℝ} (hg : 0 < gamma)
    (j : OmegaReg d gamma) (ν : ℝ) (m h h₀ k : ℤ) (z : Vec d) :
    let U := openCube z ((3 : ℝ) ^ k)
    let A : CoeffField d := fun x => coefficientCutoff ν m (cutoffSampleOfOmegaReg hg j) x
    let K : CoeffField d := fun x => finiteShellIncrement j.1 m (m + h₀) x
    let B : CoeffField d := fun x => finiteShellIncrement j.1 (m + h₀) (m + h) x
    ∀ (uPos uNeg u₀ : H1Function U),
      IsDivFormWeakSolutionOn (positiveBlockCoefficient hg ν m h h₀ j) U uPos 0 →
      IsDivFormWeakSolutionOn (negativeBlockCoefficient hg ν m h h₀ j) U uNeg 0 →
      IsDivFormWeakSolutionOn (neutralBlockCoefficient hg ν m h h₀ j) U u₀ 0 →
      let dp := uPos - u₀
      let dn := uNeg - u₀
      let w := (1 / 2 : ℝ) • (dp + dn)
      let v := (1 / 2 : ℝ) • (dp - dn)
      let load (H : CoeffField d) (f : H1Function U) (x : Vec d) :=
        (f x - volumeAverage U f.toFun) • blockColumnDivergence H x
      IsDivFormWeakSolutionOn A U dp (fun x => load K uPos x + load B dp x) ∧
      IsDivFormWeakSolutionOn A U dn (fun x => -load K uNeg x + load B dn x) ∧
      IsDivFormWeakSolutionOn A U w (fun x => load K v x + load B w x) := by
  intro U A K B uPos uNeg u₀ hp hn hNeu
  have hU : IsOpenBoundedConvexDomain U := by
    have he := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.isOpenBoundedConvexDomain_openCubeAtScale z k
    rw [openCubeAtScale_eq_pi_Ioo, show Real.rpow 3 (k : ℝ) = (3 : ℝ) ^ k from
      Real.rpow_intCast 3 k] at he
    exact he
  have hA (i l : Fin d) : MemLpOn U ∞ (fun x => A x i l) :=
    reinsertion_smooth_entry_memLp_top hU (reinsertion_load_cutoff_continuous hg j ν m i l)
  have hB (i l : Fin d) : ContDiff ℝ 1 (fun x => B x i l) := by
    dsimp only [B]
    exact reinsertion_increment_contDiff_one j.1 (m + h₀) (m + h) i l
  have hK (i l : Fin d) : ContDiff ℝ 1 (fun x => K x i l) := by
    dsimp only [K]
    exact reinsertion_increment_contDiff_one j.1 m (m + h₀) i l
  have hBs (x : Vec d) : (B x).transpose = -B x :=
    finiteShellIncrement_skew j.1 (m + h₀) (m + h) x
  have hKs (x : Vec d) : (K x).transpose = -K x :=
    finiteShellIncrement_skew j.1 m (m + h₀) x
  have ep : positiveBlockCoefficient hg ν m h h₀ j = fun x => A x + B x + K x := rfl
  have en : negativeBlockCoefficient hg ν m h h₀ j = fun x => A x + B x - K x := rfl
  have e₀ : neutralBlockCoefficient hg ν m h h₀ j = fun x => A x + B x := rfl
  rw [ep] at hp
  rw [en] at hn
  rw [e₀] at hNeu
  exact reinsertion_classical_centered_equations hU A B K hA hB hK hBs hKs uPos uNeg u₀ hp hn hNeu

end SpontaneousStochasticity.Reinsert
