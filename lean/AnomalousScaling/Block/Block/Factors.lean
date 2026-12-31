module

public import AnomalousScaling.Block.Block.Resample
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Fresh.Fresh.Concentration
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Fresh.Shell.Average
import AnomalousScaling.Prelim.Shared.ShellSigma

/-!
# The factors of the lagged factor

Measurability, independence, centring and sub-Gaussian bounds for the fresh matrices and their
one-shell parts, as used in the proof of AZ Proposition 3.13 (`sections/10-block.tex:19-33`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Block

open AnomalousScaling.Fresh AnomalousScaling.SubGaussian

variable {d : ℕ}

/-- Functions of the shells in `(L', L]` and in `(L, m]` are independent. -/
theorem blk_indepFun {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (M : ABKModel d) {L' L m : ℤ} {f : (ℤ → ShellField d) → E} {g : (ℤ → ShellField d) → F}
    (hf : Measurable[sigmaIoc M L' L] f) (hg : Measurable[sigmaIoc M L m] g) :
    IndepFun f g M.P.toMeasure :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right
    (blk_indep_shellSigma M (Set.Ioc_disjoint_Ioc_of_le (a := L') (d := m) (le_refl L)))
    hg.comap_le) hf.comap_le)

variable [NeZero d]

/-- The fresh matrix is centred, with integrable entries. -/
theorem blk_fresh_centred (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) (a c : Fin d) :
    Integrable (fun ω ↦ freshMatrix M x l g D hD ω a c) M.P.toMeasure ∧
      ∫ ω, freshMatrix M x l g D hD ω a c ∂M.P.toMeasure = 0 := by
  have hk (k : ℤ) := integral_average_oneShellMatrix_eq_zero M γ cstar hM (cube_isDomain x l)
    hD.1 hD.2.1 hD.2.2 k a c
  have hae : (fun ω ↦ freshMatrix M x l g D hD ω a c) =ᵐ[M.P.toMeasure] fun ω ↦
      (sigmaBar M (l - g))⁻¹ * ∑ k ∈ Finset.Ioc (l - (g : ℤ)) l,
        volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)) a c := by
    filter_upwards [freshMatrix_eq_sum_oneShellMatrix M] with ω hω
    rw [hω x l g D hD, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hint : Integrable (fun ω : ℤ → ShellField d ↦ ∑ k ∈ Finset.Ioc (l - (g : ℤ)) l,
      volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)) a c) M.P.toMeasure :=
    integrable_finsetSum _ fun k _ ↦ (hk k).1
  refine ⟨(hint.const_mul _).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, integral_finsetSum _ fun k _ ↦ (hk k).1,
    Finset.sum_eq_zero fun k _ ↦ (hk k).2, mul_zero]

/-- The fresh matrix: measurability, and `E exp(|T|²/s²) ≤ 2` once `d² √(48 g) b ≤ s`, where
`σ̄_{l-g} b` bounds the one-shell terms. -/
theorem blk_fresh_bounds (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s)
    (hshell : ∀ k ∈ Finset.Ioc (l - (g : ℤ)) l,
      psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
        (volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)))) M.P.toMeasure ≤
        ENNReal.ofReal (sigmaBar M (l - g) * b))
    (hbs : (d : ℝ) ^ 2 * (Real.sqrt (48 * g) * b) ≤ s) :
    Measurable[sigmaIoc M (l - g) l] (freshMatrix M x l g D hD) ∧
      AEMeasurable (freshMatrix M x l g D hD) M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (‖matrixOperatorNorm (freshMatrix M x l g D hD ω)‖ ^ 2 / s ^ 2))
        ∂M.P.toMeasure ≤ 2 := by
  have hm := (freshMatrix_measurable_and_map_neg M x l g D hD).1
  have hae : AEMeasurable (freshMatrix M x l g D hD) M.P.toMeasure :=
    AnomalousScaling.Proof.recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ) hm
  refine ⟨hm, hae, lintegral_exp_sq_le_two_of_le (blk_aestronglyMeasurable_norm hae) hs ?_⟩
  exact (psi2Norm_freshMatrix_le_of_shells M hM x l g D hD hb hshell).trans
    (ENNReal.ofReal_le_ofReal hbs)

/-- The one-shell part `Γ_k`: it is a function of `j_k`, with `E exp(|Γ_k|²/b²) ≤ 2`. -/
theorem blk_shellTerm_bounds (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) {k a c : ℤ} (hk : k ∈ Set.Ioc a c)
    {b : ℝ} (hb : 0 < b)
    (hshell : psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
        (volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)))) M.P.toMeasure ≤
        ENNReal.ofReal (sigmaBar M (l - g) * b)) :
    Measurable[sigmaIoc M a c] (blkShellTerm M x l g D k) ∧
      AEMeasurable (blkShellTerm M x l g D k) M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (‖matrixOperatorNorm (blkShellTerm M x l g D k ω)‖ ^ 2 / b ^ 2))
        ∂M.P.toMeasure ≤ 2 := by
  have hσ : 0 < sigmaBar M (l - g) := (Annealed.sigmaBar M (l - g)).2
  have hA : Measurable fun j : ShellField d ↦ ((sigmaBar M (l - g))⁻¹ •
      volumeAverageMat D (oneShellMatrix (cube_isDomain x l) j) : Mat d) :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦
      (measurable_average_oneShellMatrix (cube_isDomain x l) hD.1 hD.2.1 hD.2.2 a c).const_mul
        (sigmaBar M (l - g))⁻¹
  have hm : Measurable[sigmaIoc M a c] (blkShellTerm M x l g D k) :=
    hA.comp (blk_measurable_shell M hk)
  have hae : AEMeasurable (blkShellTerm M x l g D k) M.P.toMeasure :=
    (hA.comp (measurable_pi_apply k)).aemeasurable
  refine ⟨hm, hae, lintegral_exp_sq_le_two_of_le (blk_aestronglyMeasurable_norm hae) hb ?_⟩
  have he : (fun ω ↦ matrixOperatorNorm (blkShellTerm M x l g D k ω)) = fun ω ↦
      (sigmaBar M (l - g))⁻¹ • matrixOperatorNorm
        (volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k))) := by
    funext ω
    rw [blkShellTerm, blk_matrixOperatorNorm_smul, abs_of_pos (inv_pos.2 hσ), smul_eq_mul]
  rw [he, psi2Norm_const_smul, abs_of_pos (inv_pos.2 hσ)]
  refine (mul_le_mul_right hshell _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_pos.2 hσ).le, inv_mul_cancel_left₀ hσ.ne']

end AnomalousScaling.Block
