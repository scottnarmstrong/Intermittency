module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianShellLaw
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Frozen.Gaussian.ExistsUniqueGaussianZeroShellLaw
public import SpontaneousStochasticity.Frozen.Gaussian.IsGaussianZeroShellLawGaussianZeroShellLaw
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Defs.Rotation
import SpontaneousStochasticity.Gaussian.Sequence.Law
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# `O(d)`-invariance of the Gaussian shell law (non-vacuity)

AZ Assumption 1.2 for the Gaussian example with an `O(d)`-invariant profile: the conjugated zero-shell law
`μ.map (conjShell Rᵀ)` is again a centred Gaussian field with the covariance of `IsGaussianZeroShellLaw`
(the profile autocorrelation is `O(d)`-invariant, and `Σ_a S_{ai} S_{al} = δ_{il}` turns the covariance tensor
`δ_{il}δ_{km} - δ_{im}δ_{kl}` into itself), so it equals `μ` by uniqueness of the Gaussian zero-shell law.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions AnomalousScaling
open SpontaneousStochasticity SpontaneousStochasticity.Gaussian

namespace IntermittentField.NonVacuity

variable {d : ℕ}

/-- The profile autocorrelation of an `O(d)`-invariant profile is `O(d)`-invariant. -/
theorem profileAutocorr_matVecMul_orthogonal {psi : Vec d → ℝ}
    (hrot : ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ x, psi (matVecMul R x) = psi x)
    {S : Mat d} (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) :
    profileAutocorr psi (matVecMul S z) = profileAutocorr psi z := by
  have h := setIntegral_comp_matVecMul hS (U := Set.univ) (V := Set.univ)
    (Set.preimage_univ.symm) (fun y => psi y * psi (y + matVecMul S z))
  simp only [Measure.restrict_univ] at h
  rw [profileAutocorr, ← h, profileAutocorr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [← matVecMul_add, hrot S hS]

/-- The entries of the conjugated field: `(Sᵀ j(Sx) S)_{ik} = Σ_{a,b} S_{ai} S_{bk} j(Sx)_{ab}`. -/
theorem conjShell_apply_entry (S : Mat d) (j : ShellField d) (x : Vec d) (i k : Fin d) :
    conjShell S j x i k = ∑ a, ∑ b, S a i * S b k * j (matVecMul S x) a b := by
  change (matTranspose S * j (matVecMul S x) * S) i k = _
  simp only [Matrix.mul_apply, matTranspose, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_comm, mul_left_comm]

variable {a : ℝ} {psi : Vec d → ℝ} {mu : ProbabilityMeasure (ShellField d)}

/-- The point values of the conjugated field form a Gaussian process. -/
theorem isGaussianProcess_conjShell (hmu : IsGaussianZeroShellLaw d a psi mu) (S : Mat d) :
    IsGaussianProcess
      (fun (p : Vec d × Fin d × Fin d) (j : ShellField d) => conjShell S j p.1 p.2.1 p.2.2)
      mu.toMeasure := by
  refine hmu.gaussian.of_isGaussianProcess fun p => ?_
  let pt : Fin d × Fin d → Vec d × Fin d × Fin d := fun ab => (matVecMul S p.1, ab.1, ab.2)
  refine ⟨Finset.univ.image pt,
    ∑ ab : Fin d × Fin d, (S ab.1 p.2.1 * S ab.2 p.2.2) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset.univ.image pt => ℝ)
        ⟨pt ab, Finset.mem_image_of_mem _ (Finset.mem_univ ab)⟩, fun j => ?_⟩
  rw [conjShell_apply_entry, ← Finset.sum_product']
  simp [pt, Finset.restrict_def]

private theorem memLp_entry (hmu : IsGaussianZeroShellLaw d a psi mu) (x : Vec d) (a' b : Fin d) :
    MemLp (fun j : ShellField d => j x a' b) 2 mu.toMeasure :=
  (hmu.gaussian.hasGaussianLaw_eval (x, a', b)).memLp_two

/-- The tensor identity, for a matrix `s` with `Σ_a s_{ai} s_{al} = δ_{il}`:
`Σ s_{ai} s_{bk} s_{cl} s_{em} [a = c ∧ b = e] = δ_{il} δ_{km}`. -/
private theorem sum_tensor {s : Fin d → Fin d → ℝ}
    (hs : ∀ i l, ∑ a, s a i * s a l = if i = l then 1 else 0) (i k l m : Fin d) :
    ∑ a, ∑ b, ∑ c, ∑ e, s a i * s b k * (s c l * s e m) * (if a = c ∧ b = e then 1 else 0) =
      if i = l ∧ k = m then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∀ a b : Fin d, s a i * s b k * (s a l * s b m) = (s a i * s a l) * (s b k * s b m) :=
    fun a b => by ring
  simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, hs]
  split_ifs <;> simp

private theorem sum_tensor_swap {s : Fin d → Fin d → ℝ}
    (hs : ∀ i l, ∑ a, s a i * s a l = if i = l then 1 else 0) (i k l m : Fin d) :
    ∑ a, ∑ b, ∑ c, ∑ e, s a i * s b k * (s c l * s e m) * (if a = e ∧ b = c then 1 else 0) =
      if i = m ∧ k = l then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∀ a b : Fin d, s a i * s b k * (s b l * s a m) = (s a i * s a m) * (s b k * s b l) :=
    fun a b => by ring
  simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, hs]
  split_ifs <;> simp

/-- The conjugation by an orthogonal matrix preserves the Gaussian characterization of the zero-shell law. -/
theorem isGaussianZeroShellLaw_map_conjShell
    (hrot : ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ x, psi (matVecMul R x) = psi x)
    (hmu : IsGaussianZeroShellLaw d a psi mu) {S : Mat d}
    (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IsGaussianZeroShellLaw d a psi (mu.map (conjShell S)) := by
  have hA := measurable_conjShell S
  have hint : ∀ x a' b, Integrable (fun j : ShellField d => j x a' b) mu.toMeasure :=
    fun x a' b => (memLp_entry hmu x a' b).integrable one_le_two
  refine ⟨?_, fun x i k => ?_, fun x y i k l m => ?_⟩
  · constructor
    intro I
    let ev : ShellField d → I → ℝ := fun j p => j p.1.1 p.1.2.1 p.1.2.2
    have hev : Measurable ev := Measurable.of_eval fun p =>
      ShellField.measurable_eval_entry p.1.1 p.1.2.1 p.1.2.2
    refine ⟨hev.aemeasurable, ?_⟩
    change IsGaussian (((mu.map (conjShell S)).toMeasure).map ev)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hev hA]
    exact ((isGaussianProcess_conjShell hmu S).hasGaussianLaw I).isGaussian_map
  · rw [ProbabilityMeasure.toMeasure_map,
      integral_map hA.aemeasurable (ShellField.measurable_eval_entry x i k).aestronglyMeasurable]
    simp_rw [conjShell_apply_entry]
    rw [integral_finsetSum _ fun a' _ => integrable_finsetSum _ fun b _ =>
      (hint _ a' b).const_mul _]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [integral_finsetSum _ fun b _ => (hint _ a' b).const_mul _]
    exact Finset.sum_eq_zero fun b _ => by rw [integral_const_mul, hmu.mean_zero, mul_zero]
  · have hdisp : matVecMul S y - matVecMul S x = matVecMul S (y - x) := (Matrix.mulVec_sub S y x).symm
    have hprod : ∀ j : ShellField d, conjShell S j x i k * conjShell S j y l m =
        ∑ a, ∑ b, ∑ c, ∑ e, S a i * S b k * (S c l * S e m) *
          (j (matVecMul S x) a b * j (matVecMul S y) c e) := fun j => by
      rw [conjShell_apply_entry, conjShell_apply_entry, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun e _ => by ring
    have hI : ∀ a' b c e, Integrable (fun j : ShellField d =>
        S a' i * S b k * (S c l * S e m) *
          (j (matVecMul S x) a' b * j (matVecMul S y) c e)) mu.toMeasure := fun a' b c e =>
      ((memLp_entry hmu _ a' b).integrable_mul (memLp_entry hmu _ c e)).const_mul _
    have he : Measurable (fun j : ShellField d => j x i k * j y l m) :=
      (ShellField.measurable_eval_entry x i k).mul (ShellField.measurable_eval_entry y l m)
    rw [ProbabilityMeasure.toMeasure_map, integral_map hA.aemeasurable he.aestronglyMeasurable]
    have hs : ∀ i l : Fin d, ∑ a', S a' i * S a' l = if i = l then 1 else 0 := fun i l => by
      have h := congrFun (congrFun (orthogonal_transpose_mul hS) i) l
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact h
    have hK := profileAutocorr_matVecMul_orthogonal hrot hS (y - x)
    simp_rw [hprod]
    rw [integral_finsetSum _ fun a' _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun e _ => hI a' b c e]
    calc _ = ∑ a', ∑ b, ∑ c, ∑ e, S a' i * S b k * (S c l * S e m) *
            ((a ^ 2 * profileAutocorr psi (y - x)) *
              ((if a' = c ∧ b = e then 1 else 0) - if a' = e ∧ b = c then 1 else 0)) := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
            integrable_finsetSum _ fun e _ => hI a' b c e]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun e _ => hI a' b c e]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [integral_finsetSum _ fun e _ => hI a' b c e]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [integral_const_mul, hmu.covariance, hdisp, hK]
      _ = _ := by
          have : ∀ a' b c e : Fin d, S a' i * S b k * (S c l * S e m) *
              ((a ^ 2 * profileAutocorr psi (y - x)) *
                ((if a' = c ∧ b = e then 1 else 0) - if a' = e ∧ b = c then 1 else 0)) =
              a ^ 2 * profileAutocorr psi (y - x) *
                (S a' i * S b k * (S c l * S e m) * (if a' = c ∧ b = e then 1 else 0)) -
              a ^ 2 * profileAutocorr psi (y - x) *
                (S a' i * S b k * (S c l * S e m) * (if a' = e ∧ b = c then 1 else 0)) :=
            fun a' b c e => by ring
          simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [sum_tensor hs, sum_tensor_swap hs]
          ring

/-- **AZ Assumption 1.2 for Gaussian shells**: the Gaussian shell law of an `O(d)`-invariant admissible profile
is rotation invariant. -/
theorem isRotationInvariant_of_gaussian {psi : Vec d → ℝ} (hpsi : IsShellProfile d psi)
    (hrot : ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ x, psi (matVecMul R x) = psi x)
    (a γ : ℝ) (M : ABKModel d) (hM : M.P = gaussianShellLaw d γ a psi) :
    IsRotationInvariant M := by
  intro R hR
  have hμ := isGaussianZeroShellLaw_gaussianZeroShellLaw hpsi a
  have hz : ShellField.zeroShellLaw M.P = gaussianZeroShellLaw d a psi := by
    rw [hM, gaussianShellLaw]
    exact zeroShellLaw_shellSequenceLawOf γ _
  rw [hz]
  have h := (existsUnique_gaussianZeroShellLaw hpsi a).unique
    (isGaussianZeroShellLaw_map_conjShell hrot hμ (orthogonal_transpose_mem hR)) hμ
  exact congrArg ProbabilityMeasure.toMeasure h

end IntermittentField.NonVacuity
