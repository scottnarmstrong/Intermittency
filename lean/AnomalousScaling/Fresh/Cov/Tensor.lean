module

public import AnomalousScaling.Fresh.Cov.Moments
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Rotation, trace and scale of the stationary second moments

The moment identities in AZ, Lemma 6.2, obtained directly from the laws of Lemma 6.1(c).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

variable {d : ℕ} [NeZero d]

theorem sum_integral_oneShellStationary_trace_mul (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (x : Vec d) (k : ℤ) (c e : Fin d) :
    (∑ i, ∫ ω : ℤ → ShellField d, oneShellStationary x (ω k) i i *
          oneShellStationary x (ω k) c e ∂M.P.toMeasure) = 0 := by
  let A (ω : ℤ → ShellField d) := oneShellStationary x (ω k)
  have hp := memLp_oneShellStationary_apply M γ cstar hM x k
  have hint (i : Fin d) :
      Integrable (fun ω ↦ A ω i i * A ω c e) M.P.toMeasure :=
    (hp i i).integrable_mul (hp c e)
  change (∑ i, ∫ ω, A ω i i * A ω c e ∂M.P.toMeasure) = 0
  rw [← integral_finsetSum _ (fun i _ ↦ hint i)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_trace_oneShellStationary M γ cstar hM k x] with ω hω
  change (∑ i, A ω i i * A ω c e) = 0
  change (∑ i, A ω i i) = 0 at hω
  rw [← Finset.sum_mul, hω, zero_mul]

theorem integral_oneShellStationary_mul_scale (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (k : ℤ) (a b c e : Fin d) :
    (∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω k) a b *
        oneShellStationary 0 (ω k) c e ∂M.P.toMeasure) =
      (3 : ℝ) ^ (2 * γ * (k : ℝ)) *
        ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b *
          oneShellStationary 0 (ω 0) c e ∂M.P.toMeasure := by
  let f (A : Mat d) := A a b * A c e
  have heval (i j : Fin d) : Measurable (fun A : Mat d ↦ A i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hf : Measurable f := (heval a b).mul (heval c e)
  let s := (3 : ℝ) ^ (γ * (k : ℝ))
  have hs : s ^ 2 = (3 : ℝ) ^ (2 * γ * (k : ℝ)) := by
    change ((3 : ℝ) ^ (γ * (k : ℝ))) ^ (2 : ℕ) = _
    rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  have hmap := map_oneShellStationary_scale M γ cstar hM k
  change _ = M.P.toMeasure.map (fun ω ↦ s • oneShellStationary 0 (ω 0)) at hmap
  have hm : Measurable (fun ω : ℤ → ShellField d ↦ s • oneShellStationary 0 (ω 0)) :=
    (AnomalousScaling.Fresh.measurable_oneShellStationary_eval 0 0).const_smul s
  have h := congrArg (fun μ : Measure (Mat d) ↦ ∫ A, f A ∂μ) hmap
  rw [integral_map (AnomalousScaling.Fresh.measurable_oneShellStationary_eval 0 k).aemeasurable hf.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable] at h
  refine h.trans ?_
  rw [← hs, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [f, Matrix.smul_apply, smul_eq_mul]
  ring

omit [NeZero d] in
/-- The entries of a conjugated matrix: `(R A Rᵗ)_{ab} = ∑_{i,j} R_{ai} R_{bj} A_{ij}`. -/
theorem conjugate_entry_sum (R A : Mat d) (a b : Fin d) :
    (R * A * matTranspose R) a b =
      ∑ i, ∑ j, R a i * R b j * A i j := by
  change (R * A * R.transpose) a b = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem integral_oneShellStationary_mul_conj (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M) (k : ℤ)
    (R : Mat d) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a b c e : Fin d) :
    (∑ i, ∑ j, ∑ t, ∑ u, R a i * R b j * R c t * R e u *
      ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω k) i j *
        oneShellStationary 0 (ω k) t u ∂M.P.toMeasure) =
      ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω k) a b *
        oneShellStationary 0 (ω k) c e ∂M.P.toMeasure := by
  let A (ω : ℤ → ShellField d) := oneShellStationary 0 (ω k)
  let f (B : Mat d) := B a b * B c e
  have heval (i j : Fin d) : Measurable (fun A : Mat d ↦ A i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hf : Measurable f := (heval a b).mul (heval c e)
  have hm : Measurable fun ω ↦ R * A ω * matTranspose R :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable.comp
      (AnomalousScaling.Fresh.measurable_oneShellStationary_eval 0 k)
  have h := congrArg (fun μ : Measure (Mat d) ↦ ∫ B, f B ∂μ)
    (map_oneShellStationary_conj M γ cstar hM hI k hR).symm
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_map (AnomalousScaling.Fresh.measurable_oneShellStationary_eval 0 k).aemeasurable
      hf.aestronglyMeasurable] at h
  refine Eq.trans ?_ h
  let g (i j t u : Fin d) (ω : ℤ → ShellField d) :=
    (R a i * R b j * R c t * R e u) * (A ω i j * A ω t u)
  have hp := memLp_oneShellStationary_apply M γ cstar hM (0 : Vec d) k
  have hg (i j t u : Fin d) : Integrable (g i j t u) M.P.toMeasure :=
    ((hp i j).integrable_mul (hp t u)).const_mul _
  calc
    _ = ∫ ω, ∑ i, ∑ j, ∑ t, ∑ u, g i j t u ω ∂M.P.toMeasure := by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun u _ ↦ hg i j t u)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun t _ ↦
        integrable_finsetSum _ fun u _ ↦ hg i j t u)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ (fun t _ ↦ integrable_finsetSum _ fun u _ ↦ hg i j t u)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_finsetSum _ (fun u _ ↦ hg i j t u)]
      exact Finset.sum_congr rfl fun u _ ↦ (integral_const_mul _ _).symm
    _ = _ := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      change _ = (R * A ω * matTranspose R) a b * (R * A ω * matTranspose R) c e
      rw [conjugate_entry_sum, conjugate_entry_sum]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ by
          unfold g
          ring

end AnomalousScaling.Fresh
