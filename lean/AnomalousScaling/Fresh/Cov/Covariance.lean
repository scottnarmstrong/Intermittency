module

public import AnomalousScaling.Fresh.Shell.Laws
public import AnomalousScaling.Frozen.Defs.freshC
import AnomalousScaling.Fresh.Cov.CubeLimit
import AnomalousScaling.Fresh.Cov.Energy
import AnomalousScaling.Fresh.Cov.Tensor
import AnomalousScaling.Fresh.IsoTensor.Covariance
import AnomalousScaling.Fresh.IsoTensor.Identities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Covariance of one shell

AZ, Lemma 6.2, `06-fresh.tex:80–119`.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

variable {d : ℕ} [NeZero d]

theorem integral_volumeAverage_oneShellMatrix_column_eq_sum (M : ABKModel d)
    (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (n : ℕ) (b : Fin d) :
    let U := cube (0 : Vec d) (n : ℤ)
    let A := fun x (ω : ℤ → ShellField d) ↦
      oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) x
    (∫ ω, volumeAverage U (fun x ↦ ∑ i, A x ω i b ^ 2) ∂M.P.toMeasure) =
      ∑ i, ∫ ω, volumeAverage U (fun x ↦ A x ω i b * A x ω i b) ∂M.P.toMeasure := by
  intro U A
  let μ := M.P.toMeasure
  let f (i : Fin d) (x : Vec d) (ω : ℤ → ShellField d) := A x ω i b * A x ω i b
  have hint (i : Fin d) (ω : ℤ → ShellField d) : IntegrableOn (fun x ↦ f i x ω) U :=
    let h := memLp_oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) i b
    h.integrable_mul h
  have hm (i : Fin d) : Integrable (fun ω ↦ volumeAverage U (fun x ↦ f i x ω)) μ := by
    have h : Integrable (Function.uncurry (f i)) ((volume.restrict U).prod μ) :=
      integrable_uncurry_oneShellMatrix_mul M γ cstar hM (n : ℤ) i b i b
    exact h.integral_prod_right.const_mul _
  have he (ω : ℤ → ShellField d) :
      volumeAverage U (fun x ↦ ∑ i, A x ω i b ^ 2) =
        ∑ i, volumeAverage U (fun x ↦ f i x ω) := by
    simp only [pow_two]
    change (volume U).toReal⁻¹ * (∫ x in U, ∑ i, f i x ω) = _
    rw [integral_finsetSum _ (fun i _ ↦ hint i ω), Finset.mul_sum]
    rfl
  simp_rw [he]
  exact integral_finsetSum _ fun i _ ↦ hm i

theorem sum_integral_oneShellStationary_column (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M) (b : Fin d) :
    (∑ i, ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) i b *
      oneShellStationary 0 (ω 0) i b ∂M.P.toMeasure) = cstar * Real.log 3 := by
  have h₁ := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    tendsto_integral_volumeAverage_oneShellMatrix_mul M γ cstar hM hI i b i b
  have h₂ := tendsto_integral_volumeAverage_oneShellMatrix_column_sq M γ cstar hM b
  refine tendsto_nhds_unique (h₁.congr fun n ↦ ?_) h₂
  exact (integral_volumeAverage_oneShellMatrix_column_eq_sum M γ cstar hM n b).symm

/-- AZ Lemma 6.2: the second moments of the stationary matrix of shell `k`. -/
theorem integral_oneShellStationary_mul_eq_freshC (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M)
    (k : ℤ) (a b c e : Fin d) :
    (∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω k) a b *
      oneShellStationary 0 (ω k) c e ∂M.P.toMeasure) =
      cstar * Real.log 3 * (3 : ℝ) ^ (2 * γ * (k : ℝ)) * freshC d a b c e := by
  let T (i j t u : Fin d) := ∫ ω : ℤ → ShellField d,
    oneShellStationary 0 (ω 0) i j * oneShellStationary 0 (ω 0) t u ∂M.P.toMeasure
  have hd := M.shellPrefix.dimension
  obtain ⟨s, hs⟩ := isoTensor_eq_mul_freshC (C := freshC d) (M := T) hd
    (fun _ _ _ _ ↦ rfl)
    (fun R hR ↦ integral_oneShellStationary_mul_conj M γ cstar hM hI 0 R hR)
    (sum_integral_oneShellStationary_trace_mul M γ cstar hM 0 0)
    (integral_oneShellStationary_mul_swap M γ cstar hM hI)
  have hlam := sum_integral_oneShellStationary_column M γ cstar hM hI b
  change (∑ i, T i b i b) = _ at hlam
  simp_rw [hs, ← Finset.mul_sum] at hlam
  rw [sum_freshC_contract (C := freshC d) hd (fun _ _ _ _ ↦ rfl), Matrix.one_apply_eq, mul_one]
    at hlam
  rw [integral_oneShellStationary_mul_scale M γ cstar hM k]
  change (3 : ℝ) ^ (2 * γ * (k : ℝ)) * T a b c e = _
  rw [hs, hlam]
  ring

end AnomalousScaling.Fresh
