module

public import IntermittentField.Signed.Flux.Carrier
public import IntermittentField.Frozen.Defs.gradMatrix
public import IntermittentField.Signed.Pairing.FunPairing
import IntermittentField.Signed.Rep.Pairing

/-!
# The viscous pairing `⟨L^{ν_n}, g a ψ⟩` is `ivbalPair`

`sections/07-inviscid.tex:190-196`. For `ω ∈ Ω₂` and an admissible `ψ`, the `H^{-s₀}`–`H^{s₀}` pairing of the
functional `Φ ↦ ⟨Φ, 𝟙_D J^{ν_n}_0⟩` with `g a ψ` is the function pairing `∫ g a ψ : 𝟙_D J^{ν_n}_0`
(`sgpair_funPairing`), which is `ivbalPair σ₀ ω e_a n ψ` (`sgflux_funPairing_eq`).
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `𝟙_D J^{ν_n}_0` as a matrix field on `EuclideanSpace`. -/
@[expose] noncomputable def sgfluxJ (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) → Mat d :=
  fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix (ivbalNu σ₀ n).2 0 ω) (WithLp.ofLp x)

/-- The entries of `sgfluxJ` are `ivbalG`. -/
theorem sgfluxJ_apply (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i k : Fin d) : sgfluxJ σ₀ ω n x i k = ivbalG σ₀ ω (Pi.single k 1) n i (WithLp.ofLp x) := by
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [sgfluxJ, ivbalG, ivbalGrad, gradMatrix, hx]

omit [NeZero d] in
/-- An `L²` function on `Vec d` is `L²` on `EuclideanSpace`. -/
theorem sgflux_memLp_ofLp {f : Vec d → ℝ} (h : MemLp f 2 volume) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ f (WithLp.ofLp x)) 2 volume :=
  h.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d))

/-- The entries of `𝟙_D J^{ν_n}_0` are in `L²` on `ω ∈ Ω₂`. -/
theorem sgflux_memLp_J (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (n : ℕ) (i k : Fin d) :
    MemLp (fun x ↦ sgfluxJ σ₀ ω n x i k) 2 volume := by
  obtain ⟨A, t, -, hb⟩ := ivbal_G_bound M hγ σ₀ hω (Pi.single k 1)
  have := sgflux_memLp_ofLp (ivflux_memLp (hb n i).1)
  simpa [sgfluxJ_apply] using this

/-- **`⟨ψ, 𝟙_D J^{ν_n}_0 e_a⟩ = ivbalPair`**: the function pairing of `g a ψ` with `𝟙_D J^{ν_n}_0` is
`∫_D (𝐤_0 ∇u^{ν_n}_0[e_a]) · ψ`. -/
theorem sgflux_funPairing_eq (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (a : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → Vec d}
    (hψ : ivbalAdmissible M.gamma (sgfluxVec ψ)) (n : ℕ) :
    funPairing (sgfluxG ω a ψ) (sgfluxJ σ₀ ω n) = ivbalPair σ₀ ω (Pi.single a 1) n (sgfluxVec ψ) := by
  have hdual i : MemLp (ivbalDual ω (sgfluxVec ψ) i) 2 volume :=
    ivflux_memLp (ivbal_dual_admissible M hγ hω.1 hψ i).choose_spec
  obtain ⟨A, t, -, hb⟩ := ivbal_G_bound M hγ σ₀ hω (Pi.single a 1)
  have hG i : MemLp (ivbalG σ₀ ω (Pi.single a 1) n i) 2 volume := ivflux_memLp (hb n i).1
  have hint : ∀ i j, Integrable (fun x ↦ sgfluxG ω a ψ x i j * sgfluxJ σ₀ ω n x i j) := fun i j ↦ by
    by_cases hj : j = a
    · have e : (fun x ↦ sgfluxG ω a ψ x i j * sgfluxJ σ₀ ω n x i j) =
          fun x ↦ ivbalDual ω (sgfluxVec ψ) i (WithLp.ofLp x) * sgfluxJ σ₀ ω n x i j := by
        funext x; rw [hj, sgfluxG_apply_self]
      rw [e]
      exact (sgflux_memLp_ofLp (hdual i)).integrable_mul (sgflux_memLp_J M hγ σ₀ hω n i j)
    · have e : (fun x ↦ sgfluxG ω a ψ x i j * sgfluxJ σ₀ ω n x i j) = fun _ ↦ 0 := by
        funext x; rw [sgfluxG_apply_ne ω hj, zero_mul]
      rw [e]
      exact integrable_zero _ _ _
  rw [sgpair_funPairing_eq hint, ivbal_pair_eq σ₀ ω (Pi.single a 1) n _ hG hdual]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single a (fun j _ hj ↦ by simp [sgfluxG_apply_ne ω hj]) (by simp)]
  have e : (fun x : EuclideanSpace ℝ (Fin d) ↦ sgfluxG ω a ψ x i a * sgfluxJ σ₀ ω n x i a) =
      fun x ↦ ivbalDual ω (sgfluxVec ψ) i (WithLp.ofLp x) * ivbalG σ₀ ω (Pi.single a 1) n i (WithLp.ofLp x) := by
    funext x; rw [sgfluxG_apply_self, sgfluxJ_apply]
  rw [e, sgrep_integral_ofLp (fun y ↦ ivbalDual ω (sgfluxVec ψ) i y * ivbalG σ₀ ω (Pi.single a 1) n i y)]
  simp only [mul_comm]

end IntermittentField
