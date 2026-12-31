module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Exponents.Oscillation.Sum.Pointwise
import IntermittentField.Exponents.Oscillation.Sum.Count
import IntermittentField.Exponents.Oscillation.Sum.Linear

/-!
# Lemma 8.5, Step 2: the sum over the cubes `U_z`, one realization (08:190-195)
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `∑_{Q ∈ 𝒞_{-k}(D), Q ∩ W ≠ ∅} |Q| |𝔹_Q ξ|^p`; for `W = ½D` the integrand of (e.ex.fixed). -/
@[expose] noncomputable def exoscCells (W : Set (Vec d)) (ω : ℤ → ShellField d) (ξ : Vec d) (p : ℝ) (k : ℤ) : ℝ :=
  ∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 | (cube (latticePt (-k) y) (-k) ∩ W).Nonempty},
    (3 : ℝ) ^ (-(k * d : ℤ)) * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ) ^ p

omit [NeZero d] in
theorem exosc_cubeOscillation_nonneg (U : Set (Vec d)) (l : ℤ) (f : Vec d → ℝ) :
    0 ≤ cubeOscillation U l f :=
  mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)

/-- The pointwise bound (for a realization on which `u⁰_0[ξ] = ∑ ξ_k u⁰_0[e_k]`):
`∑_z w_z M(U_z; u)^p ≤ K ∑_n ρ^n C₀ ∑_{Q ∈ 𝒞_{-J-(n-j₀)}} |Q| |𝔹_Q ξ|^p`. -/
theorem exosc_sum_pointwise {p : ℝ} (hp : 2 ≤ p) {K : ℝ≥0∞} (j₀ : ℕ) (J : ℤ) (W : Set (Vec d))
    (hW : W ⊆ cube 0 0) (Z : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hw0 : ∀ m ∈ Z, 0 ≤ w m)
    (hw : ∀ m ∈ Z, w m ≤ C₀ * (3 : ℝ) ^ (-(J * d : ℤ)))
    (hU : ∀ m ∈ Z, cube (latticePt (-J) m) ((j₀ : ℤ) - J) ⊆ W)
    (ξ : Vec d) (ω : ℤ → ShellField d)
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ k, ξ k * inviscidSolution 0 (Pi.single k 1) ω x)
    (hK : ∀ z : Vec d, ENNReal.ofReal (cubeOscillation (cube z ((j₀ : ℤ) - J)) ((j₀ : ℤ) - J)
        (inviscidSolution 0 ξ ω)) ^ p ≤ K * ∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ (-((p + 1) / 2))) ^ n *
          exoscMoment (inviscidSolution 0 ξ ω) z ((j₀ : ℤ) - J) p (max n j₀))) :
    ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) ((j₀ : ℤ) - J))
        ((j₀ : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p) ≤
      K * ∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ (-((p + 1) / 2))) ^ n *
        (C₀ * exoscCells W ω ξ p (J + ((n - j₀ : ℕ) : ℤ)))) := by
  set ρ : ℝ := (3 : ℝ) ^ (-((p + 1) / 2)) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  set i : ℤ := (j₀ : ℤ) - J with hi
  set u := inviscidSolution 0 ξ ω with hu
  have hp0 : 0 ≤ p := by linarith
  have h1 : ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) i) i u ^ p) =
      ∑ m ∈ Z, ENNReal.ofReal (w m) * ENNReal.ofReal (cubeOscillation (cube (latticePt (-J) m) i) i u) ^ p := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m hm ↦ mul_nonneg (hw0 m hm)
      (Real.rpow_nonneg (exosc_cubeOscillation_nonneg _ _ _) _)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [ENNReal.ofReal_mul (hw0 m hm), ENNReal.ofReal_rpow_of_nonneg (exosc_cubeOscillation_nonneg _ _ _) hp0]
  have h2 : ∀ n : ℕ, ∑ m ∈ Z, w m * exoscMoment u (latticePt (-J) m) i p (max n j₀) ≤
      C₀ * exoscCells W ω ξ p (J + ((n - j₀ : ℕ) : ℤ)) := fun n ↦ by
    have hmax : max n j₀ = j₀ + (n - j₀) := by omega
    have hF := exosc_cell_sum_le (J := J) j₀ (n - j₀) W hW Z w hC₀ hw hU
      (fun c k ↦ vecNorm (matVecMul (inviscidCellMatrix 0 c k ω) ξ) ^ p)
      (fun c k ↦ Real.rpow_nonneg (by simp [vecNorm]) _)
    simp only [exoscMoment, hmax, hu, exosc_faceGrad_inviscid ξ hlin]
    exact hF
  calc ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) i) i u ^ p)
      = ∑ m ∈ Z, ENNReal.ofReal (w m) * ENNReal.ofReal (cubeOscillation (cube (latticePt (-J) m) i) i u) ^ p := h1
    _ ≤ ∑ m ∈ Z, ENNReal.ofReal (w m) * (K * ∑' n : ℕ, ENNReal.ofReal (ρ ^ n *
          exoscMoment u (latticePt (-J) m) i p (max n j₀))) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul' le_rfl (hK _)
    _ = K * ∑' n : ℕ, ENNReal.ofReal (ρ ^ n * ∑ m ∈ Z, w m * exoscMoment u (latticePt (-J) m) i p (max n j₀)) := by
        have hA : ∀ (m : Fin d → ℤ) (n : ℕ), 0 ≤ exoscMoment u (latticePt (-J) m) i p (max n j₀) := fun m n ↦
          descendantsAverage_nonneg _ _ _ fun _ _ ↦ Real.rpow_nonneg (by simp [vecNorm]) _
        have e : ∀ m, ENNReal.ofReal (w m) * (K * ∑' n : ℕ, ENNReal.ofReal (ρ ^ n *
            exoscMoment u (latticePt (-J) m) i p (max n j₀))) = K * ∑' n : ℕ, ENNReal.ofReal (w m) *
              ENNReal.ofReal (ρ ^ n * exoscMoment u (latticePt (-J) m) i p (max n j₀)) := fun m ↦ by
          rw [mul_left_comm, ENNReal.tsum_mul_left]
        simp_rw [e]
        rw [← Finset.mul_sum]
        congr 1
        rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
        refine tsum_congr fun n ↦ ?_
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
          fun m hm ↦ mul_nonneg (pow_nonneg hρ0 n) (mul_nonneg (hw0 m hm) (hA m n))]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [← ENNReal.ofReal_mul (hw0 m hm)]
        congr 1; ring
    _ ≤ K * ∑' n : ℕ, ENNReal.ofReal (ρ ^ n * (C₀ * exoscCells W ω ξ p (J + ((n - j₀ : ℕ) : ℤ)))) := by
        gcongr with n
        exact h2 n

end IntermittentField
