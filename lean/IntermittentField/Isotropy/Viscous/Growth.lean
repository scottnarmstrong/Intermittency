module

public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.radialHarmonic
public import AnomalousScaling.Model.Core.Rotation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Growth and continuity of `radialHarmonic`

For `p > 0` and a spherical harmonic `h`, `g = radialHarmonic p h` is continuous with
`|g y| ≤ C |y|^p`, so `x ↦ g (Z x.1)` is continuous with polynomial growth on `Mat d × Mat d`
when `Z` is `A ↦ Aη` or `A ↦ Aᵗη` (`06:144`). -/

public section

open Homogenization Filter Topology
open scoped Matrix.Norms.Elementwise

namespace IntermittentField.Isotropy

variable {d : ℕ}

theorem euclidNorm_pos {y : Fin d → ℝ} (hy : y ≠ 0) : 0 < MatrixChaos.euclidNorm y :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i))
    (fun h ↦ hy (dotProduct_self_eq_zero.1 h.symm)))

private theorem unit_dotProduct {y : Fin d → ℝ} (hy : y ≠ 0) :
    ((MatrixChaos.euclidNorm y)⁻¹ • y) ⬝ᵥ ((MatrixChaos.euclidNorm y)⁻¹ • y) = 1 := by
  have h1 : MatrixChaos.euclidNorm y * MatrixChaos.euclidNorm y = y ⬝ᵥ y :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i))
  have h2 := (euclidNorm_pos hy).ne'
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← h1]
  field_simp

private theorem exists_bound {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : MatrixChaos.IsSphericalHarmonic j h) :
    ∃ C, 0 ≤ C ∧ ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → |h u| ≤ C := by
  obtain ⟨Q, -, -, hQ⟩ := hh
  have hc : IsCompact {u : Fin d → ℝ | u ⬝ᵥ u = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1)).subset fun u hu ↦ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : u i * u i ≤ 1 := by
      calc u i * u i ≤ ∑ k, u k * u k :=
            Finset.single_le_sum (f := fun k ↦ u k * u k) (fun k _ ↦ mul_self_nonneg _)
              (Finset.mem_univ i)
        _ = 1 := hu
    simpa using abs_le_one_iff_mul_self_le_one.2 this
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    ((MvPolynomial.continuous_eval (p := Q)).continuousOn : ContinuousOn (MvPolynomial.eval · Q) _)
  exact ⟨max C 0, le_max_right _ _, fun u hu ↦ by
    rw [hQ u hu]; exact (hC u hu).trans (le_max_left _ _)⟩

/-- `|g y| ≤ C |y|^p` for `g = radialHarmonic p h`, `p > 0`. -/
theorem abs_radialHarmonic_le {j : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : MatrixChaos.IsSphericalHarmonic j h) {p : ℝ} (hp : 0 < p) :
    ∃ C, 0 ≤ C ∧ ∀ y, |MatrixChaos.radialHarmonic p h y| ≤ C * MatrixChaos.euclidNorm y ^ p := by
  obtain ⟨C, hC0, hC⟩ := exists_bound hh
  refine ⟨C, hC0, fun y ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy
    simp [MatrixChaos.radialHarmonic, MatrixChaos.euclidNorm, hp.ne']
  have hn := euclidNorm_pos hy
  rw [MatrixChaos.radialHarmonic, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ (unit_dotProduct hy)) (Real.rpow_nonneg hn.le _)

/-- `radialHarmonic p h` is continuous for `p > 0` and a spherical harmonic `h`. -/
theorem continuous_radialHarmonic {j : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : MatrixChaos.IsSphericalHarmonic j h) {p : ℝ} (hp : 0 < p) :
    Continuous (MatrixChaos.radialHarmonic (d := d) p h) := by
  obtain ⟨Q, -, -, hQ⟩ := id hh
  obtain ⟨C, -, hC⟩ := abs_radialHarmonic_le hh hp
  have hcn : Continuous (MatrixChaos.euclidNorm (d := d)) :=
    Real.continuous_sqrt.comp (by unfold dotProduct; fun_prop)
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have h0 : MatrixChaos.radialHarmonic p h (0 : Fin d → ℝ) = 0 := by
      simp [MatrixChaos.radialHarmonic, MatrixChaos.euclidNorm, hp.ne']
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun z ↦ hC z) ?_
    have : Tendsto (fun z : Fin d → ℝ ↦ C * MatrixChaos.euclidNorm z ^ p) (𝓝 0) (𝓝 (C * 0)) := by
      refine tendsto_const_nhds.mul ?_
      have := ((Real.continuous_rpow_const hp.le).comp hcn).tendsto (0 : Fin d → ℝ)
      have h0 : MatrixChaos.euclidNorm (0 : Fin d → ℝ) ^ p = 0 := by
        simp [MatrixChaos.euclidNorm, hp.ne']
      rwa [Function.comp_apply, h0] at this
    simpa using this
  · have hn : MatrixChaos.euclidNorm y ≠ 0 := (euclidNorm_pos hy).ne'
    have hs : ∀ z : Fin d → ℝ, z ⬝ᵥ z = 1 → h z = MvPolynomial.eval z Q := hQ
    have : ∀ᶠ z in 𝓝 y, MatrixChaos.radialHarmonic p h z =
        MatrixChaos.euclidNorm z ^ p * MvPolynomial.eval ((MatrixChaos.euclidNorm z)⁻¹ • z) Q := by
      refine Eventually.of_forall fun z ↦ ?_
      unfold MatrixChaos.radialHarmonic
      by_cases hz : z = 0
      · subst hz; simp [MatrixChaos.euclidNorm, hp.ne']
      have hn := euclidNorm_pos hz
      congr 1
      exact hs _ (unit_dotProduct hz)
    refine ContinuousAt.congr ?_ (this.mono fun z hz ↦ hz.symm)
    refine ContinuousAt.mul ((Real.continuous_rpow_const hp.le).comp hcn).continuousAt ?_
    exact (MvPolynomial.continuous_eval (p := Q)).continuousAt.comp
      ((hcn.continuousAt.inv₀ hn).smul continuousAt_id)

private theorem euclidNorm_le {y : Fin d → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i, |y i| ≤ B) :
    MatrixChaos.euclidNorm y ≤ Real.sqrt d * B := by
  have h1 : y ⬝ᵥ y ≤ d * (B * B) := by
    calc y ⬝ᵥ y ≤ ∑ _i : Fin d, B * B :=
          Finset.sum_le_sum fun i _ ↦ by
            have := abs_mul_abs_self (y i)
            nlinarith [hB i, abs_nonneg (y i)]
      _ = d * (B * B) := by simp
  calc MatrixChaos.euclidNorm y ≤ Real.sqrt (d * (B * B)) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt d * B := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul_self hB0]

/-- The map `Z` of *The intermittent field* (`A ↦ Aη` or `A ↦ Aᵗη`) composed with
`radialHarmonic p h` is continuous on `Mat d × Mat d` (through the first factor) and of polynomial
growth. -/
theorem continuous_and_growth_radialHarmonic {j : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : MatrixChaos.IsSphericalHarmonic j h) {p : ℝ} (hp : 0 < p) (η : Vec d) (Z : Mat d → Vec d)
    (hZ : Z = (fun A ↦ matVecMul A η) ∨ Z = (fun A ↦ matVecMul (matTranspose A) η)) :
    Continuous (fun x : Mat d × Mat d ↦ MatrixChaos.radialHarmonic p h (Z x.1)) ∧
      ∃ Cg q : ℝ, ∀ x : Mat d × Mat d,
        |MatrixChaos.radialHarmonic p h (Z x.1)| ≤ Cg * (1 + ‖x‖ ^ q) := by
  have hZc : Continuous Z := by
    rcases hZ with rfl | rfl <;>
      exact continuous_pi fun i ↦ continuous_finsetSum _ fun k _ ↦ by
        (try simp only [matTranspose, Matrix.transpose_apply]); fun_prop
  refine ⟨(continuous_radialHarmonic hh hp).comp (hZc.comp continuous_fst), ?_⟩
  obtain ⟨C, hC0, hC⟩ := abs_radialHarmonic_le hh hp
  set S : ℝ := ∑ k, |η k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hent : ∀ A : Mat d, ∀ i, |Z A i| ≤ ‖A‖ * S := fun A i ↦ by
    have key : ∀ f : Fin d → ℝ, (∀ k, |f k| ≤ ‖A‖) → |∑ k, f k * η k| ≤ ‖A‖ * S := fun f hf ↦ by
      calc |∑ k, f k * η k| ≤ ∑ k, |f k * η k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, ‖A‖ * |η k| := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf k) (abs_nonneg _)
        _ = ‖A‖ * S := (Finset.mul_sum _ _ _).symm
    rcases hZ with rfl | rfl
    · exact key (fun k ↦ A i k) fun k ↦ Matrix.norm_entry_le_entrywise_sup_norm A
    · exact key (fun k ↦ A k i) fun k ↦ Matrix.norm_entry_le_entrywise_sup_norm A
  have hK : ∀ A : Mat d, MatrixChaos.euclidNorm (Z A) ≤ (Real.sqrt d * S) * ‖A‖ := fun A ↦ by
    have := euclidNorm_le (mul_nonneg (norm_nonneg A) hS) (hent A)
    linarith [mul_comm ‖A‖ S, mul_assoc (Real.sqrt d) S ‖A‖, mul_assoc (Real.sqrt d) ‖A‖ S,
      show Real.sqrt d * (‖A‖ * S) = Real.sqrt d * S * ‖A‖ by ring]
  refine ⟨C * (Real.sqrt d * S) ^ p, p, fun x ↦ ?_⟩
  have h1 : MatrixChaos.euclidNorm (Z x.1) ^ p ≤ ((Real.sqrt d * S) * ‖x.1‖) ^ p :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (hK x.1) hp.le
  have h2 : ‖x.1‖ ^ p ≤ ‖x‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le x) hp.le
  have h3 : 0 ≤ (Real.sqrt d * S) ^ p := Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hS) _
  calc |MatrixChaos.radialHarmonic p h (Z x.1)| ≤ C * MatrixChaos.euclidNorm (Z x.1) ^ p := hC _
    _ ≤ C * (((Real.sqrt d * S) * ‖x.1‖) ^ p) := mul_le_mul_of_nonneg_left h1 hC0
    _ = C * (Real.sqrt d * S) ^ p * ‖x.1‖ ^ p := by
        rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) hS) (norm_nonneg _)]; ring
    _ ≤ C * (Real.sqrt d * S) ^ p * ‖x‖ ^ p :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 h3)
    _ ≤ C * (Real.sqrt d * S) ^ p * (1 + ‖x‖ ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0 h3)

end IntermittentField.Isotropy
