module

public import SpontaneousStochasticity.Interfaces.Energyform
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SpontaneousStochasticity.Modulus.StreamBounds
import SpontaneousStochasticity.Twoform.Flux

/-!
# Cutoffs on the whole space and the flux of a viscous field

`sections/14-forced.tex:47-50, 57`. The anchored stream grows at most like `|x|^{1/2}`, so the
cutoffs `χ_n = χ(·/(n+1))` make an error `O(n^{-1/2})` in the flux `(ν Id + k̂)∇u`, for one sample
and one `ν > 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 TopologicalSpace Filter Set
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal Topology

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- A ball of the sup norm is a bounded convex open domain. -/
theorem isOpenBoundedConvexDomain_ball (r : ℝ)
    : IsOpenBoundedConvexDomain (Metric.ball (0 : Vec d) r) :=
  ⟨Metric.isOpen_ball, ⟨max r 1, by positivity, fun x hx i ↦
    (norm_le_pi_norm x i).trans ((mem_ball_zero_iff.1 hx).le.trans (le_max_left _ _))⟩,
      convex_ball 0 r⟩

/-- Cutoffs `χ_n = χ(·/(n+1))`, with the weighted bound of their gradients. -/
theorem exists_cutoff_sequence (d : ℕ) :
    ∃ (χ : ℕ → Vec d → ℝ) (r : ℕ → ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) ∧ tsupport (χ n) ⊆ Metric.ball 0 (r n) ∧ ∀ x, 0 ≤ χ n x ∧
        χ n x ≤ 1) ∧
      (∀ x, ∀ᶠ n in atTop, χ n x = 1) ∧
      ∀ n x, Real.sqrt (1 + vecNorm x) * vecNorm (fun i ↦ fderiv ℝ (χ n) x (basisVec i)) ≤
        B * (Real.sqrt (n + 1))⁻¹ := by
  let φ : ContDiffBump (0 : Vec d) := ⟨1, 2, one_pos, one_lt_two⟩
  let D : Vec d → Vec d := fun y i ↦ fderiv ℝ φ y (basisVec i)
  have hDc : Continuous D := continuous_pi fun i ↦
    ((φ.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)).clm_apply continuous_const
  have hD0 (y : Vec d) (hy : y ∉ tsupport φ) : D y = 0 := by
    funext i
    simp only [D, fderiv_of_notMem_tsupport (𝕜 := ℝ) hy, zero_apply, Pi.zero_apply]
  have hvc : Continuous (vecNorm : Vec d → ℝ) := (PiLp.continuous_toLp 2 _).norm
  have hv0 : vecNorm (0 : Vec d) = 0 := by simp only [vecNorm, WithLp.toLp_zero, norm_zero]
  obtain ⟨B, hB⟩ := (HasCompactSupport.intro φ.hasCompactSupport.isCompact (f := fun y ↦
    Real.sqrt (1 + vecNorm y) * vecNorm (D y)) fun y hy ↦ by
      simp only [hD0 y hy, hv0, mul_zero]).exists_bound_of_continuous
      ((Real.continuous_sqrt.comp (continuous_const.add hvc)).mul (hvc.comp hDc))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hc (n : ℕ) : (0 : ℝ) < n + 1 := n.cast_add_one_pos
  refine ⟨fun n x ↦ φ (((n : ℝ) + 1)⁻¹ • x), fun n ↦ 2 * (n + 1) + 1, B, hB0, fun n ↦
    ⟨?_, ?_, fun x ↦
    ⟨φ.nonneg, φ.le_one⟩⟩, fun x ↦ ?_, fun n x ↦ ?_⟩
  · exact φ.contDiff.comp (contDiff_const_smul _)
  · refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (lt_add_one (2 * ((n : ℝ) + 1))))
    have h : ((n : ℝ) + 1)⁻¹ • x ∈ Metric.ball (0 : Vec d) 2 := φ.support_eq ▸ hx
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hc n).le,
      inv_mul_lt_iff₀ (hc n)] at h
    rw [mem_closedBall_zero_iff]
    linarith only [h]
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖x‖] with n hn
    refine φ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hc n).le]
    exact (inv_mul_le_iff₀ (hc n)).2 (by linarith only [hn])
  · set c : ℝ := (n : ℝ) + 1 with hcdef
    set y : Vec d := c⁻¹ • x with hy
    have hsm (a : ℝ) (z : Vec d) : vecNorm (a • z) = |a| * vecNorm z :=
      norm_smul a (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))
    have hx : x = c • y := by rw [hy, smul_inv_smul₀ (hc n).ne']
    have hg : (fun i ↦ fderiv ℝ (fun x ↦ φ (c⁻¹ • x)) x (basisVec i)) = c⁻¹ • D y := by
      funext i
      rw [fderiv_comp_smul (f := φ)]
      rfl
    have h1 : Real.sqrt (1 + vecNorm x) ≤ Real.sqrt c * Real.sqrt (1 + vecNorm y) := by
      rw [← Real.sqrt_mul (hc n).le, hx, hsm, abs_of_pos (hc n)]
      refine Real.sqrt_le_sqrt ?_
      have : (1 : ℝ) ≤ c := by rw [hcdef]; exact le_add_of_nonneg_left n.cast_nonneg
      linarith only [this]
    rw [hg, hsm, abs_of_pos (inv_pos.2 (hc n))]
    calc _ ≤ Real.sqrt c * Real.sqrt (1 + vecNorm y) * (c⁻¹ * vecNorm (D y)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (inv_pos.2 (hc n)).le (vecNorm_nonneg _))
      _ = (Real.sqrt c * c⁻¹) * (Real.sqrt (1 + vecNorm y) * vecNorm (D y)) := by ring
      _ ≤ (Real.sqrt c * c⁻¹) * B := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB y))
          (mul_nonneg (Real.sqrt_nonneg _) (inv_pos.2 (hc n)).le)
      _ = _ := by rw [mul_comm, ← div_eq_mul_inv, Real.sqrt_div_self]

/-- The flux of a viscous field against the gradient of the cutoffs. -/
theorem exists_flux_cutoff_bound {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : {v : ℝ // 0 < v}) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x p q : Vec d) (b : ℝ), Real.sqrt (1 + vecNorm x) * vecNorm q ≤ b →
      |vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) p) q| ≤ K * b * vecNorm p := by
  obtain ⟨C, hC, h⟩ := Modulus.anchoredStream_quantitative_bounds hγ
  obtain ⟨A, hA, hAw⟩ := j.property
  have hj := (h j A ⟨hA, hAw⟩).2.1
  refine ⟨ν.1 + C * A, add_nonneg ν.2.le (mul_nonneg hC.le hA), fun x p q b hb ↦ ?_⟩
  have h1 : 1 ≤ Real.sqrt (1 + vecNorm x) :=
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (vecNorm_nonneg x))
  rw [Twoform.twoform_matVecMul_viscous, vecDot_add_left, vecDot_smul_left]
  have h2 := abs_vecDot_le_vecNorm_mul_vecNorm p q
  have h3 := (abs_vecDot_le_vecNorm_mul_vecNorm (matVecMul (anchoredStream hγ j x) p) q).trans
    (mul_le_mul_of_nonneg_right ((vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hj x) (vecNorm_nonneg p))) (vecNorm_nonneg q))
  have hpq : 0 ≤ vecNorm p * vecNorm q := mul_nonneg (vecNorm_nonneg p) (vecNorm_nonneg q)
  calc _ ≤ ν.1 * |vecDot p q| + |vecDot (matVecMul (anchoredStream hγ j x) p) q| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_pos ν.2]
    _ ≤ ν.1 * (Real.sqrt (1 + vecNorm x) * (vecNorm p * vecNorm q)) +
          C * A * Real.sqrt (1 + vecNorm x) * vecNorm p * vecNorm q :=
        add_le_add (mul_le_mul_of_nonneg_left (h2.trans (le_mul_of_one_le_left hpq h1)) ν.2.le) h3
    _ = (ν.1 + C * A) * (Real.sqrt (1 + vecNorm x) * vecNorm q) * vecNorm p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
        (add_nonneg ν.2.le (mul_nonneg hC.le hA))) (vecNorm_nonneg p)

/-- Removing the cutoffs from an integral. -/
theorem tendsto_integral_cutoff_mul {χ : ℕ → Vec d → ℝ} (hc : ∀ n, Continuous (χ n))
    (h01 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) (h1 : ∀ x, ∀ᶠ n in atTop, χ n x = 1) {G : Vec d → ℝ}
    (hG : Integrable G) : Tendsto (fun n ↦ ∫ x, χ n x * G x) atTop (𝓝 (∫ x, G x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖G x‖)
    (fun n ↦ (hc n).aestronglyMeasurable.mul hG.aestronglyMeasurable) hG.norm (fun n ↦
      .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ tendsto_const_nhds.congr' ((h1 x).mono fun n hn ↦ by
      dsimp only; rw [hn, one_mul]))
  rw [norm_mul, Real.norm_of_nonneg (h01 n x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h01 n x).2

end ScalarMultifractal.Forced
