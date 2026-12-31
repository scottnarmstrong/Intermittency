module

public import IntermittentField.Frozen.Defs.inviscidIncrement
public import ScalarMultifractal.Increments.Tonelli
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Dimension.Kernel
import IntermittentField.Exponents.Projections.Face
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Mean increments over Euclidean balls

`sections/06-pressure.tex:104-107`. The mean `J̃_p(r; ξ)` over the Euclidean ball `B_r`, in the displacement form of
the statement, is comparable with the mean increments over the cubes of displacements of the two triadic scales around
`r`, since `B_r` lies between these cubes.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Increments

variable {d : ℕ}

/-- `⨍_{z ∈ B_r} ⨍_{x ∈ A_*} |u(x+z) - u(x)|^p`, with `B_r` the open Euclidean ball. -/
@[expose] noncomputable def ballMean (u : Vec d → ℝ) (p r : ℝ) : ℝ≥0∞ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ *
    ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, (volume (cube (0 : Vec d) (-2)))⁻¹ * incAt u p (WithLp.ofLp z)

/-- The sample `inviscidIncrement`, in `[0,∞]`. -/
private theorem ofReal_inviscidIncrement (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((3 : ℝ) ^ (-4 : ℤ))) (ω : ℤ → ShellField d) :
    haveI : NeZero d := ⟨by omega⟩
    ENNReal.ofReal (inviscidIncrement hd p hp e z ω) =
      (volume (cube (0 : Vec d) (-2)))⁻¹ * incAt (inviscidSolution 0 (WithLp.ofLp e.1) ω) p (WithLp.ofLp z.1) := by
  have : NeZero d := ⟨by omega⟩
  have hu := continuous_inviscidSolution 0 (WithLp.ofLp e.1) ω
  have h0 : volume (cube (0 : Vec d) (-2)) ≠ 0 := (volume_cube_pos _ _).ne'
  have htop : volume (cube (0 : Vec d) (-2)) ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have hc : Continuous fun x ↦ |inviscidSolution 0 (WithLp.ofLp e.1) ω (x + WithLp.ofLp z.1) -
      inviscidSolution 0 (WithLp.ofLp e.1) ω x| ^ p :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ .inr hp.le
  rw [inviscidIncrement, volumeAverage, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_cube hc) (.of_forall fun _ ↦ by positivity), incAt]
  congr 1
  exact lintegral_congr fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le).symm

/-- The average of the statement is `ballMean`. -/
theorem lintegral_inviscidIncrement_eq (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {r : ℝ} (hr : r ≤ (3 : ℝ) ^ (-4 : ℤ)) (ω : ℤ → ShellField d) :
    haveI : NeZero d := ⟨by omega⟩
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ *
      ∫⁻ z : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ENNReal.ofReal
        (inviscidIncrement hd p hp e ⟨z.1, Metric.mem_closedBall.mpr ((Metric.mem_ball.mp z.2).le.trans hr)⟩ ω)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val) =
      ballMean (inviscidSolution 0 (WithLp.ofLp e.1) ω) p r := by
  have : NeZero d := ⟨by omega⟩
  simp only [ofReal_inviscidIncrement hd hp]
  rw [ballMean, lintegral_subtype_comap measurableSet_ball fun z : EuclideanSpace ℝ (Fin d) ↦
    (volume (cube (0 : Vec d) (-2)))⁻¹ * incAt (inviscidSolution 0 (WithLp.ofLp e.1) ω) p (WithLp.ofLp z)]

/-- The ball in the coordinates of `Vec d`. -/
private theorem ballMean_eq (u : Vec d → ℝ) (p r : ℝ) :
    ballMean u p r = (volume {z : Vec d | Book.Ch02.vecNorm z < r})⁻¹ *
      ((volume (cube (0 : Vec d) (-2)))⁻¹ * ∫⁻ z in {z : Vec d | Book.Ch02.vecNorm z < r}, incAt u p z) := by
  have hemb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have hpre : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹' {z : Vec d | Book.Ch02.vecNorm z < r} := by
    ext z
    rw [mem_ball_zero_iff]
    rfl
  have hv := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage_emb hemb {z : Vec d | Book.Ch02.vecNorm z < r}
  have hi := (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb hemb (incAt u p)
    {z : Vec d | Book.Ch02.vecNorm z < r}
  rw [ballMean, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (volume_cube_pos _ _).ne'), hpre]
  exact congrArg₂ (fun a b ↦ a⁻¹ * ((volume (cube (0 : Vec d) (-2)))⁻¹ * b)) hv hi

/-- **Balls and cubes of displacements**: on the triadic shell `3^{-N-1} ≤ r < 3^{-N}` the means over `B_r` and over the
cubes of the scales `-N + 1` and `-N - j` are comparable, with constants which depend only on `d`. -/
theorem exists_ballMean_shell (d : ℕ) : ∃ (K : ℝ≥0∞) (j : ℕ), K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ (u : Vec d → ℝ) (p : ℝ) (N : ℕ) (r : ℝ),
    (3 : ℝ) ^ (-(N : ℤ) - 1) ≤ r → r < (3 : ℝ) ^ (-(N : ℤ)) →
      ballMean u p r ≤ K * incMean u p (-(N : ℤ) + 1) ∧ incMean u p (-(N : ℤ) - j) ≤ K * ballMean u p r := by
  set A := volume (cube (0 : Vec d) (-2)) with hA
  have hA0 : A ≠ 0 := (volume_cube_pos _ _).ne'
  have hAt : A ≠ ⊤ := (volume_cube_lt_top _ _).ne
  set R : ℝ≥0∞ := (3 ^ d) ^ (d + 2) with hR
  have hR0 : R ≠ 0 := by positivity
  have hRt : R ≠ ⊤ := by finiteness
  have hA' : A⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hAt
  have hAt' : A⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hA0
  refine ⟨R * (A⁻¹ + A), d + 1, mul_ne_zero hR0 (by simp [hA0]), by finiteness, fun u p N r h1 h2 ↦ ?_⟩
  set E : Set (Vec d) := {z | Book.Ch02.vecNorm z < r}
  set t : ℤ := -(N : ℤ) - (d + 1 : ℕ) with ht
  have hN : (0 : ℝ) < 3 ^ (-(N : ℤ)) := by positivity
  have e1 : (3 : ℝ) ^ (-(N : ℤ) - 1) = 3 ^ (-(N : ℤ)) / 3 := zpow_sub_one₀ (by norm_num) _
  have hsub : E ⊆ cube 0 (-(N : ℤ) + 1) := fun z hz ↦ by
    rw [Dimension.cube_eq_ball, mem_ball_zero_iff, zpow_add_one₀ (by norm_num)]
    have := (Dimension.norm_le_vecNorm z).trans_lt hz
    linarith
  have hsup : cube 0 t ⊆ E := fun z hz ↦ by
    rw [Dimension.cube_eq_ball, mem_ball_zero_iff] at hz
    have hd : Real.sqrt d ≤ 3 ^ d := by
      have h3 : (d : ℝ) ≤ 3 ^ d := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
      have h4 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have e2 : (3 : ℝ) ^ d * 3 ^ t = 3 ^ (-(N : ℤ) - 1) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ht]; congr 1; push_cast; ring
    have e3 : Real.sqrt d * ‖z‖ ≤ 3 ^ d * (3 ^ t / 2) := mul_le_mul hd hz.le (norm_nonneg _) (by positivity)
    have e4 : (0 : ℝ) < 3 ^ (-(N : ℤ) - 1) := by positivity
    have e5 := Dimension.vecNorm_le_sqrt_mul_norm z
    exact lt_of_lt_of_le (by linarith) h1
  have hvol : volume (cube (0 : Vec d) (-(N : ℤ) + 1)) = R * volume (cube (0 : Vec d) t) := by
    rw [hR, ← volume_cube_add]; congr 2; rw [ht]; push_cast; ring
  have hinv : (volume (cube (0 : Vec d) t))⁻¹ = R * (volume (cube (0 : Vec d) (-(N : ℤ) + 1)))⁻¹ := by
    rw [hvol, ENNReal.mul_inv (.inl hR0) (.inl hRt), ← mul_assoc, ENNReal.mul_inv_cancel hR0 hRt, one_mul]
  rw [ballMean_eq]
  constructor
  · calc _ ≤ (volume (cube (0 : Vec d) t))⁻¹ * (A⁻¹ * ∫⁻ z in cube 0 (-(N : ℤ) + 1), incAt u p z) :=
          mul_le_mul' (ENNReal.inv_le_inv.2 (measure_mono hsup)) (mul_le_mul' le_rfl (lintegral_mono_set hsub))
      _ = R * A⁻¹ * incMean u p (-(N : ℤ) + 1) := by rw [hinv, incMean]; ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl le_self_add) le_rfl
  · calc incMean u p t ≤ R * (volume E)⁻¹ * ∫⁻ z in E, incAt u p z := by
          rw [incMean, hinv]
          exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 (measure_mono hsub))) (lintegral_mono_set hsup)
      _ = R * A * ((volume E)⁻¹ * (A⁻¹ * ∫⁻ z in E, incAt u p z)) := by
          rw [show R * A * ((volume E)⁻¹ * (A⁻¹ * ∫⁻ z in E, incAt u p z)) =
            R * (A * A⁻¹) * (volume E)⁻¹ * ∫⁻ z in E, incAt u p z by ring, ENNReal.mul_inv_cancel hA0 hAt, mul_one]
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl le_add_self) le_rfl

end ScalarMultifractal.Increments
