module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ModelProjection
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Potential
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # A lower bound for the energy of the potential part

Let `u x i`, `x ∈ ℝ^d`, be the translates of the coordinates of a vector field `F` in `L²`, and let
`s = ∑_i ∫ ∂_iζ(y) u y i dy` be its mollified divergence, up to sign. The field with the coordinates
`G_i = ∫ ∂_iζ(t) s(-t) dt` is a horizontal gradient, and by stationarity `⟪F, G⟫ = ‖s‖²` and
`‖G‖² ≤ (∑_i ‖∂_iζ‖_{L¹}²) ‖s‖²`. So `‖s‖² ≤ (∑_i ‖∂_iζ‖_{L¹}²) ‖P F‖²`. -/

public section

open MeasureTheory Homogenization Algsuperdiff.Probability.Stationary
open scoped RealInnerProductSpace ContDiff Convolution

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [AddAction (Vec d) Ω]
  [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ]

/-- The sum of the squares of the `L¹` norms of the first derivatives. -/
@[expose] noncomputable def derivMass (ζ : Vec d → ℝ) : ℝ := ∑ i, (∫ t, |coordDeriv i ζ t|) ^ 2

private theorem integrable_deriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (i : Fin d) {v : Vec d → E}
    (hv : Continuous v) : Integrable fun y ↦ coordDeriv i ζ y • v y :=
  ((contDiff_coordDeriv hζ i).continuous.smul hv).integrable_of_hasCompactSupport
    (hasCompactSupport_coordDeriv hc i).smul_right

/-- The lower bound for the potential part of a field `F` in terms of its mollified divergence. -/
theorem norm_sq_mollifiedDivergence_le {u : Vec d → Fin d → ScalarL2 μ}
    (hu : ∀ i, Continuous fun x ↦ u x i)
    (hshift : ∀ x y i, koopman (μ := μ) x (u y i) = u (y + x) i)
    {F : VectorL2 d μ} (hF : ∀ i, vectorL2Coord (μ := μ) i F = u 0 i)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) :
    ‖∑ i, ∫ y, coordDeriv i ζ y • u y i‖ ^ 2 ≤
      derivMass ζ * ‖stationaryPotentialProjection (μ := μ) F‖ ^ 2 := by
  let w (t : Vec d) : ScalarL2 μ := ∑ i, ∫ y, coordDeriv i ζ y • u (y + t) i
  have hint (t : Vec d) (i : Fin d) : Integrable fun y ↦ coordDeriv i ζ y • u (y + t) i :=
    integrable_deriv_smul hζ hc i ((hu i).comp (continuous_id.add continuous_const))
  have hnorm (x : Vec d) (i : Fin d) : ‖u x i‖ = ‖u 0 i‖ := by
    rw [← zero_add x, ← hshift, LinearIsometry.norm_map]
  have hw : Continuous w := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_of_dominated
      (bound := fun y ↦ |coordDeriv i ζ y| * ‖u 0 i‖) (fun t ↦ (hint t i).aestronglyMeasurable)
      (fun t ↦ ae_of_all _ fun y ↦ ?_) ?_ (ae_of_all _ fun y ↦ ?_)
    · rw [norm_smul, hnorm, Real.norm_eq_abs]
    · exact ((contDiff_coordDeriv hζ i).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_coordDeriv hc i)).abs.mul_const _
    · exact ((hu i).comp (continuous_const.add continuous_id)).const_smul (coordDeriv i ζ y)
  have hkw (x t : Vec d) : koopman (μ := μ) x (w t) = w (t + x) := by
    simp only [w, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine ((koopman (E := ℝ) (μ := μ) x).toContinuousLinearMap.integral_comp_comm
      (hint t i)).symm.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    change koopman (μ := μ) x (coordDeriv i ζ y • u (y + t) i) = _
    rw [map_smul, hshift, add_assoc]
  have hwneg : Continuous fun t ↦ w (0 - t) := hw.comp (continuous_const.sub continuous_id)
  -- the potential and its gradient
  let Φ : ScalarL2 μ := ∫ t, ζ t • w (0 - t)
  obtain ⟨G, hG⟩ := exists_vectorL2Coord_eq fun i ↦ ∫ t, coordDeriv i ζ t • w (0 - t)
  have hkΦ (x : Vec d) : koopman (μ := μ) x Φ = (ζ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] w) x := by
    refine ((koopman (E := ℝ) (μ := μ) x).toContinuousLinearMap.integral_comp_comm
      ((hζ.continuous.smul hwneg).integrable_of_hasCompactSupport hc.smul_right)).symm.trans
      (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    change koopman (μ := μ) x (ζ t • w (0 - t)) = ζ t • w (x - t)
    rw [map_smul, hkw, sub_add_eq_add_sub, zero_add]
  have hGmem : G ∈ horizontalGradientRange (μ := μ) (d := d) := by
    refine ⟨Φ, fun i ↦ ?_⟩
    rw [hG]
    simp only [hkΦ]
    have h1 := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hζ.of_le (by simp)) (hw.locallyIntegrable (μ := volume)) ((0 : ℝ) • (Pi.single i 1 : Vec d))
    have h2 : HasDerivAt (fun t : ℝ ↦ t • (Pi.single i 1 : Vec d)) (Pi.single i 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Vec d)
    have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
    refine h3.congr_deriv ?_
    have hex := (hc.fderiv ℝ).convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ScalarL2 μ →L[ℝ] ScalarL2 μ).precompL (Vec d))
      (hζ.continuous_fderiv (by simp)) (hw.locallyIntegrable (μ := volume))
      ((0 : ℝ) • (Pi.single i 1 : Vec d))
    rw [convolution, ContinuousLinearMap.integral_apply hex, zero_smul]
    rfl
  have hinner : ⟪F, G⟫ = ‖w 0‖ ^ 2 := by
    rw [inner_eq_sum_vectorL2Coord, ← real_inner_self_eq_norm_sq]
    nth_rw 1 [show w 0 = ∑ i, ∫ y, coordDeriv i ζ y • u (y + 0) i from rfl]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hF, hG, ← integral_inner (integrable_deriv_smul hζ hc i hwneg), real_inner_comm,
      ← integral_inner (hint 0 i)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (u (t + 0) i),
      ← (koopman (E := ℝ) (μ := μ) t).inner_map_map (u 0 i), hshift, hkw, sub_add_cancel, zero_add,
      add_zero]
  have hGnorm : ‖G‖ ^ 2 ≤ derivMass ζ * ‖w 0‖ ^ 2 := by
    rw [norm_sq_eq_sum_vectorL2Coord, derivMass, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hG, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le
      (((contDiff_coordDeriv hζ i).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_coordDeriv hc i)).abs.mul_const _) (ae_of_all _ fun t ↦ ?_)
    have h := hkw t (0 - t)
    rw [sub_add_cancel] at h
    rw [norm_smul, Real.norm_eq_abs, ← h, LinearIsometry.norm_map]
  have hmain := inner_le_norm_projection (F := F) hGmem
  rw [hinner] at hmain
  have hw0 : w 0 = ∑ i, ∫ y, coordDeriv i ζ y • u y i := by simp only [w, add_zero]
  rw [← hw0]
  rcases (norm_nonneg (w 0)).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (sq_nonneg _)
  · have h1 : (‖w 0‖ ^ 2) ^ 2 ≤
        (derivMass ζ * ‖stationaryPotentialProjection (μ := μ) F‖ ^ 2) * ‖w 0‖ ^ 2 := by
      refine (pow_le_pow_left₀ (sq_nonneg _) hmain 2).trans ?_
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left hGnorm (sq_nonneg _)).trans_eq (by ring)
    rw [sq (‖w 0‖ ^ 2)] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)

end QuenchedIntermittency.ShellGrowth
