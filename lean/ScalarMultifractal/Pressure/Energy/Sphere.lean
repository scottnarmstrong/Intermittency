module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.sphereProb
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Frozen.isEnergyMeasure_properties
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Pressure.Energy.Average

/-!
# The annealed energy averaged over the directions

For a random direction `ξ`, uniform on the sphere and independent of the shells, the average `E_N(q)` of `ξ·𝕐_Q ξ` over
the cells of `A_*` is measurable jointly in the direction and the shells and has finite mean. By Fubini's theorem its
mean, in either order of integration, is the dissipation moment `𝒟_q(N)` of *The intermittent field* (Theorem 3.6(a)
of *The multifractal structure*, `sections/06-pressure.tex:140-141`).
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Cells
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Energy

variable {d : ℕ}

/-- A point of the sphere is a unit vector. -/
theorem vecNorm_ofLp_sphere (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    vecNorm (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d))) = 1 := by
  simp [vecNorm]

/-- The quadratic form is jointly continuous in the matrix and the vector. -/
private theorem continuous_quad :
    Continuous fun x : Mat d × Vec d ↦ vecDot x.2 (matVecMul x.1 x.2) := by
  unfold vecDot matVecMul
  fun_prop

/-- The powers of a quadratic form are integrable on the sphere, at every order `q > 0`. -/
theorem integrable_quad_rpow_sphere (hd : 0 < d) (A : Mat d) {q : ℝ} (hq : 0 < q) :
    Integrable (fun e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      vecDot (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))
        (matVecMul A (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))) ^ q) (sphereProb d) := by
  have := Dimension.isProbabilityMeasure_sphereProb hd
  have h1 : Continuous fun e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have h2 := (continuous_quad.comp (continuous_const.prodMk h1 : Continuous fun e ↦ (A, _))).rpow_const
    fun _ ↦ Or.inr hq.le
  exact h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The average over the sphere of the average over the cells, for one realization with nonnegative values. -/
private theorem lintegral_sphere_cellDensityAvg (hd : 0 < d) (A : VectorMeasure (Vec d) (Mat d))
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {q : ℝ} (hq : 0 < q) (N : ℤ) (h : -N ≤ -2) :
    ∫⁻ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, cellDensityAvg (fun Q ↦ ENNReal.ofReal
        (vecDot (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))
          (matVecMul (A Q) (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))))) q hq 0 (-2) (-N) h ∂sphereProb d =
      ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
        ∫ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, vecDot (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))
          (matVecMul (((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal)⁻¹ •
            A (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)))
            (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))) ^ q ∂sphereProb d) := by
  have hs (v : ℝ) (B : Mat d) (ξ : Vec d) :
      vecDot ξ (matVecMul (v • B) ξ) = v * vecDot ξ (matVecMul B ξ) := by
    simp only [vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h0 (y : Fin d → ℤ) (ξ : Vec d) : 0 ≤ vecDot ξ (matVecMul
      (((volume (cube (latticePt (-N) y) (-N))).toReal)⁻¹ • A (cube (latticePt (-N) y) (-N))) ξ) := by
    rw [hs]
    have h1 := (hA _ (measurableSet_cube (latticePt (-N) y) (-N))).dotProduct_mulVec_nonneg ξ
    rw [star_trivial] at h1
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) h1
  rw [ofReal_cellAvg_cellIndex h (g := fun y ↦ ∫ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    vecDot (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))
      (matVecMul (((volume (cube (latticePt (-N) y) (-N))).toReal)⁻¹ • A (cube (latticePt (-N) y) (-N)))
        (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))) ^ q ∂sphereProb d)
    fun y ↦ integral_nonneg fun e ↦ Real.rpow_nonneg (h0 y _) _]
  simp only [cellDensityAvg, sum_cubeCells, TwoLevel.latticePt_zero, zero_add]
  have hint (y : Fin d → ℤ) := integrable_quad_rpow_sphere hd
    (((volume (cube (latticePt (-N) y) (-N))).toReal)⁻¹ • A (cube (latticePt (-N) y) (-N))) hq
  have hcell (y : Fin d → ℤ) (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (ENNReal.ofReal (vecDot (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))
        (matVecMul (A (cube (latticePt (-N) y) (-N))) (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d))))) /
          volume (cube (latticePt (-N) y) (-N))) ^ q =
      ENNReal.ofReal (vecDot (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))
        (matVecMul (((volume (cube (latticePt (-N) y) (-N))).toReal)⁻¹ • A (cube (latticePt (-N) y) (-N)))
          (WithLp.ofLp (e : EuclideanSpace ℝ (Fin d)))) ^ q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (h0 y _) hq.le, hs]
    exact congrArg (· ^ q) (energyCellMass_div_volume ⟨_, vecNorm_ofLp_sphere e⟩ A _ _)
  simp only [hcell]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const'' _ (Finset.aemeasurable_fun_sum _ fun y _ ↦ (hint y).1.aemeasurable.ennreal_ofReal),
    lintegral_finsetSum' _ fun y _ ↦ (hint y).1.aemeasurable.ennreal_ofReal]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦
    (ofReal_integral_eq_lintegral_ofReal (hint y) (ae_of_all _ fun e ↦ Real.rpow_nonneg (h0 y _) _)).symm

/-- **The annealed energy averaged over the directions.** For `N ≥ 2` and every order `q > 0`, the average `E_N(q)` in
the direction `ξ` is measurable jointly in `ξ` and the shells and has finite mean for `σ ⊗ ℙ`; the integrals over the
sphere are finite for every cell; and both iterated integrals are equal to `𝒟_q(N)`. -/
theorem exists_sphere_energy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (q : ℝ) (hq : 0 < q) (N : ℤ) (hN : 2 ≤ N),
        let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℤ → ShellField d) → ℝ≥0∞ := fun x ↦
          cellDensityAvg (fun Q ↦ ENNReal.ofReal (vecDot (WithLp.ofLp (x.1 : EuclideanSpace ℝ (Fin d)))
            (matVecMul (μ x.2 Q) (WithLp.ofLp (x.1 : EuclideanSpace ℝ (Fin d)))))) q hq 0 (-2) (-N) (by omega)
        AEMeasurable F ((sphereProb d).prod M.P.toMeasure) ∧
        ∫⁻ x, F x ∂(sphereProb d).prod M.P.toMeasure < ⊤ ∧
        (∀ᵐ ω ∂M.P.toMeasure, ∀ Q ∈ cubeCells (d := d) 0 (-2) (-N) (by omega),
          Integrable (fun e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            let ξ := WithLp.ofLp (e : EuclideanSpace ℝ (Fin d))
            vecDot ξ (matVecMul ((volume Q).toReal⁻¹ • μ ω Q) ξ) ^ q) (sphereProb d)) ∧
        ∫⁻ e, ∫⁻ ω, F (e, ω) ∂M.P.toMeasure ∂sphereProb d = dissipationMoment M μ q N hN ∧
        ∫⁻ ω, ∫⁻ e, F (e, ω) ∂sphereProb d ∂M.P.toMeasure = dissipationMoment M μ q N hN := by
  have hd0 : 0 < d := by omega
  have := Dimension.isProbabilityMeasure_sphereProb hd0
  obtain ⟨γ1, h1, H1⟩ := exists_lintegral_cellDensityAvg_le d hd cstar hcstar
  obtain ⟨_, γ2, -, h2, H2⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot μ hμ q hq N hN ↦ ?_⟩
  intro F
  obtain ⟨B, hB, HB⟩ := H1 γ hγ (hle.trans (min_le_left _ _)) q hq
  have hpos := (H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ).1
  have hFm : Measurable F := by
    refine Measurable.div_const (Finset.measurable_fun_sum _ fun Q hQ ↦ ?_) _
    have hQm : MeasurableSet Q := by
      obtain ⟨y, -, rfl⟩ := mem_cubeCells.1 hQ
      exact measurableSet_cube _ _
    have h3 : Measurable fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℤ → ShellField d) ↦
        ((μ x.2 Q, WithLp.ofLp (x.1 : EuclideanSpace ℝ (Fin d))) : Mat d × Vec d) :=
      ((hμ.2.1 Q hQm).comp measurable_snd).prodMk
        (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).measurable.comp measurable_fst)
    exact ((continuous_quad.measurable.comp h3).ennreal_ofReal.div_const _).pow_const _
  have hiter : ∫⁻ ω, ∫⁻ e, F (e, ω) ∂sphereProb d ∂M.P.toMeasure = dissipationMoment M μ q N hN := by
    refine lintegral_congr_ae (hpos.mono fun ω hω ↦ ?_)
    exact lintegral_sphere_cellDensityAvg hd0 (μ ω) hω hq N (by omega)
  refine ⟨hFm.aemeasurable, ?_, ae_of_all _ fun ω Q _ ↦ integrable_quad_rpow_sphere hd0 _ hq, ?_, hiter⟩
  · rw [lintegral_prod _ hFm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun e ↦
      (HB M hM hrot μ hμ (some ⟨_, vecNorm_ofLp_sphere e⟩) (-N) (by omega)).2) ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB
  · rw [← hiter]
    exact lintegral_lintegral_swap hFm.aemeasurable

end ScalarMultifractal.Pressure.Energy
