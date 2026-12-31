module

public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import MatrixChaos.Common.Direction.EnergyDir
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import QuenchedIntermittency.Zero.Limits.Matrix
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
import ScalarMultifractal.Frozen.traceMeasure_apply

/-! # Directions of a matrix measure (Lemma 5.2)

Source: `sections/05-dimension.tex:23-29`. For a matrix measure `A` with positive semidefinite values,
`τ = tr A` and `A^e = e·Ae`, one has `A^e ≤ τ` for every unit `e`, and `τ ≤ ∑ᵢ A^{bᵢ}` for every
orthonormal basis `b`. These two bounds give the lemma for any locally finite `τ`
(`localDim_of_directions`), hence for one finite matrix measure (`matrixMeasure_localDim_finite`), and
for a Radon matrix measure in the proof of `matrixMeasure_localDim`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos QuenchedIntermittency

namespace ScalarMultifractal.Dimension.Measures

variable {d : ℕ}

/-- `A^e ≤ tr A` for a unit vector `e`. -/
theorem slopeEnergyMeasure_le_traceMeasure {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {e : Vec d} (he : Book.Ch02.vecNorm e = 1) :
    slopeEnergyMeasure e A ≤ traceMeasure A hA := by
  refine Measure.le_iff.2 fun E hE ↦ ?_
  rw [slopeEnergyMeasure_apply hA e hE, traceMeasure_apply hA hE]
  exact ENNReal.ofReal_le_ofReal (Zero.qizero_quad_bounds (hA E hE) he).2

/-- `μ_ξ ≤ τ` for unit `ξ`. -/
theorem energyMeasureOf_le_traceMeasure (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) :
    energyMeasureOf s A hA ≤ traceMeasure A hA := by
  cases s with
  | none => exact le_rfl
  | some ξ => exact slopeEnergyMeasure_le_traceMeasure hA ξ.2

/-- `tr A = ∑ᵢ A^{bᵢ}` for an orthonormal basis `b`. -/
theorem traceMeasure_eq_sum_slopeEnergyMeasure {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    traceMeasure A hA = Measure.sum fun i ↦ slopeEnergyMeasure (WithLp.ofLp (b i)) A := by
  ext E hE
  have hb (i j : Fin d) : WithLp.ofLp (b i) ⬝ᵥ WithLp.ofLp (b j) = if i = j then 1 else 0 := by
    rw [← b.inner_eq_ite i j, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
  have hnn (i : Fin d) : 0 ≤ WithLp.ofLp (b i) ⬝ᵥ (A E).mulVec (WithLp.ofLp (b i)) := by
    simpa only [star_trivial] using (hA E hE).dotProduct_mulVec_nonneg (WithLp.ofLp (b i))
  rw [traceMeasure_apply hA hE, Measure.sum_apply _ hE, tsum_fintype,
    ← Direction.sum_direction_quadratic_eq_trace (A E) _ hb,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i]
  exact Finset.sum_congr rfl fun i _ ↦ (slopeEnergyMeasure_apply hA _ hE).symm

/-- Lemma 5.2 for a locally finite measure `τ` and directional measures `M e` with `M e ≤ τ` for
unit `e` and `τ ≤ ∑ᵢ M (bᵢ)` for orthonormal bases `b`. The null set of the first assertion depends
on `e`, so `G` can be the whole space. -/
theorem localDim_of_directions {τ : Measure (Vec d)} [IsLocallyFiniteMeasure τ]
    {M : Vec d → Measure (Vec d)} (hle : ∀ e, Book.Ch02.vecNorm e = 1 → M e ≤ τ)
    (hsum : ∀ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      τ ≤ Measure.sum fun i ↦ M (WithLp.ofLp (b i))) :
    (∃ G : Set (Vec d), MeasurableSet G ∧ τ Gᶜ = 0 ∧
      ∀ e : Vec d, Book.Ch02.vecNorm e = 1 → ∀ᵐ x ∂M e, x ∈ G →
        lowerLocalDim (M e) x = lowerLocalDim τ x ∧ upperLocalDim (M e) x = upperLocalDim τ x) ∧
    ∀ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (D₀ : ℝ),
      (∀ i, Book.Ch02.vecNorm (WithLp.ofLp (b i)) = 1) →
      (∀ i, IsExactDimensional (M (WithLp.ofLp (b i))) D₀) →
      IsExactDimensional τ D₀ ∧
        ∀ e : Vec d, Book.Ch02.vecNorm e = 1 → IsExactDimensional (M e) D₀ := by
  refine ⟨⟨Set.univ, .univ, by simp, fun e he ↦
    (ae_localDim_eq_of_le (hle e he)).mono fun _ hx _ ↦ hx⟩, fun b D₀ hb hD ↦ ?_⟩
  have hτ := isExactDimensional_of_le_sum (fun i ↦ hle _ (hb i)) (hsum b) hD
  exact ⟨hτ, fun e he ↦ isExactDimensional_of_le (hle e he) hτ⟩

/-- The proof of Lemma 5.2 (`05-dimension.tex:23–25`) for one finite matrix measure `A` with positive
semidefinite values, `τ = tr A`, `A^e = e·Ae`: there is a Borel set `G` of full `τ`-measure such that, for
every unit `e`, the lower and the upper local dimensions of `A^e` and of `τ` coincide at `A^e`-almost every
point of `G`; and if for an orthonormal basis `(e_i)` each `A^{e_i}` is exact dimensional of dimension `D₀`,
then so are `τ` and every `A^e`. -/
theorem matrixMeasure_localDim_finite (d : ℕ) (A : VectorMeasure (Vec d) (Mat d))
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) :
    (∃ G : Set (Vec d), MeasurableSet G ∧ traceMeasure A hA Gᶜ = 0 ∧
      ∀ (e : Vec d) (_he : Book.Ch02.vecNorm e = 1), ∀ᵐ x ∂slopeEnergyMeasure e A, x ∈ G →
        lowerLocalDim (slopeEnergyMeasure e A) x = lowerLocalDim (traceMeasure A hA) x ∧
        upperLocalDim (slopeEnergyMeasure e A) x = upperLocalDim (traceMeasure A hA) x) ∧
    ∀ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (D₀ : ℝ)
      (_hb : ∀ i, Book.Ch02.vecNorm (WithLp.ofLp (b i)) = 1),
      (∀ i, IsExactDimensional (slopeEnergyMeasure (WithLp.ofLp (b i)) A) D₀) →
      IsExactDimensional (traceMeasure A hA) D₀ ∧
        ∀ (e : Vec d) (_he : Book.Ch02.vecNorm e = 1), IsExactDimensional (slopeEnergyMeasure e A) D₀ :=
  localDim_of_directions (M := fun e ↦ slopeEnergyMeasure e A)
    (fun _ he ↦ slopeEnergyMeasure_le_traceMeasure hA he)
    fun b ↦ (traceMeasure_eq_sum_slopeEnergyMeasure hA b).le

end ScalarMultifractal.Dimension.Measures
