module

public import AnomalousScaling.Exports.MatrixOperatorNormP3
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Prelim.Defs.Response
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Prelim.Pullback.Field

/-! # Change of constant skew matrix and comparator

Lemma 10.4, `sections/10-bounded.tex:11–16`.
The hypotheses give uniform ellipticity on the cube, so the AZ response estimate applies
with the identity rotation.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- Lemma 10.4 (change of constant and comparator, `10-bounded.tex:11–16`), deterministic. For a cube `P = x + □_l`, a
field `𝐛` that is a.e. measurable for volume restricted to `P`, whose symmetric part is `ν I` (`ν > 0`) on `P` and
whose values are bounded on `P`, a constant skew matrix `H` and `σ, σ' > 0`:
`𝔍(P; 𝐛 + H, σ')^{1/2} ≤ (σ/σ')^{1/2} (𝔍(P; 𝐛, σ)^{1/2} + (|H|/σ + |σ'/σ − 1|)(1 + 𝔍(P; 𝐛, σ))^{1/2})`,
with `𝔍` AZ's `coarseJ` and `|H|` the operator norm. -/
theorem coarseJ_add_const_skew_le (d : ℕ) (hd : 2 ≤ d) (x : Vec d) (l : ℤ) (b : Vec d → Mat d)
    (hb : AEMeasurable b (volume.restrict (cube x l))) (ν : ℝ) (hν : 0 < ν)
    (hsym : ∀ z ∈ cube x l, b z + (b z).transpose = (2 * ν) • (1 : Mat d))
    (hbdd : ∃ K : ℝ, ∀ z ∈ cube x l, Book.Ch02.matrixOperatorNorm (b z) ≤ K)
    (H : Mat d) (hH : H.transpose = -H) (σ σ' : ℝ) (hσ : 0 < σ) (hσ' : 0 < σ') :
    Real.sqrt (coarseJ (cube x l) (fun z ↦ b z + H) σ') ≤
      Real.sqrt (σ / σ') * (Real.sqrt (coarseJ (cube x l) b σ) +
        (Book.Ch02.matrixOperatorNorm H / σ + |σ' / σ - 1|) *
          Real.sqrt (1 + coarseJ (cube x l) b σ)) := by
  -- The AZ estimate also applies in dimensions below the range.
  have _ := hd
  obtain ⟨K, hK⟩ := hbdd
  have hmem : ∀ᵐ z ∂volume.restrict (cube x l), z ∈ cube x l :=
    ae_restrict_mem (measurableSet_cube x l)
  have hell : IsUniformlyElliptic (cube x l) b := by
    refine ⟨fun i j ↦ ?_, ν, hν, hmem.mono fun z hz v ↦ ?_⟩
    · have hentry : Measurable (fun A : Mat d ↦ A i j) :=
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      exact memLp_top_of_bound (hentry.comp_aemeasurable hb).aestronglyMeasurable K
        (hmem.mono fun z hz ↦
          (Book.Ch02.abs_entry_le_matrixOperatorNorm (b z) i j).trans (hK z hz))
    · exact (vecDot_matVecMul_of_add_swap
        (fun i j ↦ congrArg (fun A : Mat d ↦ A i j) (hsym z hz)) v).ge
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hellRot : IsUniformlyElliptic (rotCube (1 : Mat d) x l) b :=
    (compare_rotCube_one x l).symm ▸ hell
  simpa only [compare_rotCube_one, Real.sqrt_div hσ.le, ← div_eq_inv_mul,
    add_comm (|σ' / σ - 1|)] using coarseJ_sqrt_add_constant_skew hR hellRot hH hσ hσ'

end QuenchedIntermittency
