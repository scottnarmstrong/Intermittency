module

public import IntermittentField.Exponents.Projections.Face

/-!
# The face seminorm of `P_n∇f`

`cubeFaceDepthSeminorm Q f k` is `cubeBesovNegativeVectorDepthSeminorm Q 1 (∇f) k` with the cube
averages of `∇f` replaced by the face gradients `cubeFaceGrad` of `f`. For `f ∈ C¹` the two agree.
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The negative `q = 1` depth seminorm of the face gradients `P_k∇f` over the depth-`k` cubes of
`Q` (08:7), with weight `3^{-k}`. -/
@[expose] def cubeFaceDepthSeminorm (Q : TriadicCube d) (f : Vec d → ℝ) (k : ℕ) : ℝ :=
  Real.rpow 3 (-(k : ℝ)) * √(descendantsAverage Q k fun R ↦
    vecNormSq (cubeFaceGrad (latticePt R.scale R.index) R.scale f))

/-- For `g ∈ C¹` the face seminorm is the negative Besov depth seminorm of `∇g`. The vector field
is the `grad` field of `H1Function.ofContDiffOnIsOpenBoundedConvexDomain` (definitionally). -/
theorem cubeFaceDepthSeminorm_eq (Q : TriadicCube d) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    (k : ℕ) :
    cubeFaceDepthSeminorm Q g k = cubeBesovNegativeVectorDepthSeminorm Q 1
      (fun x a ↦ fderiv ℝ g x (Pi.single a 1)) k := by
  rw [cubeFaceDepthSeminorm, cubeBesovNegativeVectorDepthSeminorm, neg_one_mul,
    cubeBesovNegativeVectorDepthAverage]
  congr 3
  funext R
  congr 1
  funext a
  rw [cubeFaceGrad_eq_average_grad _ _ hg, cubeAverageVec, cubeAverage_eq_volumeAverage_cube]

end

end IntermittentField
