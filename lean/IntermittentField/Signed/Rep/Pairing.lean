module

public import IntermittentField.Frozen.Defs.gradMatrix
public import IntermittentField.Frozen.Defs.signedGradientPairing
public import IntermittentField.Inviscid.Negative.Path.Solution
public import MatrixChaos.Frozen.Defs.funPairing
import IntermittentField.Inviscid.Cells.Weak
import IntermittentField.Inviscid.Sobolev.Energy.Deriv
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# `𝟙_D J^ν_0` as a distribution: integration by parts at `ν > 0`

`sections/01-statements.tex:178` (`𝟙_D J⁰₀ ξ = ∇w_ξ + 𝟙_D ξ`), `sections/07-inviscid.tex:153,171`. For `ν > 0`
the column `k` of `J^ν_0` is `∇u^ν_0[e_k] = e_k + ∇w_k` with `w_k ∈ H¹₀(D)` (`ivneg_affine_solution`);
integrating by parts against a smooth matrix field `Φ` gives
`⟨Φ, 𝟙_D J^ν_0⟩ = ∑_{i,k} (−∫ w_k ∂_i Φ_{ik} + δ_{ik} ∫_D Φ_{ik})`, with `w_k = u^ν_0[e_k] − ℓ_{e_k}` on `D`
and `0` off `D`: this is the form of `signedGradientPairing`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- Integrals over `ℝ^d` with the Euclidean structure, written in the coordinates `Vec d`. -/
theorem sgrep_integral_ofLp (G : Vec d → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), G (WithLp.ofLp x) = ∫ y, G y :=
  (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Vec d)).symm.measurableEmbedding G

/-- `∫ 𝟙_D f ⋅ G` over `ℝ^d` is the integral over `D` of `f ⋅ G`, `G` read in the coordinates `Vec d`. -/
theorem sgrep_integral_indicator_mul (f : Vec d → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) * G x =
      ∫ y in cube (0 : Vec d) 0, f y * G (WithLp.toLp 2 y) := by
  have e : ∀ x : EuclideanSpace ℝ (Fin d), (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) * G x =
      (cube (0 : Vec d) 0).indicator (fun y ↦ f y * G (WithLp.toLp 2 y)) (WithLp.ofLp x) := fun x ↦ by
    by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [Set.indicator, hx]
  simp only [e]
  rw [sgrep_integral_ofLp (fun y ↦ (cube (0 : Vec d) 0).indicator
    (fun y ↦ f y * G (WithLp.toLp 2 y)) y), integral_indicator (cube_isDomain 0 0).1.measurableSet]

/-- The column `k` of `J^ν_0` in the entry `i`, as `δ_{ik} + ∂_i w` a.e. on `D`, for the affine solution
`u = ℓ_{e_k} + w` of `ivneg_affine_solution`. -/
theorem sgrep_gradMatrix_ae [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (k i : Fin d)
    {u : H1Function D} {w : H10Function D}
    (hug : ∀ x, u.grad x = Pi.single k 1 + w.toH1Function.grad x)
    (hae : u.grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
      (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0) :
    (fun y ↦ gradMatrix hν 0 ω y i k) =ᵐ[volume.restrict D]
      fun y ↦ (Pi.single k 1 : Vec d) i + w.toH1Function.grad y i := by
  filter_upwards [hae] with y hy
  have := congrFun hy i
  rw [hug y] at this
  simpa [gradMatrix] using this.symm

/-- A continuous function times an `L²(D)` function is integrable on `D`. -/
theorem sgrep_memLp_mul {Ψ : Vec d → ℝ} (hΨ : Continuous Ψ) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict D)) : IntegrableOn (fun y ↦ Ψ y * g y) D :=
  (ivcells_memLp_of_continuous (cube_isDomain 0 0).1 (cube_isDomain 0 0).2.1 hΨ).integrable_mul hg

/-- One entry of the representation: for smooth `Ψ`, `∫_D Ψ (J^ν_0)_{ik}` is integrable and equals
`δ_{ik} ∫_D Ψ − ∫_D (u − ℓ_{e_k}) ∂_iΨ`, where `u` is the affine solution. -/
theorem sgrep_entry [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (k i : Fin d)
    {Ψ : Vec d → ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    {u : H1Function D} {w : H10Function D}
    (hug : ∀ x, u.grad x = Pi.single k 1 + w.toH1Function.grad x)
    (hae : u.grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
      (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0)
    (huf : ∀ x, u.toFun x = vecDot (Pi.single k 1) x + w.toH1Function.toFun x)
    (hfae : u.toFun =ᵐ[volume.restrict D] TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
      (coeffField ν 0 ω) (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1)
        (Pi.single k 1) 0) :
    IntegrableOn (fun y ↦ Ψ y * gradMatrix hν 0 ω y i k) D ∧
    ∫ y in D, Ψ y * gradMatrix hν 0 ω y i k =
      (∫ y in D, if i = k then Ψ y else 0) -
        ∫ y in D, (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
          (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 y -
            vecDot (Pi.single k 1) y) * fderiv ℝ Ψ y (basisVec i) := by
  have hD := (cube_isDomain (d := d) 0 0)
  have hΨc := hΨ.continuous
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD.2.1.measure_lt_top⟩
  have hΨm := ivcells_memLp_of_continuous hD.1 hD.2.1 hΨc
  have hgi := w.toH1Function.gradMemL2 i
  have hae' := sgrep_gradMatrix_ae hν ω k i hug hae
  have hconst : IntegrableOn (fun y ↦ (Pi.single k 1 : Vec d) i * Ψ y) D :=
    (hΨm.integrable one_le_two).const_mul _
  have hgΨ : IntegrableOn (fun y ↦ w.toH1Function.grad y i * Ψ y) D :=
    (sgrep_memLp_mul hΨc hgi).congr_fun (fun y _ ↦ mul_comm _ _) hD.1.measurableSet
  have hsum : IntegrableOn (fun y ↦ Ψ y * ((Pi.single k 1 : Vec d) i + w.toH1Function.grad y i)) D :=
    (hconst.add hgΨ).congr_fun (fun y _ ↦ by simp only [Pi.add_apply]; ring) hD.1.measurableSet
  have hwae : (fun y ↦ w.toH1Function.toFun y) =ᵐ[volume.restrict D] fun y ↦
      TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
        (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 y -
          vecDot (Pi.single k 1) y := by
    filter_upwards [hfae] with y hy
    rw [← hy, huf y]; ring
  refine ⟨hsum.congr_fun_ae (by filter_upwards [hae'] with y hy; rw [hy]), ?_⟩
  have h1 : ∫ y in D, Ψ y * gradMatrix hν 0 ω y i k =
      ∫ y in D, Ψ y * ((Pi.single k 1 : Vec d) i + w.toH1Function.grad y i) :=
    integral_congr_ae (by filter_upwards [hae'] with y hy; rw [hy])
  have h2 := ivcells_weak hD.1 hD.2.1 w i hΨ
  have h3 : ∫ y in D, w.toH1Function.toFun y * fderiv ℝ Ψ y (basisVec i) =
      ∫ y in D, (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
        (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 y -
          vecDot (Pi.single k 1) y) * fderiv ℝ Ψ y (basisVec i) :=
    integral_congr_ae (by filter_upwards [hwae] with y hy; rw [hy])
  have h4 : ∫ y in D, Ψ y * ((Pi.single k 1 : Vec d) i + w.toH1Function.grad y i) =
      (∫ y in D, (Pi.single k 1 : Vec d) i * Ψ y) + ∫ y in D, w.toH1Function.grad y i * Ψ y := by
    rw [← integral_add hconst hgΨ]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)
  rw [h1, h4, h2, h3, sub_eq_add_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases h : i = k <;> simp [h]

/-- The matrix-field pairing `⟨Φ, 𝟙_D J^ν_0⟩` for `ν > 0`, as the zero extension of `u^ν_0[e_k] − ℓ_{e_k}`
(the form of `signedGradientPairing`): for a smooth matrix field `Φ`,
`∑_{i,k} (−∫_D (u^ν_0[e_k] − ℓ_{e_k}) ∂_iΦ_{ik}) + ∑_k ∫_D Φ_{kk}`. -/
theorem sgrep_funPairing_eq [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d)
    (Φ : EuclideanSpace ℝ (Fin d) → Mat d) (hΦ : ∀ i k, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Φ y i k)) :
    MatrixChaos.funPairing Φ
        (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) =
      (∑ i, ∑ k, -∫ x, (cube (0 : Vec d) 0).indicator (fun y ↦
          TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
            (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 y -
          vecDot (Pi.single k 1) y) (WithLp.ofLp x) *
          fderiv ℝ (fun y ↦ Φ y i k) x (EuclideanSpace.single i 1)) +
        ∑ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, Φ x k k := by
  choose u w hw using fun k : Fin d ↦ ivneg_affine_solution (d := d) ⟨ν, hν⟩ ω (Pi.single k 1)
  have hD := cube_isDomain (d := d) 0 0
  have hDm := hD.1.measurableSet
  let Ψ : Fin d → Fin d → Vec d → ℝ := fun i k y ↦ Φ (WithLp.toLp 2 y) i k
  have hΨ : ∀ i k, ContDiff ℝ (⊤ : ℕ∞) (Ψ i k) := fun i k ↦
    (hΦ i k).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff
  have hent := fun i k ↦ sgrep_entry hν ω k i (hΨ i k) (hw k).2.2.1 (hw k).2.2.2.2 (hw k).2.1
    (hw k).2.2.2.1
  -- the pairing, entry by entry, as integrals over `D`
  have hterm : ∀ i k, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ x i k *
        ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), Φ x i k * ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k =
        ∫ y in cube (0 : Vec d) 0, Ψ i k y * gradMatrix hν 0 ω y i k := fun i k ↦ by
    have e : ∀ x : EuclideanSpace ℝ (Fin d), Φ x i k * ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω)
        (WithLp.ofLp x)) i k =
        (cube (0 : Vec d) 0).indicator (fun y ↦ Ψ i k y * gradMatrix hν 0 ω y i k) (WithLp.ofLp x) :=
      fun x ↦ by
        by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [Set.indicator, hx, Ψ]
    simp only [e]
    refine ⟨(PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Vec d)).symm.measurableEmbedding |>.2
        ((integrable_indicator_iff hDm).2 (hent i k).1), ?_⟩
    rw [sgrep_integral_ofLp (fun y ↦ (cube (0 : Vec d) 0).indicator
      (fun y ↦ Ψ i k y * gradMatrix hν 0 ω y i k) y), integral_indicator hDm]
  unfold MatrixChaos.funPairing
  simp only [MatrixChaos.frob_eq_sum_entries]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun k _ ↦ (hterm i k).1)]
  simp_rw [integral_finsetSum _ (fun k _ ↦ (hterm _ k).1), (hterm _ _).2]
  have hB : ∀ i k, ∫ x : EuclideanSpace ℝ (Fin d), (cube (0 : Vec d) 0).indicator (fun y ↦
          TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
            (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 y -
          vecDot (Pi.single k 1) y) (WithLp.ofLp x) *
          fderiv ℝ (fun y ↦ Φ y i k) x (EuclideanSpace.single i 1) =
      ∫ y in cube (0 : Vec d) 0, (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
          (coeffField ν 0 ω) (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1)
            (Pi.single k 1) 0 y - vecDot (Pi.single k 1) y) * fderiv ℝ (Ψ i k) y (basisVec i) :=
    fun i k ↦ by
    rw [sgrep_integral_indicator_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have := ivsob_fderiv_ofLp ((hΨ i k).differentiable (by simp)) (WithLp.toLp 2 y) i
    simp only [Ψ] at this ⊢
    rw [this]
  have hC : ∀ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, Φ x k k =
      ∫ y in cube (0 : Vec d) 0, Ψ k k y := fun k ↦
    (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Vec d)).symm.measurableEmbedding (Ψ k k) _
  simp only [hB, hC, fun i k ↦ (hent i k).2]
  have hA : ∑ i, ∑ k, ∫ y in cube (0 : Vec d) 0, (if i = k then Ψ i k y else 0) =
      ∑ k, ∫ y in cube (0 : Vec d) 0, Ψ k k y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : ∀ i, ∫ y in cube (0 : Vec d) 0, (if i = k then Ψ i k y else 0) =
        if i = k then ∫ y in cube (0 : Vec d) 0, Ψ i k y else 0 := fun i ↦ by split_ifs <;> simp
    simp [this]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib]
  rw [hA, add_comm]

end IntermittentField
