module

public import IntermittentField.Signed.Rep.Pairing
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# The difference of two viscous representations

`sections/07-inviscid.tex:164-172`. For `ν, μ > 0` the matrix field `𝟙_D (J^ν_0 − J^μ_0)` has column `k` equal to
`∇(w^ν_k − w^μ_k)` extended by zero, so `⟨Φ, 𝟙_D J^ν_0⟩ − ⟨Φ, 𝟙_D J^μ_0⟩` is the pairing of `Φ` with that field
(`sgrep_sub`): the field whose entries `ivneg_cauchy` bounds in `H^{-s}`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- A continuous function times the zero extension of an `L²(D)` function is integrable on `ℝ^d`. -/
theorem sgrep_integrable_indicator {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hΨ : Continuous Ψ)
    {g : Vec d → ℝ} (hg : MemLp g 2 (volume.restrict D)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Ψ x * Set.indicator D g (WithLp.ofLp x)) := by
  have hΨ' : Continuous fun y : Vec d ↦ Ψ (WithLp.toLp 2 y) :=
    hΨ.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
  have h := sgrep_memLp_mul hΨ' hg
  have e : ∀ x : EuclideanSpace ℝ (Fin d), Ψ x * Set.indicator D g (WithLp.ofLp x) =
      Set.indicator D (fun y ↦ Ψ (WithLp.toLp 2 y) * g y) (WithLp.ofLp x) := fun x ↦ by
    by_cases hx : WithLp.ofLp x ∈ D <;> simp [Set.indicator, hx]
  simp only [e]
  exact (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Vec d)).symm.measurableEmbedding |>.2
      ((integrable_indicator_iff (cube_isDomain 0 0).1.measurableSet).2 h)

/-- The gradient of `w - w'` is the difference of the gradients. -/
private theorem sgrep_grad_sub (w w' : H10Function D) :
    (w - w').toH1Function.grad = fun x ↦ w.toH1Function.grad x - w'.toH1Function.grad x := by
  change (w.toH1Function - w'.toH1Function).grad = _
  rw [H1Function.sub_grad]

/-- The entries of `J^ν_0` are `L²(D)`. -/
theorem sgrep_memLp_gradMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (k i : Fin d)
    {u : H1Function D} {w : H10Function D}
    (hug : ∀ x, u.grad x = Pi.single k 1 + w.toH1Function.grad x)
    (hae : u.grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
      (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0) :
    MemLp (fun y ↦ gradMatrix hν 0 ω y i k) 2 (volume.restrict D) := by
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using (cube_isDomain (d := d) 0 0).2.1.measure_lt_top⟩
  have h0 : MemLp (fun _ : Vec d ↦ (Pi.single k 1 : Vec d) i) 2 (volume.restrict D) :=
    memLp_const _
  have h1 : MemLp (fun y ↦ (Pi.single k 1 : Vec d) i + w.toH1Function.grad y i) 2
      (volume.restrict D) := MemLp.add h0 (w.toH1Function.gradMemL2 i)
  exact h1.ae_eq (sgrep_gradMatrix_ae hν ω k i hug hae).symm

/-- The entries of `Φ : 𝟙_D J^ν_0` are integrable on `ℝ^d` for continuous `Φ`. -/
theorem sgrep_integrable_gradMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (k i : Fin d)
    {u : H1Function D} {w : H10Function D}
    (hug : ∀ x, u.grad x = Pi.single k 1 + w.toH1Function.grad x)
    (hae : u.grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
      (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hΨ : Continuous Ψ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Ψ x * (Set.indicator D (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k) := by
  have e : ∀ x : EuclideanSpace ℝ (Fin d), Ψ x * (Set.indicator D (gradMatrix hν 0 ω)
      (WithLp.ofLp x)) i k =
      Ψ x * Set.indicator D (fun y ↦ gradMatrix hν 0 ω y i k) (WithLp.ofLp x) := fun x ↦ by
    by_cases hx : WithLp.ofLp x ∈ D <;> simp [Set.indicator, hx]
  simp only [e]
  exact sgrep_integrable_indicator hΨ (sgrep_memLp_gradMatrix hν ω k i hug hae)

/-- **The difference formula**: for `ν, μ > 0` with affine solutions `u^ν_k = ℓ_{e_k} + w_k`,
`u^μ_k = ℓ_{e_k} + w'_k`, `⟨Φ, 𝟙_D J^ν_0⟩ − ⟨Φ, 𝟙_D J^μ_0⟩ = ⟨Φ, F⟩` with `F_{ik} = 𝟙_D ∂_i (w_k − w'_k)`.
`Φ` is any continuous matrix field. -/
theorem sgrep_sub [NeZero d] {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (ω : ℤ → ShellField d)
    {u u' : Fin d → H1Function D} {w w' : Fin d → H10Function D}
    (hug : ∀ k x, (u k).grad x = Pi.single k 1 + (w k).toH1Function.grad x)
    (hae : ∀ k, (u k).grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0)
      (coeffField ν 0 ω) (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1)
        (Pi.single k 1) 0)
    (hug' : ∀ k x, (u' k).grad x = Pi.single k 1 + (w' k).toH1Function.grad x)
    (hae' : ∀ k, (u' k).grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0)
      (coeffField μ 0 ω) (coeffField_isUniformlyElliptic hμ 0 ω (cube_isDomain 0 0).2.1)
        (Pi.single k 1) 0)
    (Φ : EuclideanSpace ℝ (Fin d) → Mat d) (hΦ : ∀ i k, Continuous fun y ↦ Φ y i k) :
    MatrixChaos.funPairing Φ
        (fun x ↦ Set.indicator D (gradMatrix hν 0 ω) (WithLp.ofLp x)) -
      MatrixChaos.funPairing Φ (fun x ↦ Set.indicator D (gradMatrix hμ 0 ω) (WithLp.ofLp x)) =
    MatrixChaos.funPairing Φ (fun x ↦ Matrix.of fun i k ↦
      Set.indicator D (fun y ↦ (w k - w' k).toH1Function.grad y i) (WithLp.ofLp x)) := by
  have hDm := (cube_isDomain (d := d) 0 0).1.measurableSet
  unfold MatrixChaos.funPairing
  simp only [MatrixChaos.frob_eq_sum_entries]
  rw [← integral_sub (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
    sgrep_integrable_gradMatrix hν ω k i (hug k) (hae k) (hΦ i k)) (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
    sgrep_integrable_gradMatrix hμ ω k i (hug' k) (hae' k) (hΦ i k))]
  refine integral_congr_ae ?_
  have hy : ∀ i k, ∀ᵐ y ∂(volume : Measure (Vec d)),
      (Set.indicator D (gradMatrix hν 0 ω) y) i k - (Set.indicator D (gradMatrix hμ 0 ω) y) i k =
        Set.indicator D (fun y ↦ (w k - w' k).toH1Function.grad y i) y := fun i k ↦ by
    have h1 := (ae_restrict_iff' hDm).1 (sgrep_gradMatrix_ae hν ω k i (hug k) (hae k))
    have h2 := (ae_restrict_iff' hDm).1 (sgrep_gradMatrix_ae hμ ω k i (hug' k) (hae' k))
    filter_upwards [h1, h2] with y hy1 hy2
    by_cases hx : y ∈ D
    · simp [Set.indicator, hx, hy1 hx, hy2 hx, sgrep_grad_sub]
    · simp [Set.indicator, hx]
  have hx : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ i k,
      (Set.indicator D (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k -
        (Set.indicator D (gradMatrix hμ 0 ω) (WithLp.ofLp x)) i k =
        Set.indicator D (fun y ↦ (w k - w' k).toH1Function.grad y i) (WithLp.ofLp x) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
    exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp (hy i k)
  filter_upwards [hx] with x hx
  simp only [← Finset.sum_sub_distrib, ← mul_sub, hx, Matrix.of_apply]
