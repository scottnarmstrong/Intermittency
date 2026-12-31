module

public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.covTensor
public import MatrixChaos.Frozen.Defs.IsCentredL2
public import MatrixChaos.Frozen.Defs.chat
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import MatrixChaos.Tensor.Algebra.Contract
import MatrixChaos.Tensor.Class.Classification
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! Proof of `MatrixChaos.covTensor_eq_chat_of_conj_invariant`: a conjugation-invariant centred
covariance tensor with traceless, square-free, unit-column-variance matrices is `𝖢(½, ½)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Zero mean matrix square and unit column variance fix the two isotropic parameters. -/
theorem covTensor_eq_chat_of_conj_invariant (hd : 2 ≤ d) (hG : IsCentredL2 P G)
    (htr : ∀ᵐ ω ∂P, (G ω).trace = 0)
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      covTensor P (fun ω => R * G ω * Rᵀ) = covTensor P G)
    (hsq : matrixIntegral P (fun ω => G ω * G ω) = 0)
    (hcol : ∀ e : Fin d → ℝ, ∫ ω, (G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e) ∂P = e ⬝ᵥ e) :
    covTensor P G = chat d := by
  obtain ⟨s, o, _, _, hT⟩ := Tensor.covTensor_exists_isoTensor hd hG htr hinv
  let a : Fin d := ⟨0, by omega⟩
  have hsq' : (∑ j, covTensor P G a j j a) = 0 := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M a a) hsq
    change (∫ ω, (G ω * G ω) a a ∂P) = 0 at h
    simp only [Matrix.mul_apply] at h
    unfold covTensor
    have hint (j : Fin d) : Integrable (fun ω => G ω a j * G ω j a) P :=
      (hG a j).1.integrable_mul (hG j a).1
    rw [← integral_finsetSum _ (fun j _ => hint j)]
    exact h
  have hcol' : (∑ i, covTensor P G i a i a) = 1 := by
    have h := hcol (Pi.single a 1)
    simp only [Matrix.mulVec_single_one, dotProduct_single_one, Pi.single_eq_same] at h
    unfold covTensor
    have hint (i : Fin d) : Integrable (fun ω => G ω i a * G ω i a) P :=
      (hG i a).1.integrable_mul (hG i a).1
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    simpa only [dotProduct, Matrix.col_apply] using h
  rw [hT] at hsq' hcol'
  simp only [Tensor.sum_isoTensor_ijjl hd, ↓reduceIte, tensorH, mul_one] at hsq'
  simp only [Tensor.sum_isoTensor_ijil hd, ↓reduceIte, tensorC, mul_one] at hcol'
  have hs : s = 1 / 2 := by linarith only [hsq', hcol']
  have ho : o = 1 / 2 := by linarith only [hsq', hcol']
  simpa only [hs, ho, chat] using hT

end MatrixChaos.Provider
