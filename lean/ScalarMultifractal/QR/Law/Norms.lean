module

public import AnomalousScaling.Model.Core.Rotation
public import ScalarMultifractal.Frozen.Defs.qrDrift
public import ScalarMultifractal.QR.Pointwise.Algebra
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.qrDrift
import MatrixChaos.Spectra.Moments.Mass

/-! # Constants and norm bounds of the triangular factor (Lemma 9.2)

Source: `sections/09-thin.tex:22-26`. The constants of *Matrix multiplicative chaos*'s Lemma 12.4 at
the parameters `σ_S² = σ_Ω² = 1/2`, `β = 1` of the Brownian motion `F` are those of *The
multifractal structure*, and `e^{m(λ)} ≤ σ₁(F) = σ₁(R) ≤ |R|_F` for `Fᵗ = U R`, `λ = log diag R`,
with `σ₁` the operator norm `Book.Ch02.matrixOperatorNorm`. -/

public section

open Matrix MatrixChaos Homogenization

namespace ScalarMultifractal.QR.Law

variable {d : ℕ}

/-- The constant `k` of *Matrix multiplicative chaos* at the parameters of `F` is
`d / ((d - 1)(d + 2))`. -/
theorem spectraK_energyExponent_half (hd : 2 ≤ d) :
    spectraK d hd (energyExponent d (1 / 2) 1) = (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (d : ℝ) + 2 ≠ 0 := by positivity
  simp only [spectraK, energyExponent, tensorB]
  field_simp

/-- The drift `ℓ` of *Matrix multiplicative chaos* at the parameters of `F` is the drift of *The
multifractal structure*. -/
theorem qrDrift_energyExponent_half (hd : 2 ≤ d) :
    MatrixChaos.qrDrift d hd (energyExponent d (1 / 2) 1) = ScalarMultifractal.qrDrift d hd := by
  funext i
  rw [MatrixChaos.qrDrift, spectraK_energyExponent_half hd, ScalarMultifractal.qrDrift]
  ring

/-- The operator norms of *Matrix multiplicative chaos* and of the coarse-graining library are the
same. -/
theorem matrixOpNorm_eq_matrixOperatorNorm (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixOpNorm A = Book.Ch02.matrixOperatorNorm A := rfl

/-- The last display of Lemma 9.2: `e^{m(λ)} ≤ σ₁(F) = σ₁(R) ≤ |R|_F`, where `R` is the triangular
factor of `Fᵗ`, `λ` its log-diagonal and `m(λ) = max_i λ_i`. -/
theorem sigmaOne_bounds [NeZero d] (F : Matrix (Fin d) (Fin d) ℝ) (hF : Fᵀ.det ≠ 0) :
    Real.exp (Finset.univ.sup' Finset.univ_nonempty (qrLog Fᵀ hF)) ≤
        Book.Ch02.matrixOperatorNorm F ∧
      Book.Ch02.matrixOperatorNorm F =
        Book.Ch02.matrixOperatorNorm ((qrFrame Fᵀ hF)ᵀ * Fᵀ) ∧
      Book.Ch02.matrixOperatorNorm F ≤ frobNorm ((qrFrame Fᵀ hF)ᵀ * Fᵀ) := by
  obtain ⟨h₁, h₂, h₃⟩ := Pointwise.qr_norm_bounds Fᵀ hF
  rw [Spectra.matrixOpNorm_transpose] at h₁ h₂ h₃
  exact ⟨h₁, h₂.symm, h₃⟩

end ScalarMultifractal.QR.Law
