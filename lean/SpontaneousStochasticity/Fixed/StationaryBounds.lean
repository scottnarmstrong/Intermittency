module

public import SpontaneousStochasticity.Fixed.StationaryRealization
public import SpontaneousStochasticity.Fixed.DeterministicBounds

/-! # The finite-depth bounds for stationary shell correctors -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Filter Grad Algsuperdiff.Section4.Support

/-- The pathwise bounds apply on the stationary realization event, at
every center and every finite admissible defect depth. -/
theorem exists_fixed_stationary_bounds (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ δ CE CO : ℝ, 0 < δ ∧ 0 < CE ∧ 0 < CO ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
        {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (_hκ : Blocks.IsStationarySkewField P κ ρ)
        {ν s : ℝ} (hν : 0 < ν), 0 < s → ∀ (r : ℤ) (e : Vec d) (F : ShellGradientL2 P),
        slopeMagnitude e = 1 →
        IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F →
        ∀ᵐ ω ∂P.toMeasure, ∃ u : Vec d → ℝ,
          let a := fun x => ν • (1 : Mat d) + κ ω x
          let G := fun x => e + (shellRealization F ω x).toVec
          let φ := fun x => u x - vecDot e x
          ∀ (z : Vec d),
            let Q := fun j : ℤ => openCube z ((3 : ℝ) ^ j)
            ∀ (L : ℤ → ℝ) (hL : ∀ j, ν ≤ L j) (ha : ∀ j, IsEllipticFieldOn ν (L j) (Q j) a),
              ∀ X : ℕ, openCubeFixedCutoffDepth a r z s α δ (fun _ => ν) L (fun _ => hν) hL ha ≤
                (X : ℕ∞) →
              ν * volumeAverage (Q r) (fun x => vecNormSq (G x)) ≤ CE * (3 : ℝ) ^ (d * X) * s ∧
              ∀ n : ℤ, r ≤ n →
                (3 : ℝ) ^ (-n) * Classical.normalizedCubeOscillation (Q n) φ ≤
                  CO * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (X : ℝ)) * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)) := by
  obtain ⟨δ, CE, CO, hδ, hCE, hCO, hdet⟩ := exists_fixed_deterministic_bounds d hα
  refine ⟨δ, CE, CO, hδ, hCE, hCO, ?_⟩
  intro γ cstar P hP κ ρ hκ ν s hν hs r e F he hF
  filter_upwards [ae_fixed_stationary_harmonic_sublinear hP hκ ν e F hF] with ω hω
  obtain ⟨u, hsol, hmem, hsub⟩ := hω
  refine ⟨u, ?_⟩
  intro a G φ z Q L hL ha X hX
  have hh (j : ℤ) := hsol z j (ha j)
  choose v hv using hh
  have hsym (j : ℤ) (x : Vec d) (_hx : x ∈ Q j) : symmPart (a x) = ν • (1 : Mat d) := by
    change symmPart (ν • (1 : Mat d) + κ ω x) = _
    rw [symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, hκ.2.2.1]
    rw [show ν • (1 : Mat d) + κ ω x + (ν • 1 + -κ ω x) = (2 * ν) • (1 : Mat d) by
      rw [mul_smul, two_smul]
      abel, smul_smul]
    rw [← mul_assoc]
    norm_num
  exact hdet z r a ν s hν hs (fun _ => ν) L (fun _ => hν) hL ha hsym X hX v u e G he
    (fun j => (hv j).1) (fun j => (hv j).2.1) (fun j => (hv j).2.2) (hmem z) (hsub z r)

end SpontaneousStochasticity.Fixed
