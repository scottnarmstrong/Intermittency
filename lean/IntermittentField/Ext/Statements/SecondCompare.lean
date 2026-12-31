module

public import IntermittentField.Second.Compare.Compare
import IntermittentField.Second.Compare.Affine

/-!
# Lemma 13.1 with the printed `H^{3/4}(D)` norm

`sections/10-second.tex`, Lemma `l.second.compare` (Comparison in the unit cube), both bounds (e.second.compare) and
(e.second.affine), with the norm of `H^{3/4}(D)` and the norm of the dual of `H^{1/4}(D; ℝ^d)` as printed.
-/

public section

namespace IntermittentField.Statements

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix

/-- **Lemma 13.1 of *The intermittent field* (`l.second.compare`).** There is `C = C(d)` such that, for every field
`a` on the unit cube `D`, uniformly elliptic with symmetric part `ν̄ I`, `ν̄ > 0`, and every `E ≥ ℰ_{1/64}(D; a, 1)`:
* (e.second.compare) for `g ∈ H^{1/4}(D; ℝ^d)`, `w = 𝓡_a g` and `w₀ = 𝓡 g` (`∇w₀ = shellResponseGrad g`), the norm
  of `w - w₀` in `H^{3/4}(D)` and the norm of `∇(w - w₀)` in `(H^{1/4}(D; ℝ^d))^*`, for the pairing of
  `L²(D)`, are at most `C E (1 + E) ‖g‖_{H^{1/4}(D)}`;
* (e.second.affine) for a unit vector `ξ` and the solution `u ∈ ℓ_ξ + H¹₀(D)` of `-∇·a∇u = 0`, the norm of
  `u - ℓ_ξ` in `H^{3/4}(D)` is at most `C E (1 + E)`.

The norm of `H^s(D)` is `fracFullNorm s 0 D`, the sum of the norm of `L²(D)` and of the Gagliardo seminorm; it is
defined for vector fields, and a scalar function `h` is measured through `h e`, for any unit vector `e`. In the
paper `a` is one of the four fields `A_{s₀s₁}` and `E` is the largest of the four errors. -/
theorem second_compare_threeQuarter (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : CoeffField d, IsUniformlyElliptic (cube (0 : Vec d) 0) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ E : ℝ, homogErrorS (1 / 64) 1 0 0 a 1 ≤ E →
      (∀ g : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) g →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) g ≠ ⊤ →
        ∀ w w0 : H10Function (cube (0 : Vec d) 0),
          IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) w.toH1Function g →
          w0.toH1Function.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] shellResponseGrad g →
          (∀ e : Vec d, e ⬝ᵥ e = 1 →
            fracSeminorm (3 / 4) (cube (0 : Vec d) 0)
              (fun x ↦ (w.toH1Function.toFun x - w0.toH1Function.toFun x) • e) ≠ ⊤ ∧
            fracFullNorm (3 / 4) 0 (cube (0 : Vec d) 0)
              (fun x ↦ (w.toH1Function.toFun x - w0.toH1Function.toFun x) • e) ≤
              C * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g) ∧
          ∀ ψ : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) ψ →
            fracSeminorm (1 / 4) (cube (0 : Vec d) 0) ψ ≠ ⊤ →
            |∫ x in cube (0 : Vec d) 0,
              vecDot (w.toH1Function.grad x - w0.toH1Function.grad x) (ψ x)| ≤
              C * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g *
                fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) ψ) ∧
      ∀ ξ : Vec d, ξ ⬝ᵥ ξ = 1 →
        ∀ u : H1Function (cube (0 : Vec d) 0),
          IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) u 0 →
          (∃ z : H10Function (cube (0 : Vec d) 0), z.toH1Function.toFun
            =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ u.toFun x - vecDot ξ x) →
          ∀ e : Vec d, e ⬝ᵥ e = 1 →
            fracSeminorm (3 / 4) (cube (0 : Vec d) 0) (fun x ↦ (u.toFun x - vecDot ξ x) • e) ≠ ⊤ ∧
            fracFullNorm (3 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ (u.toFun x - vecDot ξ x) • e) ≤
              C * (E * (1 + E)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := socomp_compare_threeQuarter d hd
  obtain ⟨C₂, hC₂, H₂⟩ := socomp_affine_threeQuarter d hd
  refine ⟨C₁ + C₂, by positivity, fun a ha ν hν has E hE ↦ ⟨fun g hg hfin w w0 hw hw0 ↦ ?_,
    fun ξ hξ u hu hbc e he ↦ ?_⟩⟩
  · have hE0 : 0 ≤ E := (homogErrorS_nonneg (by norm_num) 1 0 0 a 1).trans hE
    have hN0 : 0 ≤ fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g := fracFullNorm_nonneg _ _ _ _
    have hle : C₁ * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g ≤
        (C₁ + C₂) * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g := by
      gcongr; linarith
    obtain ⟨h1, h2, -⟩ := H₁ a ha ν hν has E hE g hg hfin w w0 hw hw0
    exact ⟨fun e he ↦ ⟨(h1 e he).1, (h1 e he).2.trans hle⟩, fun ψ hψ hψf ↦ (h2 ψ hψ hψf).trans
      (mul_le_mul_of_nonneg_right hle (fracFullNorm_nonneg _ _ _ _))⟩
  · have hE0 : 0 ≤ E := (homogErrorS_nonneg (by norm_num) 1 0 0 a 1).trans hE
    obtain ⟨h1, h2⟩ := H₂ a ha ν hν has E hE ξ hξ u hu hbc e he
    exact ⟨h1, h2.trans (by gcongr; linarith)⟩

end IntermittentField.Statements
