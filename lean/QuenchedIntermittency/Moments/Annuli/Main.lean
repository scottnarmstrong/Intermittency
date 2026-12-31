module

public import IntermittentField.Exponents.Replacement.Energy
import IntermittentField.Exponents.Replacement.Bilinear.Main
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# Lemma 5.2: energy comparison across annuli

`sections/03-moments.tex:27-47` (Lemma 5.2, `l.mom.annuli`). Two coefficient fields `a`, `a'` of symmetric part `ν Id`
which agree off the cubes `Q_α = x_α + □_i` have solutions `u`, `v` on `V = z + □_m` with `u - v ∈ H¹₀(V)`; the
`U_α = x_α + □_{i+2}` are pairwise disjoint and contained in `V`. For constant antisymmetric `H_α` and `σ_α > 0`, with
`Z_α` any upper bound of `1 + ℰ_{1/32}(T; a - H_α, σ_α)` over the cubes `T = exreplCentre (x α) i k + □_{i-2}` of
`𝒯_α` (`k ∈ exreplIdx d`, i.e. `27 ≤ |k|_∞ ≤ 54`, the paper's `Z_α` is the least such bound), the energy of `u` in the
`Q_α` and of `u - v` off the `U_α` is at most `C ∑_α Z_α⁴` times the energy of `v` in the annuli
`𝒜_α = exreplAnnulus (x α) i = {9/10 · 3^i < |x - x_α|_∞ < 21/10 · 3^i}`.
This is `IntermittentField.exrepl_energy_of_bilinear_multi` (*The intermittent field*, Lemma 11.3, for `r` cubes with
one `H_α`, `σ_α` each) applied to the bilinear estimate `IntermittentField.exrepl_bilinear` on `D = z + □_m`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace QuenchedIntermittency.Moments

/-- **Lemma 5.2** (energy comparison across annuli, `e.mom.annuli`), `d ≥ 2`. The constant `C` depends only on `d`; the
cubes are indexed by a finite type `ι` (the paper's `{1, …, r}`), `V = cube z m`, `Q_α = cube (x α) i`,
`U_α = cube (x α) (i + 2)`. The integrability conjuncts say that the energies of `u` and `u - v` on `V` are finite. -/
theorem qiann_energy_annuli.{u} (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (m i : ℤ) (ι : Type u) [Fintype ι] (x : ι → Vec d),
      (∀ α, cube (x α) (i + 2) ⊆ cube z m) →
      Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (i + 2)) → ∀ ν : ℝ, 0 < ν →
      ∀ a a' : CoeffField d, IsUniformlyElliptic (cube z m) a →
      (∀ᵐ p ∂volume.restrict (cube z m), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube z m), (∀ α, p ∉ cube (x α) i) → a p = a' p) →
      ∀ u v : H1Function (cube z m),
      IsDivFormWeakSolutionOn a (cube z m) u 0 → IsDivFormWeakSolutionOn a' (cube z m) v 0 →
      (∃ w : H10Function (cube z m), w.toH1Function = u - v) →
      ∀ H : ι → Mat d, (∀ α, matTranspose (H α) = -H α) → ∀ σ Z : ι → ℝ, (∀ α, 0 < σ α) →
      (∀ α, ∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre (x α) i k) (i - 2)
        (fun p ↦ a p - H α) (σ α) ≤ Z α) →
      Integrable (fun p ↦ ν * vecNormSq (u.grad p)) (volume.restrict (cube z m)) ∧
      Integrable (fun p ↦ ν * vecNormSq ((u - v).grad p)) (volume.restrict (cube z m)) ∧
      (∑ α, ∫ p in cube (x α) i, ν * vecNormSq (u.grad p)) +
        (∫ p in cube z m \ ⋃ α, cube (x α) (i + 2), ν * vecNormSq ((u - v).grad p)) ≤
      C * ∑ α, Z α ^ 4 * ∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p) := by
  obtain ⟨C, hC, H⟩ := exrepl_energy_of_bilinear_multi.{u} d (exrepl_bilinear d hd)
  exact ⟨C, hC, fun z m i ι _ x ↦ H (cube z m) (compare_cube_domain z m).1 ι x i⟩

end QuenchedIntermittency.Moments
