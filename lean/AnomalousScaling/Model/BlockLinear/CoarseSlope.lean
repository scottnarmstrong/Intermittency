module

public import AnomalousScaling.Model.BlockLinear.FreshMatrix
public import AnomalousScaling.Model.Core.Structure
import AnomalousScaling.Model.BlockLinear.CompareSlope

/-!
# The coarse slope

AZ Definition 3.11(a) (03-renormalization.tex:204): the coarse slope is the slope matrix of
`AnomalousScaling.Model.existsUnique_affineSlope_solution_sub` for the fields `a_m`, `a_L` and `P = I + T_z`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Model

variable {d : ℕ}

open scoped Classical in
/-- Well-definedness of the coarse slope, with the fresh and affine-difference typing supplied. -/
theorem existsUnique_coarseSlope {n L' L m : ℤ} (M : ABKModel d)
    (_hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : {i : (Fin d → ℤ) × (Fin d → ℤ) |
      ((∀ j, (3 : ℤ) ^ ((L - 2) - n).toNat ∣ i.1 j) ∧ i.1 ∈ cellIndex d n (m - 2)) ∧
      ((∀ j, (3 : ℤ) ^ ((L' - 2) - n).toNat ∣ (i.2 - i.1) j) ∧
        i.2 - i.1 ∈ cellIndex d n (L - 2))})
    (ω : ℤ → ShellField d) :
    let pt (z : Fin d → ℤ) : Vec d := (3 : ℝ) ^ n • fun j => (z j : ℝ)
    let U := cube (pt 0) m
    let U' := cube (pt i.1.1) L
    let V := cube (pt i.1.2) L'
    let D := cube (pt i.1.1) (L - 2)
    let g := (m - L).toNat
    let k (r : ℤ) : Vec d → Mat d :=
      if h : Cutoff.LowerTailGood ω then ⇑(Cutoff.cutoff r ⟨ω, h⟩) else 0
    ∀ (hD : MeasurableSet D ∧ D ⊆ U ∧ 0 < volume D)
      (ha : IsUniformlyElliptic U (fun _ => (Annealed.sigmaBar M (m - g)).1 • (1 : Mat d)))
      (hforce : ∀ ξ : Vec d, MemLp (fun y => matVecMul (k m y - k (m - g) y) ξ) 2
        (volume.restrict U))
      (hVU' : V ⊆ U') (hU'U : U' ⊆ U)
      (hmem : ∀ (ξ η : Vec d) (w : ScalarL2 U) (z : ScalarL2 U'),
        MemLp (fun y => vecDot ξ y + w y - (vecDot η y + z y)) 2 (volume.restrict V)),
    have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
    let T := Classical.choose (existsUnique_freshMatrix M (pt 0) m g D hD ω ha hforce)
    let u (ξ : Vec d) := ZeroTraceSobolev.toL2 (solutionZeroTrace U (cube_isDomain _ m)
      (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ 0)
    let v (ξ : Vec d) := ZeroTraceSobolev.toL2 (solutionZeroTrace U' (cube_isDomain _ L)
      (coeffField M.nu L ω)
      (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1) (matVecMul (1 + T) ξ) 0)
    ∃! S : Mat d, ∀ ξ, matVecMul S ξ = affineSlope V (cube_isDomain _ L')
      ((hmem ξ (matVecMul (1 + T) ξ) (u ξ) (v ξ)).toLp _) := by
  intro pt U U' V D g k hD ha hforce hVU' hU'U hmem hd T u v
  exact existsUnique_affineSlope_solution_sub (cube_isDomain _ m) (cube_isDomain _ L)
    (cube_isDomain _ L') hVU' hU'U _ _ (1 + T) fun ξ ↦ hmem ξ _ (u ξ) (v ξ)

end AnomalousScaling.Model
