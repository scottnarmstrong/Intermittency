module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.gradMatrix
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix

/-!
# The limit `T_{A_*} e` of Remark 3.3: the objects

`sections/07-inviscid.tex:290-296`, `centralNinth`. `cnlim_L` is `Lν` and `cnlim_IsLimit` is
`IsLimit` of the statement of `centralNinth` (both are `let`-bound there), and `cnlim_T` is the
limit of a sequence of functionals along which the pairings converge for every test (zero where they
do not), which is linear for every realization.
-/

@[expose] public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The matrix test functions of `centralNinth`. -/
abbrev CnTest (d : ℕ) :=
  Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- `⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩` (the `Lν` of `centralNinth`). -/
def cnlim_L [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (Φ : CnTest d) : ℝ :=
  MatrixChaos.funPairing (MatrixChaos.testMatrix Φ) (fun x ↦ Matrix.vecMulVec
    ((cube (0 : Vec d) (-2)).indicator (fun y ↦ gradMatrix ν.2 0 ω y *ᵥ e) (WithLp.ofLp x)) e)

/-- `IsLimit` of `centralNinth`: `T` is linear for every `ω`, the norms are a.e.-measurable, and
`E ‖Lν - T‖^p_{H^{-s}} → 0`. -/
def cnlim_IsLimit (M : ABKModel d) [NeZero d] (e : Vec d) (T : (ℤ → ShellField d) → CnTest d → ℝ)
    (s p : ℝ) : Prop :=
  (∀ ω, IsLinearMap ℝ (T ω)) ∧
  (∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦
    MatrixChaos.sobolevNegNorm s (fun Φ ↦ cnlim_L e ν ω Φ - T ω Φ)) M.P.toMeasure) ∧
  Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
      MatrixChaos.sobolevNegNorm s (fun Φ ↦ cnlim_L e ν ω Φ - T ω Φ) ^ p ∂M.P.toMeasure)
    (comap Subtype.val (𝓝[>] 0)) (𝓝 0)

open scoped Classical in
/-- The limit of the pairings along a sequence of functionals, when it exists for every test, and
`0` otherwise. -/
def cnlim_T {Ω : Type*} (L : ℕ → Ω → CnTest d → ℝ) (ω : Ω) (Φ : CnTest d) : ℝ :=
  if ∀ Ψ, ∃ l, Tendsto (fun k ↦ L k ω Ψ) atTop (𝓝 l) then limUnder atTop (fun k ↦ L k ω Φ) else 0

end

end IntermittentField
