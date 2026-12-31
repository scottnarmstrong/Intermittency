module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.pairCells
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.LocalStability.Defs.Weight
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Root.Near.Radius

/-!
# Observed families of vectors

AZ, Definition 14.1(b) (`sections/14-increments.tex:16`): a family of random vectors indexed by the
cells of a window `V` is observed at `V` for `𝒟` if it is measurable for the shells up to the scale
of `V` in the window and the normalized moment `𝒟(l)⁻¹ ⨍_y |η_y|^p` is a weight of a given class.

The `C₁`-weights of Definition 14.1(a) are encoded by a family `𝒲 t` of classes of weights with the
moment bounds `LocalStability.RootMomentsAt` and `LocalStability.ChildMomentsAt` at one choice `P`
of the parameters of Section 8; the index `t` has the role of `C₁`. As in the source, the constant
`C` and the threshold `γ₀(c)` may depend on `t`, and `c₀` does not. The classes of all `C₁`-weights
at `P` are such a family (`LocalStability.boundedWeights`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} {κ : ℝ}

/-- The family `η` over the cells of the window `V = (I, 3^n i.2, l)`, of scale `l = m_a`, is
**observed at `V`** with mean `s = 𝒟(l)`, for the class `𝒲` of weights (Definition 14.1(b)). -/
structure IsObservedFamily (𝒲 : LocalStability.WeightClass d κ) (M : ABKModel d) (p : ℝ) (n : ℤ)
    (res : Fin (blockLength κ M.gamma).toNat) (a : ℕ) {l : ℤ} {i : (Fin d → ℤ) × (Fin d → ℤ)}
    (s : ℝ≥0∞) (η : pairCells d n l i → (ℤ → ShellField d) → Vec d) : Prop where
  measurable : ∀ y, Measurable[sigmaLE M l (cube (latticePt n i.2) l)] (η y)
  mean : ∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n l i) fun y ↦ vecNorm (η y ω) ^ p)
    ∂M.P.toMeasure = s
  mem : (fun ω ↦ s⁻¹ * ENNReal.ofReal (cellAvg (pairCells d n l i) fun y ↦ vecNorm (η y ω) ^ p)) ∈
    𝒲 M p n res a i.2

/-- The moment of an observed family is measurable for the shells in the closed window. -/
theorem IsObservedFamily.measurable_cellAvg {𝒲 : LocalStability.WeightClass d κ} {M : ABKModel d}
    {p : ℝ} {n : ℤ} {res : Fin (blockLength κ M.gamma).toNat} {a : ℕ} {l : ℤ}
    {i : (Fin d → ℤ) × (Fin d → ℤ)} {s : ℝ≥0∞} {η : pairCells d n l i → (ℤ → ShellField d) → Vec d}
    (h : IsObservedFamily 𝒲 M p n res a s η) (hp : 0 ≤ p) :
    Measurable[sigmaLE M l (closure (cube (latticePt n i.2) l))] fun ω ↦
      cellAvg (pairCells d n l i) fun y ↦ vecNorm (η y ω) ^ p := by
  let : Fintype (pairCells d n l i) := @Fintype.ofFinite _ (Proof.finite_pairCells i)
  have hF : Measurable fun v : Vec d ↦ vecNorm v ^ p :=
    (Root.rootNear_continuous_vecNorm.rpow_const fun _ ↦ Or.inr hp).measurable
  have hle : sigmaLE M l (cube (latticePt n i.2) l) ≤
      sigmaLE M l (closure (cube (latticePt n i.2) l)) :=
    sup_le_sup_right (iSup₂_mono fun _ _ ↦ biSup_mono fun _ h ↦ subset_closure h) _
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l (closure (cube (latticePt n i.2) l))
  simpa only [cellAvg, finsum_eq_sum_of_fintype, Function.comp_apply] using
    (Finset.univ.measurable_fun_sum fun y _ ↦ hF.comp ((h.measurable y).mono hle le_rfl)).div_const
      (Nat.card (pairCells d n l i) : ℝ)

end AnomalousScaling
