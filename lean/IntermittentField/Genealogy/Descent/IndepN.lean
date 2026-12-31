module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Block.Objects.Measurable

/-! # Finite range, `N` families (`06:34`, `e.cells.B` finite range)

The families of cube matrices `(𝔹_{V_j,Q})_{Q ⊆ V_j}`, `1 ≤ j ≤ N`, of cubes `V_j` of scale `s` at mutual distances at
least `√d 3^s` are independent (extends `gndesc_indepFun_cubeMatrix`, the case `N = 2`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

private theorem gndesc_sigmaLE_mono (M : ABKModel d) (s : ℤ) {U W : Set (Vec d)} (h : U ⊆ W) :
    sigmaLE M s U ≤ sigmaLE M s W := by
  rw [sigmaLE, completion, sigmaLE, completion]
  refine sup_le_sup_right (iSup₂_mono fun k _ ↦ ?_) _
  exact iSup₂_le fun y hy ↦ le_iSup₂ (f := fun z (_ : z ∈ W) ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k z) inferInstance) y (h hy)

/-- Finite range, `N` families: the families `(𝔹_{V_j,Q})_{Q}`, `Q ⊆ V_j = x_j + □_s` measurable, for cubes at mutual
distances at least `√d 3^s`, are independent. -/
theorem gndesc_iIndepFun_cubeMatrix (M : ABKModel d) [NeZero d] {cstar γ : ℝ} (hM : IsShellModel M γ cstar)
    (s : ℤ) {ι : Type*} {κ : ι → Type*} (x : ι → Vec d) (Q : ∀ j, κ j → Set (Vec d))
    (hQ : ∀ j a, MeasurableSet (Q j a)) (hQV : ∀ j a, Q j a ⊆ cube (x j) s)
    (hdist : ∀ i j, i ≠ j → ∀ y ∈ cube (x i) s, ∀ y' ∈ cube (x j) s,
      Real.sqrt d * (3 : ℝ) ^ s ≤ Book.Ch02.vecNorm (y - y')) :
    iIndepFun (fun j ω (a : κ j) ↦ cubeMatrix M.nu_pos s (x j) (Q j a) ω) M.P.toMeasure := by
  classical
  have hmeas : ∀ j, Measurable[sigmaLE M s (cube (x j) s)]
      (fun ω (a : κ j) ↦ cubeMatrix M.nu_pos s (x j) (Q j a) ω) := fun j ↦ by
    let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M s (cube (x j) s)
    exact measurable_pi_iff.2 fun a ↦ bkobj_measurable_cubeMatrix_sigmaLE M s (x j) (hQ j a) (hQV j a)
  rw [iIndepFun_iff]
  intro S A hA
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    let V : Set (Vec d) := ⋃ j ∈ S, cube (x j) s
    have hV : MeasurableSet V := S.measurableSet_biUnion fun j _ ↦ (cube_isDomain _ _).1.measurableSet
    have h := indep_sigmaLE M hM.2.2 s (cube_isDomain (x i) s).1.measurableSet hV (by
      intro y hy y' hy'
      rcases Set.mem_iUnion₂.1 hy' with ⟨j, hj, hyj⟩
      exact hdist i j (fun e ↦ hi (e ▸ hj)) y hy y' hyj)
    have hAi : MeasurableSet[sigmaLE M s (cube (x i) s)] (A i) :=
      (hmeas i).comap_le _ (hA i (Finset.mem_insert_self _ _))
    have hAs : MeasurableSet[sigmaLE M s V] (⋂ j ∈ S, A j) :=
      S.measurableSet_biInter fun j hj ↦ gndesc_sigmaLE_mono M s
        (fun y hy ↦ Set.mem_iUnion₂.2 ⟨j, hj, hy⟩) _ ((hmeas j).comap_le _ (hA j (Finset.mem_insert_of_mem hj)))
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, (Indep_iff _ _ _).1 h _ _ hAi hAs,
      ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))]

end IntermittentField
