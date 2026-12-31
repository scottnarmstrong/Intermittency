module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Proof.Recurrence.Partition
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Ext.Increment.Measurable
import AnomalousScaling.Ext.Increment.RigidMotion
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations

/-!
# Locality and moments of the increment observations

The locality and translation identities in Proposition 14.18, Step 3
(AZ, `sections/14-increments.tex:271`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling.Block
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} {n L' L m l : ℤ} {r : ℝ} {e' : Vec d}
variable {hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)}
variable {he' : vecNorm e' = 1}

/-- Each increment vector is measurable with respect to the shells restricted to its window. -/
theorem incrementVector_measurable_sigmaLE (hd : 2 ≤ d) (M : ABKModel d) (hl : n + 2 ≤ l)
    (z z' : Fin d → ℤ) (hz : z' - z ∈ cellIndex d n (l - 2)) (ϑ : cube (0 : Vec d) 0) :
    let _ := neZero_of_model M
    Measurable[sigmaLE M l (cube (latticePt n z) l)]
      (incrementVector M.nu_pos n l hl z z' hz ϑ r hr e' he') := by
  let : NeZero d := neZero_of_model M
  let W := cube (latticePt n z) l
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l W
  let x := latticePt n z' + (3 : ℝ) ^ n • ϑ.1
  refine Measurable.of_eval fun i ↦ ?_
  obtain ⟨v, hvm, hv⟩ := exists_measurable_cutoffSolution hd
    (LocalStability.isOpenBoundedConvexDomain_cube (latticePt n z) l)
    (cube_isDomain (latticePt n z) l) M.nu_pos l id
    (fun _ hx a b ↦ blk_measurable_coeffField_closure M M.nu l hx a b) (Pi.single i 1)
  have heq (ω : ℤ → ShellField d) := incrementVector_eq_continuousEndpoints M.nu_pos hl z z' hz
    ϑ hr he' ω i (hv ω).1 (hv ω).2.1 (hv ω).2.2
  have hsection (t : Vec d) : Measurable fun ω ↦ v ω t :=
    hvm.comp (measurable_id.prodMk measurable_const)
  change Measurable fun ω ↦ incrementVector M.nu_pos n l hl z z' hz ϑ r hr e' he' ω i
  rw [funext heq]
  exact ((hsection (x + r • e')).sub (hsection x)).div_const r

private theorem increment_measurable_avg {E : Type*} [MeasurableSpace E]
    {s : Set (Fin d → ℤ)} [Finite s] {p : ℝ} (hp : 0 ≤ p) (X : E → s → Vec d)
    (hX : Measurable X) :
    Measurable (fun ω ↦ cellAvg s (fun y ↦ vecNorm (X ω y) ^ p)) := by
  classical
  let : Fintype s := Fintype.ofFinite s
  have hnorm := (Fresh.Vector.continuous_euclideanVecNorm (d := d)).rpow_const
    (fun _ ↦ Or.inr hp)
  simpa only [cellAvg, finsum_eq_sum_of_fintype, Function.comp_apply] using
    (Finset.univ.measurable_fun_sum fun y _ ↦
      hnorm.measurable.comp ((measurable_pi_apply y).comp hX)).div_const (Nat.card s : ℝ)

/-- The translated family has integrable cell moments whenever the centered profile is finite.
Its mean is the centered profile of the same shift. -/
theorem increment_shifted_moments (hd : 2 ≤ d) (M : ABKModel d) (hR : IsRotationInvariant M)
    (hl : n + 2 ≤ l) (z : Fin d → ℤ) (ϑ : cube (0 : Vec d) 0) {p : ℝ} (hp : 2 ≤ p)
    (hD : incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩ < ⊤) :
    let _ := neZero_of_model M
    let f := fun ω (y : cellIndex d n (l - 2)) ↦ vecNorm
      (incrementVector M.nu_pos n l hl z (z + y) (by simp) ϑ r hr e' he' ω) ^ p
    (∀ y, Integrable (fun ω ↦ f ω y) M.P.toMeasure) ∧
      cellAvg _ (fun y ↦ ∫ ω, f ω y ∂M.P.toMeasure) =
        (incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩).toReal := by
  let : NeZero d := neZero_of_model M
  let s := cellIndex d n (l - 2)
  let : Finite s := (finite_cellIndex d n (l - 2)).to_subtype
  let X := fun ω (y : s) ↦ incrementVector M.nu_pos n l hl z (z + y) (by simp) ϑ r hr e' he' ω
  let Y := fun ω (y : s) ↦ incrementVector M.nu_pos n l hl 0 y (by simp) ϑ r hr e' he' ω
  obtain ⟨hX, hY, hXY⟩ : AEMeasurable X M.P.toMeasure ∧ AEMeasurable Y M.P.toMeasure ∧
      Measure.map X M.P.toMeasure = Measure.map Y M.P.toMeasure :=
    increment_family_stationary hd M hR hl z ϑ hr he'
  let H (U : s → Vec d) := ENNReal.ofReal (cellAvg s (fun y ↦ vecNorm (U y) ^ p))
  have hH : Measurable H :=
    (increment_measurable_avg (zero_le_two.trans hp) id measurable_id).ennreal_ofReal
  let f (ω : ℤ → ShellField d) (y : s) := vecNorm (X ω y) ^ p
  let D := incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩
  have hm : (∫⁻ ω, ENNReal.ofReal (cellAvg s (f ω)) ∂M.P.toMeasure) = D := by
    change (∫⁻ ω, H (X ω) ∂M.P.toMeasure) = ∫⁻ ω, H (Y ω) ∂M.P.toMeasure
    rw [← lintegral_map' hH.aemeasurable hX, hXY, lintegral_map' hH.aemeasurable hY]
  have hfn ω y : 0 ≤ f ω y := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hf (y : s) : AEMeasurable (fun ω ↦ f ω y) M.P.toMeasure :=
    ((Fresh.Vector.continuous_euclideanVecNorm (d := d)).rpow_const
      (fun _ ↦ Or.inr (zero_le_two.trans hp))).measurable.comp_aemeasurable
        ((measurable_pi_apply y).comp_aemeasurable hX)
  have hfint := Proof.recurrence_integrable_of_cellAvg hf hfn (hm.trans_lt hD)
  change (∀ y, Integrable (fun ω ↦ f ω y) M.P.toMeasure) ∧
    cellAvg _ (fun y ↦ ∫ ω, f ω y ∂M.P.toMeasure) = D.toReal
  refine ⟨hfint, ?_⟩
  have havg : ∀ᵐ ω ∂M.P.toMeasure, 0 ≤ cellAvg s (f ω) :=
    ae_of_all _ fun ω ↦ div_nonneg (finsum_nonneg (hfn ω)) (Nat.cast_nonneg _)
  rw [← Proof.recurrence_integral_cellAvg hfint, ← hm,
    integral_eq_lintegral_of_nonneg_ae havg (Proof.recurrence_integrable_cellAvg hfint).1]

/-- The subcells of the pairs enumerate the cells of the parent window. -/
theorem increment_parent_moment (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ϑ : cube (0 : Vec d) 0) {p : ℝ} (hp : 2 ≤ p) :
    let _ := neZero_of_model M
    let E := Proof.pairCellEquiv (d := d) hs
    incrementCellStructure M n r hr ϑ e' he' p hp ⟨m, by omega⟩ =
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
        vecNorm (incrementVector M.nu_pos n m (by omega) 0 (E ⟨i, y⟩)
          (by simpa only [sub_zero] using (E ⟨i, y⟩).2) ϑ r hr e' he' ω) ^ p)
        ∂M.P.toMeasure := by
  intro _ E
  unfold incrementCellStructure
  congr 1
  funext ω
  congr 1
  exact (Proof.pairCellAvg_reindex hs _).symm

/-- The child observation is integrable in every pair, and its mean over the pair cells
equals the centered increment profile at the child scale. -/
theorem increment_child_moments (hd : 2 ≤ d) (M : ABKModel d) (hR : IsRotationInvariant M)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ϑ : cube (0 : Vec d) 0) {p : ℝ} (hp : 2 ≤ p)
    (hD : incrementCellStructure M n r hr ϑ e' he' p hp ⟨L, by omega⟩ < ⊤) :
    let _ := neZero_of_model M
    let f (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
      vecNorm (incrementVector M.nu_pos n L (by omega) i.1.1 y.1
        (Proof.recurrence_childOffset_mem hs i y) ϑ r hr e' he' ω) ^ p
    (∀ i y, Integrable (f i y) M.P.toMeasure) ∧
      pairCellAvg (fun i y ↦ ∫ ω, f i y ω ∂M.P.toMeasure) =
        (incrementCellStructure M n r hr ϑ e' he' p hp ⟨L, by omega⟩).toReal := by
  let : NeZero d := neZero_of_model M
  have hL : n + 2 ≤ L := by omega
  let X (z : Fin d → ℤ) (y : cellIndex d n (L - 2)) (ω : ℤ → ShellField d) :=
    vecNorm (incrementVector M.nu_pos n L hL z (z + y.1) (by simp) ϑ r hr e' he' ω) ^ p
  let f (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
    vecNorm (incrementVector M.nu_pos n L hL i.1.1 y.1 (Proof.recurrence_childOffset_mem hs i y)
      ϑ r hr e' he' ω) ^ p
  let D := incrementCellStructure M n r hr ϑ e' he' p hp ⟨L, hL⟩
  have hX z : (∀ y, Integrable (X z y) M.P.toMeasure) ∧
      cellAvg _ (fun y ↦ ∫ ω, X z y ω ∂M.P.toMeasure) = D.toReal :=
    increment_shifted_moments hd M hR hL z ϑ hp hD
  have hf (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      X i.1.1 ⟨y.1 - i.1.1, Proof.recurrence_childOffset_mem hs i y⟩ = f i y := by
    funext ω
    let g (w : {w : Fin d → ℤ // w - i.1.1 ∈ cellIndex d n (L - 2)}) :=
      vecNorm (incrementVector M.nu_pos n L hL i.1.1 w.1 w.2 ϑ r hr e' he' ω) ^ p
    let u : {w : Fin d → ℤ // w - i.1.1 ∈ cellIndex d n (L - 2)} :=
      ⟨i.1.1 + (y.1 - i.1.1), by
        simpa only [add_sub_cancel_left] using Proof.recurrence_childOffset_mem hs i y⟩
    let v : {w : Fin d → ℤ // w - i.1.1 ∈ cellIndex d n (L - 2)} :=
      ⟨y.1, Proof.recurrence_childOffset_mem hs i y⟩
    have huv : u = v := Subtype.ext (add_sub_cancel _ _)
    change g u = g v
    exact congrArg g huv
  change (∀ i y, Integrable (f i y) M.P.toMeasure) ∧
    pairCellAvg (fun i y ↦ ∫ ω, f i y ω ∂M.P.toMeasure) = D.toReal
  constructor
  · intro i y
    rw [← hf i y]
    exact (hX i.1.1).1 _
  simp_rw [← hf]
  rw [Proof.recurrence_pairCellAvg_child hs (fun z y ↦ ∫ ω, X z.1 y ω ∂M.P.toMeasure)]
  simp_rw [(hX _).2]
  classical
  let s := subcubeIndex d n (L - 2) (m - 2)
  let : Fintype s := ((finite_cellIndex d n (m - 2)).subset fun _ hz ↦ hz.2).fintype
  let : Nonempty s := ⟨⟨0, fun j ↦ dvd_zero _, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := s)))

end AnomalousScaling
