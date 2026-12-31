module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Prelim.Pullback.Measurable
public import IntermittentField.Frozen.Defs.cellOf
public import LagrangianIntermittency.Laws.Joint.Law
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.PathMoments.LowerCell.Theta
import LagrangianIntermittency.Paths.Measurable.Kernel
import LagrangianIntermittency.Process.Martingale.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The starting point under the joint law, and its cell (§14, 11:59–61)

Under the joint law of the shells and the path (`01-statements.tex:360`) the pair `(ω, X_0)` has the
product law of the shells and the uniform law on `□_{m−2}`: "the cell `Q` is uniform in
`𝒞_n(□_{m−2})` and independent of the shells". Consequently the expectation of a function of the
shells and of the cell of `X_0` is the expectation of its cell average.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- The law of the starting point `X_0`: the uniform probability on `□_k` (with `k = m − 2`). -/
@[expose] noncomputable def llpath1_startLaw (d : ℕ) (k : ℤ) : Measure (Vec d) :=
  (volume (cube (0 : Vec d) k))⁻¹ • volume.restrict (cube (0 : Vec d) k)

/-- The law of the starting point is a probability measure. -/
instance llpath1_isProbabilityMeasure_startLaw (k : ℤ) :
    IsProbabilityMeasure (llpath1_startLaw d k) :=
  PathMoments.ljlowA_isProbabilityMeasure_cube 0 k

section Joint

variable (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
  (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)

include hM hc in
/-- The integral against the joint law as the iterated integral over the shells, the starting point
and the path. -/
theorem llpath1_lintegral_joint
    {G : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p ∂(Laws.lljoint_law M hd hγ m) =
      ∫⁻ ω, ∫⁻ x, ∫⁻ w, G (ω, w) ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
        ∂(llpath1_startLaw d (m - 2)) ∂M.P.toMeasure := by
  have h := Laws.lljoint_lagExpect_eq M hM hc hd hγ m (G := fun ω w ↦ G (ω, w)) hG
  rw [← h]
  refine lintegral_congr fun ω ↦ ?_
  rw [llpath1_startLaw, lintegral_smul_measure]
  rfl

include hM hc in
/-- `lagExpect` of a functional which is a.e.-measurable for the joint law is its integral. -/
theorem llpath1_lagExpect_eq {G : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞}
    (hG : AEMeasurable (fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦ G p.1 p.2)
      (Laws.lljoint_law M hd hγ m)) :
    lagExpect M hd hγ m G = ∫⁻ p, G p.1 p.2 ∂(Laws.lljoint_law M hd hγ m) := by
  rw [Laws.lljoint_lagExpect_congr_ae M hM hc hd hγ m (H := fun ω w ↦ hG.mk _ (ω, w))
      hG.ae_eq_mk, Laws.lljoint_lagExpect_eq M hM hc hd hγ m (G := fun ω w ↦ hG.mk _ (ω, w))
      hG.measurable_mk]
  exact lintegral_congr_ae hG.ae_eq_mk.symm

include hM hc in
/-- Almost every sample of the shells is regular. -/
theorem llpath1_ae_omegaReg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ := by
  have h := ivbridge_regEvent_properties M hM hc
  rw [← hM.1]
  exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1

include hM hc in
/-- `(ω, X_0)` has the product law: the starting point is uniform and independent of the shells. -/
theorem llpath1_map_start :
    (Laws.lljoint_law M hd hγ m).map (fun p ↦ (p.1, p.2 0)) =
      M.P.toMeasure.prod (llpath1_startLaw d (m - 2)) := by
  have hpr : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦ (p.1, p.2 0) :=
    measurable_fst.prodMk ((ContinuousMap.measurable_eval 0).comp measurable_snd)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hpr hS, ← lintegral_indicator_one (hpr hS),
    llpath1_lintegral_joint M hM hc hd hγ m (measurable_one.indicator (hpr hS)),
    Measure.prod_apply hS]
  refine lintegral_congr_ae ((llpath1_ae_omegaReg M hM hc).mono fun ω hω ↦ ?_)
  change _ = llpath1_startLaw d (m - 2) (Prod.mk ω ⁻¹' S)
  rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
  refine lintegral_congr fun x ↦ ?_
  have h0 := Process.ljmartA_ae_start hd hγ ⟨M.nu, M.nu_pos⟩ m hω x
  have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
  rw [lintegral_congr_ae (g := fun _ ↦ (Prod.mk ω ⁻¹' S).indicator (1 : Vec d → ℝ≥0∞) x),
    lintegral_const, measure_univ, mul_one]
  filter_upwards [h0] with w hw
  rw [← hw]
  rfl

include hM hc in
/-- The starting point is almost surely in `□_{m−2}`. -/
theorem llpath1_ae_start_mem :
    ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m), p.2 0 ∈ cube (0 : Vec d) (m - 2) := by
  have hpr : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦ (p.1, p.2 0) :=
    measurable_fst.prodMk ((ContinuousMap.measurable_eval 0).comp measurable_snd)
  have h : ∀ᵐ q ∂(M.P.toMeasure.prod (llpath1_startLaw d (m - 2))),
      q.2 ∈ cube (0 : Vec d) (m - 2) := by
    refine Measure.quasiMeasurePreserving_snd.ae ?_
    exact Measure.ae_smul_measure
      (ae_restrict_mem (cube_isDomain (0 : Vec d) (m - 2)).1.measurableSet) _
  rw [← llpath1_map_start M hM hc hd hγ m] at h
  exact ae_of_ae_map hpr.aemeasurable h

end Joint

/-- The cell of a uniform point of `□_k` is uniform in `𝒞_n(□_k)`. -/
theorem llpath1_lintegral_cellOf {n k : ℤ} (hnk : n ≤ k) (F : (Fin d → ℤ) → ℝ≥0∞) :
    ∫⁻ x, F (cellOf n x) ∂(llpath1_startLaw d k) =
      (Nat.card (cellIndex d n k) : ℝ≥0∞)⁻¹ * ∑ y ∈ (finite_cellIndex d n k).toFinset, F y := by
  set s := (finite_cellIndex d n k).toFinset with hs
  set μ := llpath1_startLaw d k with hμ
  have hcard : Nat.card (cellIndex d n k) = s.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (finite_cellIndex d n k)]
  have hm : ∀ y : Fin d → ℤ, MeasurableSet {x : Vec d | cellOf n x = y} := fun y ↦
    gndesc_measurable_cellOf n (measurableSet_singleton y)
  have hae : ∀ᵐ x ∂μ, cellOf n x ∈ s := by
    have h : ∀ᵐ x ∂μ, x ∈ cube (0 : Vec d) k :=
      Measure.ae_smul_measure (ae_restrict_mem (cube_isDomain (0 : Vec d) k).1.measurableSet) _
    exact h.mono fun x hx ↦ (finite_cellIndex d n k).mem_toFinset.2 (gndesc_cellOf_mem hnk hx)
  have hle : ∀ y, μ {x | cellOf n x = y} ≤ (s.card : ℝ≥0∞)⁻¹ := by
    intro y
    have h := gndesc_cellOf_law_le (P := μ) (x := id) aemeasurable_id (K := 1) zero_le_one hnk
      (le_of_eq (by rw [Measure.map_id, ENNReal.ofReal_one, one_div]; rfl)) y
    rwa [ENNReal.ofReal_one, one_mul, hcard] at h
  have hsum : ∑ y ∈ s, μ {x | cellOf n x = y} = 1 := by
    rw [← measure_biUnion_finset (fun y _ z _ hyz ↦ Set.disjoint_left.2 fun x hx hx' ↦
      hyz (hx.symm.trans hx')) fun y _ ↦ hm y, ← measure_univ (μ := μ)]
    refine measure_congr (eventuallyEqSet_univ.2 (hae.mono fun x hx ↦ ?_))
    exact Set.mem_biUnion hx rfl
  have heq : ∀ y ∈ s, μ {x | cellOf n x = y} = (s.card : ℝ≥0∞)⁻¹ := by
    intro y hy
    refine (hle y).antisymm (not_lt.1 fun hlt ↦ ?_)
    have h : ∑ z ∈ s, μ {x | cellOf n x = z} < ∑ _z ∈ s, (s.card : ℝ≥0∞)⁻¹ := by
      rw [← Finset.add_sum_erase s _ hy, ← Finset.add_sum_erase s (fun _ ↦ (s.card : ℝ≥0∞)⁻¹) hy]
      refine ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) hlt
        (Finset.sum_le_sum fun z _ ↦ hle z)
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    rw [hsum, Finset.sum_const, nsmul_eq_mul] at h
    exact absurd h (not_lt.2 (ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hy)) (ENNReal.natCast_ne_top _)).le)
  have h1 : ∀ᵐ x ∂μ, F (cellOf n x) =
      ∑ y ∈ s, {x : Vec d | cellOf n x = y}.indicator (fun _ ↦ F y) x := by
    filter_upwards [hae] with x hx
    symm
    refine (Finset.sum_eq_single_of_mem _ hx fun y _ hy ↦ ?_).trans ?_
    · exact Set.indicator_of_notMem (fun h ↦ hy h.symm) _
    · exact Set.indicator_of_mem (s := {z : Vec d | cellOf n z = cellOf n x}) rfl _
  rw [lintegral_congr_ae h1, lintegral_finsetSum _ fun y _ ↦ measurable_const.indicator (hm y),
    hcard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [lintegral_indicator_const (hm y), heq y hy, mul_comm]

/-- Measurable versions of a family of functions which is a.e.-measurable on a finite set of
cells. -/
theorem llpath1_exists_measurable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Nonempty β] {P : Measure Ω} {S : Set (Fin d → ℤ)} (hS : S.Countable)
    {X : (Fin d → ℤ) → Ω → β} (hX : ∀ y ∈ S, AEMeasurable (X y) P) :
    ∃ X' : (Fin d → ℤ) → Ω → β, (∀ y, Measurable (X' y)) ∧ ∀ᵐ ω ∂P, ∀ y ∈ S, X y ω = X' y ω := by
  classical
  refine ⟨fun y ↦ if h : y ∈ S then (hX y h).mk (X y) else fun _ ↦ Classical.arbitrary β,
    fun y ↦ ?_, (ae_ball_iff hS).2 fun y hy ↦ ?_⟩
  · dsimp only
    split_ifs with h
    exacts [(hX y h).measurable_mk, measurable_const]
  · simp only [dite_eq_left hy]
    exact (hX y hy).ae_eq_mk

section Cells

variable (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
  (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) {n m : ℤ}

include hM hc in
/-- A function of the shells and of the cell of `X_0` is a.e. equal, under the joint law, to its
measurable version. -/
theorem llpath1_ae_cells {β : Type*} (hnm : n ≤ m - 2) {X X' : (Fin d → ℤ) → (ℤ → ShellField d) → β}
    (h : ∀ᵐ ω ∂M.P.toMeasure, ∀ y ∈ cellIndex d n (m - 2), X y ω = X' y ω) :
    ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m),
      X (cellOf n (p.2 0)) p.1 = X' (cellOf n (p.2 0)) p.1 := by
  have hpr : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦ (p.1, p.2 0) :=
    measurable_fst.prodMk ((ContinuousMap.measurable_eval 0).comp measurable_snd)
  have h1 : ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m), ∀ y ∈ cellIndex d n (m - 2),
      X y p.1 = X' y p.1 := by
    refine ae_of_ae_map (p := fun ω ↦ ∀ y ∈ cellIndex d n (m - 2), X y ω = X' y ω)
      (f := Prod.fst) measurable_fst.aemeasurable ?_
    have hfst : (Laws.lljoint_law M hd hγ m).map Prod.fst = M.P.toMeasure := by
      have h2 := congrArg (Measure.map Prod.fst) (llpath1_map_start M hM hc hd hγ m)
      rw [Measure.map_map measurable_fst hpr, Measure.map_fst_prod, measure_univ, one_smul] at h2
      exact h2
    rwa [hfst]
  filter_upwards [h1, llpath1_ae_start_mem M hM hc hd hγ m] with p hp hmem
  exact hp _ (gndesc_cellOf_mem hnm hmem)

include hM hc in
/-- `(ω, X) ↦ F(cell of X_0, ω)` is a.e.-measurable under the joint law. -/
theorem llpath1_aemeasurable_cells {β : Type*} [MeasurableSpace β] [Nonempty β] (hnm : n ≤ m - 2)
    {X : (Fin d → ℤ) → (ℤ → ShellField d) → β}
    (hX : ∀ y ∈ cellIndex d n (m - 2), AEMeasurable (X y) M.P.toMeasure) :
    AEMeasurable (fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
      X (cellOf n (p.2 0)) p.1) (Laws.lljoint_law M hd hγ m) := by
  obtain ⟨X', hX', hae⟩ := llpath1_exists_measurable (finite_cellIndex d n (m - 2)).countable hX
  have hu : Measurable fun q : (Fin d → ℤ) × (ℤ → ShellField d) ↦ X' q.1 q.2 :=
    measurable_from_prod_countable_right fun y ↦ hX' y
  exact ⟨_, hu.comp (((gndesc_measurable_cellOf n).comp ((ContinuousMap.measurable_eval 0).comp
    measurable_snd)).prodMk measurable_fst),
    (llpath1_ae_cells M hM hc hd hγ hnm hae)⟩

include hM hc in
/-- The expectation of a nonnegative function of the shells and of the cell of `X_0` is the
expectation of its cell average. -/
theorem llpath1_lintegral_cells (hnm : n ≤ m - 2) {F : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ}
    (hF : ∀ y ∈ cellIndex d n (m - 2), AEMeasurable (F y) M.P.toMeasure) (h0 : ∀ y ω, 0 ≤ F y ω) :
    ∫⁻ p, ENNReal.ofReal (F (cellOf n (p.2 0)) p.1) ∂(Laws.lljoint_law M hd hγ m) =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ F y ω) ∂M.P.toMeasure := by
  obtain ⟨F', hF', hae⟩ :=
    llpath1_exists_measurable (finite_cellIndex d n (m - 2)).countable hF
  have hu : Measurable fun q : (ℤ → ShellField d) × Vec d ↦
      ENNReal.ofReal (F' (cellOf n q.2) q.1) :=
    ((measurable_from_prod_countable_right (f := fun q : (Fin d → ℤ) × (ℤ → ShellField d) ↦
      F' q.1 q.2) fun y ↦ hF' y).comp
      (((gndesc_measurable_cellOf n).comp measurable_snd).prodMk measurable_fst)).ennreal_ofReal
  have hpr : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦ (p.1, p.2 0) :=
    measurable_fst.prodMk ((ContinuousMap.measurable_eval 0).comp measurable_snd)
  rw [lintegral_congr_ae ((llpath1_ae_cells M hM hc hd hγ hnm hae).mono fun p hp ↦
    congrArg ENNReal.ofReal hp), ← lintegral_map hu hpr, llpath1_map_start M hM hc hd hγ m,
    lintegral_prod _ hu.aemeasurable]
  refine lintegral_congr_ae (hae.mono fun ω hω ↦ ?_)
  dsimp only
  rw [llpath1_lintegral_cellOf hnm (fun y ↦ ENNReal.ofReal (F' y ω))]
  have hfin := finite_cellIndex d n (m - 2)
  have := hfin.fintype
  have hne : (Nat.card (cellIndex d n (m - 2))) ≠ 0 := by
    rw [Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow hnm]
    positivity
  rw [cellAvg, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)),
    ENNReal.ofReal_natCast, finsum_eq_sum_of_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ h0 _ _), ENNReal.div_eq_inv_mul]
  congr 1
  rw [Finset.sum_subtype hfin.toFinset (fun x ↦ hfin.mem_toFinset)
    (fun y ↦ ENNReal.ofReal (F' y ω))]
  exact Finset.sum_congr (by congr) fun y _ ↦ by rw [hω y y.2]

end Cells

end LagrangianIntermittency.PathLaw
