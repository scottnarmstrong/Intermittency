module

public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Levels.Parent.Viscous
public import ScalarMultifractal.One.Diff.Core.Weight
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Family
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Replacement.Setup
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Inviscid.Balance.Rigid.Avg
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # The weighted trace as a sum over cells (Section 14.2, Step 6)

Source: `sections/14b-one.tex:492-502, 511, 521`. The integral over `A_* = □_{-2}` of a function which is
constant on the cells of a scale is a sum over these cells. The annuli of the scale `i` around the centres of
the cells of scale `L` cover each point at most `3^{d(i-L+2)}` times. The weighted trace of `n + 1`
super-blocks is that of `n` super-blocks plus the contribution of the new one. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

theorem viscousMeasure_absolutelyContinuous [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) :
    viscousMeasure M ω none ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [viscousMeasure, Measure.finsetSum_apply]
  exact Finset.sum_eq_zero fun a _ ↦ (withDensity_absolutelyContinuous _ _).trans
    Measure.absolutelyContinuous_restrict hs

/-- The integral over a lattice cube is the sum of the integrals over its cells. -/
theorem setLIntegral_eq_sum_cells {μ : Measure (Vec d)} (hμ : μ ≪ volume) {n k : ℤ} (h : n ≤ k) (x : Vec d)
    (f : Vec d → ℝ≥0∞) :
    ∫⁻ y in cube x k, f y ∂μ =
      ∑ z ∈ (finite_cellIndex d n k).toFinset, ∫⁻ y in cube (x + latticePt n z) n, f y ∂μ := by
  obtain ⟨h1, -, h3⟩ := cube_cellPartition h x
  rw [setLIntegral_congr (hμ.ae_eq h3), ← lintegral_biUnion_finset _ fun z _ ↦ measurableSet_cube _ _]
  · simp only [Set.Finite.mem_toFinset]; rfl
  · rw [Set.Finite.coe_toFinset]; exact h1

/-- The annuli of the scale `L + n` around the points of the lattice of scale `L` overlap at most `3^{d(n+2)}`
times. -/
theorem sum_setLIntegral_annulus_le (μ : Measure (Vec d)) (Z : Finset (Fin d → ℤ)) (L : ℤ) (n : ℕ)
    (f : Vec d → ℝ≥0∞) (hf : Measurable f) :
    ∑ z ∈ Z, ∫⁻ y in exreplAnnulus (latticePt L z) (L + n), f y ∂μ ≤
      ENNReal.ofReal ((3 : ℝ) ^ (d * (n + 2))) * ∫⁻ y, f y ∂μ := by
  classical
  have hm (z : Fin d → ℤ) : MeasurableSet (exreplAnnulus (latticePt L z) (L + n)) :=
    (isOpen_exreplAnnulus _ _).measurableSet
  simp only [← lintegral_indicator (hm _)]
  rw [← lintegral_finsetSum _ fun z _ ↦ hf.indicator (hm z), ← lintegral_const_mul _ hf]
  refine lintegral_mono fun y ↦ ?_
  obtain ⟨s, hs, hsm⟩ := exists_finset_lattice_near 0 y (zpow_pos three_pos L : (0 : ℝ) < 3 ^ L) (3 ^ (n + 1))
  have hcard : (Z.filter fun z ↦ y ∈ exreplAnnulus (latticePt L z) (L + n)).card ≤ 3 ^ (d * (n + 2)) := by
    refine (Finset.card_le_card fun z hz ↦ hsm z ?_).trans (hs.le.trans ?_)
    · have h1 := (Finset.mem_filter.1 hz).2.2
      rw [zero_add, norm_sub_rev]
      change ‖y - latticePt L z‖ ≤ _
      rw [zpow_add₀ three_ne_zero, zpow_natCast] at h1
      push_cast
      rw [pow_succ]
      have h2 : (0 : ℝ) < (3 : ℝ) ^ L * 3 ^ n := by positivity
      linarith
    · rw [mul_comm d, pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have := Nat.one_le_pow (n + 1) 3 (by norm_num)
      rw [pow_succ 3 (n + 1)]; lia
  calc _ = ∑ z ∈ Z.filter (fun z ↦ y ∈ exreplAnnulus (latticePt L z) (L + n)), f y := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ ↦ Set.indicator_apply _ _ _
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
        gcongr
        exact_mod_cast hcard

/-- `∫_{A_*} ∏_{t<n} (1 + a Ỹ_t) dτ_ν`, the weighted trace of the first `n` super-blocks. -/
@[expose] noncomputable def coreTrace [NeZero d] (M : ABKModel d) (a : ℝ≥0∞) (G : BlockGrid) (d₁ : ℕ)
    (F : ℕ → Vec d → Set (ℤ → ShellField d)) (n : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∫⁻ x in cube 0 (-2), coreWeight a G d₁ F n x ω ∂viscousMeasure M ω none

/-- The event that the super-block `t` fails for the cell `I`. -/
@[expose] def cellFail (F : ℕ → Vec d → Set (ℤ → ShellField d)) (t : ℕ) (I : Set (Vec d)) :
    Set (ℤ → ShellField d) := {ω | ∃ x ∈ I, ω ∈ F t x}

variable {G : BlockGrid} {d₁ : ℕ} {F : ℕ → Vec d → Set (ℤ → ShellField d)} {a : ℝ≥0∞}

/-- All points of a cell of scale at most `n_t` have the same failures. -/
theorem cellFail_eq (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) {t : ℕ} {L : ℤ}
    (hL : L ≤ G.buf t) {z : Fin d → ℤ} {x : Vec d} (hx : x ∈ cube (latticePt L z) L) :
    cellFail F t (cube (latticePt L z) L) = F t x := by
  ext ω
  refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun h ↦ ⟨x, hx, h⟩⟩
  rwa [hF t x y (ivbal_cellOf_mono hL ((cellOf_eq_of_mem hx).trans (cellOf_eq_of_mem hy).symm))]

/-- The weight is constant on the cells of scale at most the last buffer scale. -/
theorem coreWeight_eq_centre (hs : G.s₁ ≤ G.M) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) {n : ℕ} {L : ℤ}
    (hL : ∀ t < n, L ≤ G.buf t) {z : Fin d → ℤ} {x : Vec d} (hx : x ∈ cube (latticePt L z) L) :
    coreWeight a G d₁ F n x = coreWeight a G d₁ F n (latticePt L z) :=
  coreWeight_congr hs hs1 hF fun t ht ↦ ivbal_cellOf_mono (hL t ht)
    ((cellOf_eq_of_mem hx).trans (cellOf_eq_of_mem (Cells.latticePt_mem_cube L z)).symm)

/-- The weighted trace as a sum over the cells of `A_*`. -/
theorem coreTrace_eq_sum [NeZero d] (M : ABKModel d) (hs : G.s₁ ≤ G.M) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) {n : ℕ} {L : ℤ}
    (hL2 : L ≤ -2) (hL : ∀ t < n, L ≤ G.buf t) (ω : ℤ → ShellField d) :
    coreTrace M a G d₁ F n ω = ∑ z ∈ (finite_cellIndex d L (-2)).toFinset,
      coreWeight a G d₁ F n (latticePt L z) ω * viscousMeasure M ω none (cube (latticePt L z) L) := by
  rw [coreTrace, setLIntegral_eq_sum_cells (viscousMeasure_absolutelyContinuous M ω) hL2]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [zero_add, ← setLIntegral_const]
  exact setLIntegral_congr_fun (measurableSet_cube _ _) fun x hx ↦
    congrFun (coreWeight_eq_centre hs hs1 hF hL hx) ω

/-- **The new super-block** (Step 6): the weighted trace of `n + 1` super-blocks. -/
theorem coreTrace_succ [NeZero d] (M : ABKModel d) (hs : G.s₁ ≤ G.M) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) (n : ℕ) {L : ℤ} {N : ℕ}
    (hL : L = G.top n - 2) (hN : N = G.M * G.H) (ω : ℤ → ShellField d) :
    coreTrace M a G d₁ F (n + 1) ω = coreTrace M a G d₁ F n ω + a *
      ∑ z ∈ (finite_cellIndex d L (-2)).toFinset, coreWeight a G d₁ F n (latticePt L z) ω *
        {_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω *
          ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I *
            (cellFail F n I).indicator 1 ω := by
  have hNb : L - N ≤ G.buf n := by
    have h1 := G.top_succ_add_le hs1 n
    have h2 : G.top (n + 1) = G.top n - N := by rw [hN, BlockGrid.top, BlockGrid.top]; push_cast; ring
    lia
  have hL2 : L ≤ -2 := by
    have : (0 : ℤ) ≤ n * G.M * G.H := by positivity
    rw [hL, BlockGrid.top]; lia
  have hLb : ∀ t < n, L ≤ G.buf t := fun t ht ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    have h1 := G.top_succ_add_le hs1 m
    have h2 := G.buf_antitone (show t ≤ m by lia)
    lia
  have hdis (I : Set (Vec d)) (hI : ∃ y, cube (latticePt (L - N) y) (L - N) = I) (z : Fin d → ℤ)
      (hIz : I ⊆ cube (latticePt L z) L) :
      ∫⁻ x in I, coreWeight a G d₁ F (n + 1) x ω ∂viscousMeasure M ω none =
        coreWeight a G d₁ F n (latticePt L z) ω * viscousMeasure M ω none I + a *
          (coreWeight a G d₁ F n (latticePt L z) ω * {_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω *
            (viscousMeasure M ω none I * (cellFail F n I).indicator 1 ω)) := by
    obtain ⟨y, rfl⟩ := hI
    have hpt : ∀ x ∈ cube (latticePt (L - N) y) (L - N), coreWeight a G d₁ F (n + 1) x ω =
        coreWeight a G d₁ F n (latticePt L z) ω * (1 + a * ({_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω *
          (cellFail F n (cube (latticePt (L - N) y) (L - N))).indicator 1 ω)) := fun x hx ↦ by
      have h1 : coreWeight a G d₁ F n x = coreWeight a G d₁ F n (latticePt L z) :=
        coreWeight_eq_centre hs hs1 hF hLb (hIz hx)
      have h2 : deepMask G d₁ n x ↔ deepMask G d₁ n (latticePt L z) := by
        refine deepMask_congr hs1 ?_
        rw [← hL]
        exact (cellOf_eq_of_mem (hIz hx)).trans (cellOf_eq_of_mem (Cells.latticePt_mem_cube L z)).symm
      have h3 : coreWeight a G d₁ F (n + 1) x ω = coreWeight a G d₁ F n x ω *
          (1 + a * (maskedFail G d₁ F n x).indicator 1 ω) := Finset.prod_range_succ _ _
      rw [h3, h1, cellFail_eq hF hNb hx]
      congr 3
      by_cases h4 : deepMask G d₁ n (latticePt L z) <;> by_cases h5 : ω ∈ F n x <;>
        simp [maskedFail, h2, h4, h5]
    rw [setLIntegral_congr_fun (measurableSet_cube _ _) hpt, setLIntegral_const]
    ring
  have hcell (z : Fin d → ℤ) : ∫⁻ x in cube (latticePt L z) L, coreWeight a G d₁ F (n + 1) x ω
      ∂viscousMeasure M ω none = coreWeight a G d₁ F n (latticePt L z) ω *
        viscousMeasure M ω none (cube (latticePt L z) L) + a * (coreWeight a G d₁ F n (latticePt L z) ω *
          {_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω *
          ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I * (cellFail F n I).indicator 1 ω) := by
    have h1 (f : Vec d → ℝ≥0∞) : ∫⁻ x in cube (latticePt L z) L, f x ∂viscousMeasure M ω none =
        ∑ I ∈ cubeCells z L (L - N) (by lia), ∫⁻ x in I, f x ∂viscousMeasure M ω none := by
      rw [setLIntegral_eq_sum_cells (viscousMeasure_absolutelyContinuous M ω) (show L - (N : ℤ) ≤ L by lia),
        Cells.sum_cubeCells]
    have h2 := h1 fun _ ↦ 1
    simp only [setLIntegral_one] at h2
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    obtain ⟨y, hy, hyz⟩ := Cells.mem_cubeCells_iff_subset.1 hI
    exact hdis I ⟨y, hy⟩ z hyz
  rw [coreTrace_eq_sum M hs hs1 hF hL2 hLb, coreTrace,
    setLIntegral_eq_sum_cells (viscousMeasure_absolutelyContinuous M ω) hL2, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [zero_add, hcell]

/-- The weighted trace is measurable. -/
theorem measurable_coreTrace [NeZero d] (M : ABKModel d) (hs : G.s₁ ≤ G.M) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y)
    (hFm : ∀ t x, MeasurableSet[completedSigma M] (F t x)) (n : ℕ) :
    Measurable[completedSigma M] (coreTrace M a G d₁ F n) := by
  let L : ℤ := min (-2) (G.buf n)
  have h1 : coreTrace M a G d₁ F n = fun ω ↦ _ := funext fun ω ↦ coreTrace_eq_sum M hs hs1 hF (L := L)
    (min_le_left _ _) (fun t ht ↦ (min_le_right _ _).trans (G.buf_antitone ht.le)) ω
  rw [h1]
  refine Finset.measurable_fun_sum (m := completedSigma M) _ fun z hz ↦ Measurable.mul ?_ ?_
  · refine Finset.measurable_fun_prod (m := completedSigma M) _ fun t _ ↦ ?_
    have h2 := hFm t (latticePt L z)
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    exact measurable_const.add (measurable_const.mul
      ((measurable_one (α := ℝ≥0∞)).indicator ((MeasurableSet.const _).inter h2)))
  · refine measurable_viscousMeasure M (measurableSet_cube _ _) ?_
    have h2 := (cube_cellPartition (min_le_left _ _ : L ≤ -2) (0 : Vec d)).2.1 z
      ((Set.Finite.mem_toFinset _).1 hz)
    rw [zero_add] at h2
    exact h2.trans (TwoLevel.chainA_cube_subset 0 (by norm_num))

end ScalarMultifractal.One.Diff.Core
