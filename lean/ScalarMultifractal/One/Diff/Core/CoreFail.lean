module

public import ScalarMultifractal.One.Diff.Core.GeomFail
public import ScalarMultifractal.One.Diff.Core.LocalFail
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # The core indicator of a super-block (Section 14.2, Steps 5 and 6)

Source: `sections/14b-one.tex:479-484`, `:505-508`. The core event of the super-block `t` is the union of the
geometric event, of the event that more than `M'/8` blocks fail Test 1, and of the event of (B3). The events of the
failures of Test 1 are a general family `E j x`. Test 2 has no event of its own: its shells are bounded by the local
and the coarse derivatives of (B3) and (B4). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField ScalarMultifractal.Cells
open ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

open Classical in
/-- More than `M'/8` blocks `j ∈ J_t` have the event `E j x`. -/
@[expose] def countFail (G : BlockGrid) (E : ℕ → Vec d → Set (ℤ → ShellField d)) (t : ℕ) (x : Vec d) :
    Set (ℤ → ShellField d) :=
  {ω | ((G.blocks t).card : ℝ) / 8 < ((G.blocks t).filter fun j ↦ ω ∈ E j x).card}

/-- `{Y^core_t = 1}`. -/
@[expose] def coreFail [NeZero d] (M : ABKModel d) (γ : ℝ) (G : BlockGrid) (v : ℝ)
    (E : ℕ → Vec d → Set (ℤ → ShellField d)) (t : ℕ) (x : Vec d) : Set (ℤ → ShellField d) :=
  geomFail G t x ∪ (countFail G E t x ∪ localFail M γ G v t x)

section

variable [NeZero d] {M : ABKModel d} {γ v : ℝ} {G : BlockGrid} {E : ℕ → Vec d → Set (ℤ → ShellField d)}

theorem coreFail_congr
    (hE : ∀ t, ∀ j ∈ G.blocks t, ∀ x y, cellOf (G.buf t) x = cellOf (G.buf t) y → E j x = E j y)
    (t : ℕ) (x y : Vec d) (h : cellOf (G.buf t) x = cellOf (G.buf t) y) :
    coreFail M γ G v E t x = coreFail M γ G v E t y := by
  classical
  have h1 : countFail G E t x = countFail G E t y := by
    ext ω
    have h2 : ((G.blocks t).filter fun j ↦ ω ∈ E j x) = (G.blocks t).filter fun j ↦ ω ∈ E j y :=
      Finset.filter_congr fun j hj ↦ by rw [hE t j hj x y h]
    rw [countFail, countFail, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h2]
  rw [coreFail, coreFail, geomFail_congr G t h, localFail_congr M γ G v t h, h1]

omit [NeZero d] in
private theorem measurableSet_countFail_of {t : ℕ} {x : Vec d} {m : MeasurableSpace (ℤ → ShellField d)}
    (hE : ∀ j ∈ G.blocks t, MeasurableSet (E j x)) : MeasurableSet (countFail G E t x) := by
  classical
  exact measurableSet_lt measurable_const (measurable_from_nat.comp (measurable_card_filter (G.blocks t) hE))

private theorem indicator_union_le {Ω : Type*} (A B : Set Ω) (ω : Ω) :
    (A ∪ B).indicator (1 : Ω → ℝ≥0∞) ω ≤ A.indicator 1 ω + B.indicator 1 ω := by
  by_cases hA : ω ∈ A
  · rw [Set.indicator_of_mem (Set.mem_union_left B hA), Set.indicator_of_mem hA]; exact le_self_add
  · by_cases hB : ω ∈ B
    · rw [Set.indicator_of_mem (Set.mem_union_right A hB), Set.indicator_of_mem hB]; exact le_add_self
    · rw [Set.indicator_of_notMem fun h ↦ h.elim hA hB]; exact zero_le

private theorem measurableSet_coreFail_of {t : ℕ} {x : Vec d} {m : MeasurableSpace (ℤ → ShellField d)}
    (hE : ∀ j ∈ G.blocks t, MeasurableSet (E j x)) (hl : MeasurableSet (localFail M γ G v t x)) :
    MeasurableSet (coreFail M γ G v E t x) :=
  (measurableSet_geomFail G t x m).union ((measurableSet_countFail_of hE).union hl)

theorem measurableSet_coreFail_exterior {t : ℕ} {x : Vec d}
    (hE : ∀ j ∈ G.blocks t, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (E j x)) :
    MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (coreFail M γ G v E t x) :=
  @measurableSet_coreFail_of d _ M γ v G E t x (_) hE (measurableSet_localFail_exterior M γ G v t x)

theorem measurableSet_coreFail_interior (hs1 : 1 ≤ G.s₁) (hs : G.s₁ ≤ G.M) {t : ℕ} {x : Vec d}
    (hE : ∀ j ∈ G.blocks t,
      MeasurableSet[sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1))] (E j x)) :
    MeasurableSet[sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1))]
      (coreFail M γ G v E t x) :=
  @measurableSet_coreFail_of d _ M γ v G E t x (_) hE (measurableSet_localFail_interior M γ G hs1 hs v t x)

/-- **The count of the core event**, display `14b-one.tex:505-508`: the sum over the cells `I` of `U` is at most
`4 · 3^{dMH} e^{-M/2}`. -/
theorem sum_coreFail_le
    (hE : ∀ t, ∀ j ∈ G.blocks t, ∀ x y, cellOf (G.buf t) x = cellOf (G.buf t) y → E j x = E j y)
    (hE' : ∀ t x, ∀ j ∈ G.blocks t, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (E j x))
    (hs1 : 1 ≤ G.s₁) {t : ℕ} {z : Fin d → ℤ}
    (hg : ∫⁻ ω, ∑ I ∈ cubeCells z (G.top t - 2) (G.top t - 2 - (G.M * G.H : ℕ)) (by lia),
        (cellFail (geomFail G) t I).indicator 1 ω ∂completedLaw M ≤
      ENNReal.ofReal ((3 : ℝ) ^ (d * (G.M * G.H : ℕ) : ℝ) * Real.exp (-(3 * G.M))))
    (hc : ∀ x, completedLaw M (countFail G E t x) ≤ ENNReal.ofReal (Real.exp (-(G.M / 2))))
    (hl : ∀ x, completedLaw M (localFail M γ G v t x) ≤ ENNReal.ofReal (2 * Real.exp (-(G.M / 2)))) :
    ∫⁻ ω, ∑ I ∈ cubeCells z (G.top t - 2) (G.top t - 2 - (G.M * G.H : ℕ)) (by lia),
        (cellFail (coreFail M γ G v E) t I).indicator 1 ω ∂completedLaw M ≤
      ENNReal.ofReal (4 * (3 : ℝ) ^ (d * (G.M * G.H : ℕ) : ℝ) * Real.exp (-(G.M / 2))) := by
  set L := G.top t - 2
  set N := G.M * G.H with hN
  have hle : L - (N : ℤ) ≤ L := by lia
  have hLb : L - (N : ℤ) ≤ G.buf t := by
    have h1 := G.top_succ_add_le hs1 t
    have h2 : L - (N : ℤ) = G.top (t + 1) - 2 := by simp only [L, N, BlockGrid.top]; push_cast; ring
    lia
  set R : Vec d → Set (ℤ → ShellField d) := fun x ↦ countFail G E t x ∪ localFail M γ G v t x with hR
  -- the cells have centres
  have hcentre (I : Set (Vec d)) : ∃ x, I ∈ cubeCells z L (L - (N : ℤ)) hle →
      cellFail (geomFail G) t I = geomFail G t x ∧ cellFail (coreFail M γ G v E) t I = coreFail M γ G v E t x := by
    by_cases hI : I ∈ cubeCells z L (L - (N : ℤ)) hle
    · obtain ⟨y, -, rfl⟩ := mem_cubeCells.1 hI
      obtain ⟨u, hu⟩ : ∃ u, latticePt L z + latticePt (L - N) y = latticePt (L - N) u :=
        ⟨_, latticePt_add_latticePt hle z y⟩
      refine ⟨latticePt (L - N) u, fun _ ↦ ?_⟩
      rw [hu]
      exact ⟨cellFail_eq (G := G) (fun t _ _ h ↦ geomFail_congr G t h) hLb (TwoLevel.twoRem_centre_mem_cube _ _),
        cellFail_eq (G := G) (coreFail_congr hE) hLb (TwoLevel.twoRem_centre_mem_cube _ _)⟩
    · exact ⟨0, fun h ↦ absurd h hI⟩
  choose c hcI using hcentre
  have hRm (x : Vec d) : MeasurableSet[completedSigma M] (R x) := by
    have h2 (S : Set (ℤ → ShellField d)) := exterior_le_completedSigma M (G.buf t)
      (cube (cellCentre (G.buf t) x) (G.buf t)) S
    exact @MeasurableSet.union _ (completedSigma M) _ _
      (@measurableSet_countFail_of d G E t x (completedSigma M) fun j hj ↦ h2 _ (hE' t x j hj))
      (h2 _ (measurableSet_localFail_exterior M γ G v t x))
  have hRP (x : Vec d) : completedLaw M (R x) ≤ ENNReal.ofReal (3 * Real.exp (-(G.M / 2))) := by
    refine (measure_union_le _ _).trans ((add_le_add (hc x) (hl x)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hRi (x : Vec d) : ∫⁻ ω, (R x).indicator 1 ω ∂completedLaw M ≤ ENNReal.ofReal (3 * Real.exp (-(G.M / 2))) :=
    (@lintegral_indicator_one _ (completedSigma M) (completedLaw M) _ (hRm x)).trans_le (hRP x)
  have hcard : ((cubeCells z L (L - (N : ℤ)) hle).card : ℝ) = (3 : ℝ) ^ (d * N : ℝ) := by
    rw [card_cubeCells, show (L - (L - (N : ℤ))).toNat = N by lia, ← Nat.cast_mul, Real.rpow_natCast]
    push_cast; rfl
  have hpt (ω : ℤ → ShellField d) : ∑ I ∈ cubeCells z L (L - (N : ℤ)) hle,
      (cellFail (coreFail M γ G v E) t I).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞) ω ≤
      ∑ I ∈ cubeCells z L (L - (N : ℤ)) hle, (cellFail (geomFail G) t I).indicator 1 ω +
        ∑ I ∈ cubeCells z L (L - (N : ℤ)) hle, (R (c I)).indicator 1 ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I hI ↦ ?_
    rw [(hcI I hI).1, (hcI I hI).2]
    exact indicator_union_le _ _ ω
  have hm (I : Set (Vec d)) : Measurable[completedSigma M] fun ω ↦
      (R (c I)).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞) ω := by
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    exact (measurable_one (α := ℝ≥0∞)).indicator (hRm (c I))
  have hms : Measurable[completedSigma M] fun ω ↦ ∑ I ∈ cubeCells z L (L - (N : ℤ)) hle,
      (R (c I)).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞) ω := by
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    exact Finset.measurable_sum _ fun I _ ↦ hm I
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ hms,
    lintegral_finsetSum _ fun I _ ↦ hm I]
  refine (add_le_add hg (Finset.sum_le_sum fun I _ ↦ hRi (c I))).trans ?_
  rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, hcard,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-(3 * G.M : ℝ)) ≤ Real.exp (-(G.M / 2)) :=
    Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) G.M])
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (3 : ℝ) ^ (d * N : ℝ) by positivity)
  linarith

end

end ScalarMultifractal.One.Diff.Core
