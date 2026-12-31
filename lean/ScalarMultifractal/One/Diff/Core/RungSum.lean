module

public import ScalarMultifractal.One.Diff.Core.LadderStep
public import ScalarMultifractal.One.Diff.Core.TraceSum
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Maximal.Sigma
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Genealogy.Split.Start.Geom
import QuenchedIntermittency.Moments.Window.Spatial.Det
import ScalarMultifractal.One.Blocks.Scales
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Diff.Core.ShellSizes
import ScalarMultifractal.One.Diff.Moments.Annulus
import ScalarMultifractal.One.Diff.Moments.Shells

/-! # The sums over the cells for the rungs `j ≥ 1` (Section 14.2, Step 6)

Source: `sections/14b-one.tex:516-529`. For the event that the rung `j` is the first good one, the weight is
reduced to that of the last super-block `t̂ ≤ n - j` with a deep mask; the cells are summed with the overlap
of the annuli. For the event that all the rungs are bad the Cauchy-Schwarz inequality is used. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ} {G : BlockGrid} {d₁ : ℕ} {F : ℕ → Vec d → Set (ℤ → ShellField d)} {a : ℝ≥0∞}

theorem viscousMeasure_univ [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) :
    viscousMeasure M ω none Set.univ = viscousMeasure M ω none (cube 0 0) := by
  rw [viscousMeasure, Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [slopeViscousMeasure, withDensity_apply _ .univ, withDensity_apply _ (measurableSet_cube _ _),
    Measure.restrict_univ, Measure.restrict_restrict (measurableSet_cube _ _), Set.inter_self]

/-- The weight is measurable in the point. -/
theorem measurable_coreWeight_point (hs : G.s₁ ≤ G.M) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) (n : ℕ) (ω : ℤ → ShellField d) :
    Measurable fun x ↦ coreWeight a G d₁ F n x ω := by
  have h1 : (fun x ↦ coreWeight a G d₁ F n x ω) =
      (fun z ↦ coreWeight a G d₁ F n (latticePt (G.buf n) z) ω) ∘ cellOf (G.buf n) := funext fun x ↦
    congrFun (coreWeight_congr hs hs1 hF fun t ht ↦ (gnsplit_cellOf_cellOf (G.buf_antitone ht.le) x).symm) ω
  rw [h1]
  exact (measurable_of_countable _).comp (gnsplit_measurable_cellOf _)

theorem BlockGrid.top_le (G : BlockGrid) (n : ℕ) : G.top n ≤ 0 := by
  have : (0 : ℤ) ≤ n * G.M * G.H := by positivity
  rw [BlockGrid.top]; lia

/-- The weight at the centre times the trace of the annulus is at most the weighted trace of the annulus. -/
theorem coreWeight_mul_le [NeZero d] (M : ABKModel d) (hs : G.s₁ ≤ G.M) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) {t n : ℕ} (htn : t + 1 ≤ n)
    {x : Vec d} (hx : x ∈ cube 0 (-2)) (ht : deepMask G d₁ (t + 1) x) {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAx : A ⊆ cube x (G.top (t + 1) + d₁ + 5)) (ω : ℤ → ShellField d) :
    coreWeight a G d₁ F (t + 1) x ω * viscousMeasure M ω none A ≤
      ∫⁻ y in A, (cube 0 (-2)).indicator (fun y ↦ coreWeight a G d₁ F n y ω) y ∂viscousMeasure M ω none := by
  have hb : G.buf t ≤ -2 := by have := G.buf_le_top (t := t) hs; have := G.top_le t; lia
  have h0 : cube (cellCentre (G.buf t) x) (G.buf t) ⊆ cube 0 (-2) := by
    refine (Blocks.cube_cellOf_subset hb x).trans_eq ?_
    have h1 : latticePt (-2) (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
    rw [cellOf_eq_of_mem (z := 0) (by rwa [h1]), h1]
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hA fun y hy ↦ ?_
  rw [Set.indicator_of_mem (h0 (cube_subset_of_deepMask ht (hAx hy))),
    coreWeight_eq_of_mem hs hs1 hF ht (hAx hy)]
  exact coreWeight_mono htn y ω

/-- `G_top` is measurable for `𝒢` of a rung below `i_top`. -/
theorem measurableSet_topEvent (M : ABKModel d) (γ c₂ : ℝ) (C₀ r m : ℕ) (x : Vec d) {i : ℤ}
    (hi : i ≤ topScale d₁ C₀ r) : MeasurableSet[ladderSigma M d₁ x i] (topEvent (d := d) γ c₂ d₁ C₀ r m) := by
  have h1 := (measurable_exprojShellPsi M γ (cube_isDomain (0 : Vec d) 0).2.1 (topScale d₁ C₀ r - d₁) 0).mono
    (le_sup_left.trans (exmax_sigma_le M (show i - (d₁ : ℤ) ≤ topScale d₁ C₀ r - d₁ by lia)
      (Set.empty_subset (cube x i)ᶜ))) le_rfl
  let : MeasurableSpace (ℤ → ShellField d) := ladderSigma M d₁ x i
  exact measurableSet_le h1 measurable_const

/-- On `G_top` the shells of the last rung are small. -/
theorem ladderShell_le_of_topEvent {γ c₂ : ℝ} {C₀ r m : ℕ} {x : Vec d} (hx : cube x (topScale d₁ C₀ r + 2) ⊆ cube 0 0)
    {ω : ℤ → ShellField d} (hω : ω ∈ topEvent (d := d) γ c₂ d₁ C₀ r m) :
    ladderShell γ d₁ x (topScale d₁ C₀ r) ω ≤ shellThreshold c₂ m := by
  refine le_trans (b := topShellSum γ d₁ C₀ r ω) ?_ hω
  unfold ladderShell topShellSum exprojShellPsi
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (exprojShellSize_mono γ hx (cube_isDomain 0 0).2.1 k ω) (by positivity)

theorem latticePt_mem_of_mem {L k : ℤ} {z : Fin d → ℤ} (hz : z ∈ (finite_cellIndex d L k).toFinset) :
    latticePt L z ∈ cube (0 : Vec d) k := by
  have h := (TwoLevel.two_window_grid_centre_mem_iff (z := (0 : Vec d))).2 ((Set.Finite.mem_toFinset _).1 hz)
  rwa [zero_add] at h

/-- The cubes of the rungs of a cell near `A_*` lie in the unit cube. -/
theorem cube_rung_subset {x : Vec d} (hx : ‖x‖ ≤ 1 / 4) {i : ℤ} (hi : i ≤ -3) : cube x (i + 2) ⊆ cube 0 0 := by
  have h := cube_subset_unit_of_half (L := i - 2) (d₁ := 0) hx (by push_cast; lia)
  rwa [Nat.cast_zero, add_zero, sub_add_cancel] at h

theorem cube_subset_unit {x : Vec d} (hx : x ∈ cube 0 (-2)) {i : ℤ} (hi : i ≤ -3) : cube x (i + 2) ⊆ cube 0 0 := by
  have h1 := mem_cube_iff_norm_sub_lt.1 hx
  rw [sub_zero] at h1
  exact cube_rung_subset (by norm_num at h1; linarith) hi

/-- The event that the rung `j` is the first good one. -/
@[expose] def firstGood [NeZero d] (M : ABKModel d) (γ : ℝ) (d₁ : ℕ) (x : Vec d) (l : ℤ) (Ke Kh : ℝ)
    (j : ℕ) : Set (ℤ → ShellField d) :=
  {ω | ω ∈ goodRung M γ d₁ x Ke Kh (rung l d₁ j) ∧ ∀ m < j, ω ∉ goodRung M γ d₁ x Ke Kh (rung l d₁ m)}

/-- The bound of the ladder for the rung `j`, summed over the cells `U` of `A_*`. The constant `κ` is the one
of the ladder at the rung `j`. -/
theorem sum_firstGood_le [NeZero d] {γ c₂ Ke Kh : ℝ} {κ : ℝ≥0∞} (M : ABKModel d) (ha : a ≠ ∞) (hs : G.s₁ ≤ G.M)
    (hs1 : 1 ≤ G.s₁) (hMH : d₁ + 4 ≤ G.M * G.H)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y)
    (hFm : ∀ t x, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (F t x))
    (n : ℕ) {j : ℕ} {L : ℤ} (hL : L = G.top n - 2) (hj : rung (G.top n) d₁ j ≤ topScale d₁ (d₁ + 4) G.r)
    (hκ : ∀ x ∈ cube (0 : Vec d) (-2), ∀ W : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[ladderSigma M d₁ x (rung (G.top n) d₁ j)] W →
      ∫⁻ ω, W ω * (firstGood M γ d₁ x (G.top n) Ke Kh j).indicator 1 ω *
          viscousMeasure M ω none (cube x (rung (G.top n) d₁ j)) ∂completedLaw M ≤
        κ * ∫⁻ ω, W ω * viscousMeasure M ω none (exreplAnnulus x (rung (G.top n) d₁ j)) ∂completedLaw M) :
    ∑ z ∈ (finite_cellIndex d L (-2)).toFinset, ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreWeight a G d₁ F n (latticePt L z) ω *
        (firstGood M γ d₁ (latticePt L z) (G.top n) Ke Kh j).indicator 1 ω *
          viscousMeasure M ω none (cube (latticePt L z) (rung (G.top n) d₁ j)) ∂completedLaw M ≤
      (1 + a) ^ (1 + j) * κ * ENNReal.ofReal ((3 : ℝ) ^ (d * (d₁ + (d₁ + 4) * j + 4))) *
        ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
          (coreTrace M a G d₁ F n ω + viscousMeasure M ω none (cube 0 0)) ∂completedLaw M := by
  classical
  set E := topEvent (d := d) γ c₂ d₁ (d₁ + 4) G.r G.M
  set i := rung (G.top n) d₁ j with hi
  have hi3 : i ≤ -3 := hj.trans ((eq_topScale_iff (by lia) _).1 rfl).2.1
  let g (ω : ℤ → ShellField d) : Vec d → ℝ≥0∞ := (cube 0 (-2)).indicator fun y ↦ coreWeight a G d₁ F n y ω
  have hg (ω) : Measurable (g ω) := (measurable_coreWeight_point hs hs1 hF n ω).indicator (measurableSet_cube _ _)
  have hterm (z : Fin d → ℤ) (hz : z ∈ (finite_cellIndex d L (-2)).toFinset) :
      ∫⁻ ω, E.indicator 1 ω * coreWeight a G d₁ F n (latticePt L z) ω *
        (firstGood M γ d₁ (latticePt L z) (G.top n) Ke Kh j).indicator 1 ω *
          viscousMeasure M ω none (cube (latticePt L z) i) ∂completedLaw M ≤
      (1 + a) ^ (1 + j) * κ * ∫⁻ ω, E.indicator 1 ω *
        ∫⁻ y in exreplAnnulus (latticePt L z) i, (g ω y + 1) ∂viscousMeasure M ω none ∂completedLaw M := by
    set x := latticePt L z
    have hx : x ∈ cube (0 : Vec d) (-2) := latticePt_mem_of_mem hz
    set t := Nat.findGreatest (fun t ↦ deepMask G d₁ t x) (n - j) with ht
    have htn : t ≤ n - j := Nat.findGreatest_le _
    have htd : deepMask G d₁ t x := Nat.findGreatest_spec (P := fun t ↦ deepMask G d₁ t x) (Nat.zero_le _) trivial
    have hW : coreWeight a G d₁ F n x ≤ fun ω ↦ (1 + a) ^ (1 + j) * coreWeight a G d₁ F t x ω := fun ω ↦
      (coreWeight_le_mul x ω htn (Nat.sub_le _ _) fun s hs1 hs2 ↦ Nat.findGreatest_is_greatest hs1 hs2).trans
        (mul_le_mul_left (pow_le_pow_right₀ le_self_add (by lia)) _)
    have hitop (h : 1 ≤ t) : i ≤ G.top t + d₁ := by
      have h1 : ((t + j : ℕ) : ℤ) * (G.M * G.H) ≤ n * (G.M * G.H) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by lia : t + j ≤ n)) (by positivity)
      have h2 : (j : ℤ) * (d₁ + 4) ≤ j * (G.M * G.H) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hMH) (by positivity)
      rw [hi, rung, BlockGrid.top, BlockGrid.top]
      push_cast at h1
      linarith
    have hWm : Measurable[ladderSigma M d₁ x i] fun ω ↦ E.indicator 1 ω * coreWeight a G d₁ F t x ω := by
      refine Measurable.mul ?_ ?_
      · have h1 := measurableSet_topEvent M γ c₂ (d₁ + 4) G.r G.M x hj
        let : MeasurableSpace (ℤ → ShellField d) := ladderSigma M d₁ x i
        exact (measurable_one (α := ℝ≥0∞)).indicator h1
      · rcases Nat.eq_zero_or_pos t with h | h
        · rw [h]
          exact @measurable_const _ _ _ (ladderSigma M d₁ x i) 1
        · exact measurable_coreWeight M hs1 hFm htd (hitop h)
    have hκm : κ * ∫⁻ ω, E.indicator 1 ω * coreWeight a G d₁ F t x ω *
        viscousMeasure M ω none (exreplAnnulus x i) ∂completedLaw M ≤ κ * ∫⁻ ω, E.indicator 1 ω *
          ∫⁻ y in exreplAnnulus x i, (g ω y + 1) ∂viscousMeasure M ω none ∂completedLaw M := by
      refine mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, ← setLIntegral_const]
        exact lintegral_mono fun y ↦ (Finset.prod_range_zero _).trans_le le_add_self
      · obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by lia⟩
        rw [ht'] at htd hitop ⊢
        exact (coreWeight_mul_le M hs hs1 hF (n := n) (by lia) hx htd (isOpen_exreplAnnulus x i).measurableSet
          ((exreplAnnulus_subset x i).trans (TwoLevel.chainA_cube_subset x (by have := hitop (by lia); lia)))
          ω).trans (lintegral_mono fun y ↦ le_self_add)
    refine (lintegral_mono fun ω ↦ mul_le_mul_left (mul_le_mul_left (mul_le_mul_right (hW ω) _) _) _).trans ?_
    calc _ = (1 + a) ^ (1 + j) * ∫⁻ ω, E.indicator 1 ω * coreWeight a G d₁ F t x ω *
          (firstGood M γ d₁ x (G.top n) Ke Kh j).indicator 1 ω *
            viscousMeasure M ω none (cube x i) ∂completedLaw M := by
          rw [← lintegral_const_mul' _ _ (by finiteness)]
          exact lintegral_congr fun ω ↦ by ring
      _ ≤ (1 + a) ^ (1 + j) * (κ * ∫⁻ ω, E.indicator 1 ω * ∫⁻ y in exreplAnnulus x i, (g ω y + 1)
            ∂viscousMeasure M ω none ∂completedLaw M) := mul_le_mul_right ((hκ x hx _ hWm).trans hκm) _
      _ = _ := (mul_assoc _ _ _).symm
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, mul_assoc _ (ENNReal.ofReal _)]
  refine mul_le_mul_right ((sum_lintegral_le _ _ _).trans ?_) _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_right ?_ _
  have h1 := sum_setLIntegral_annulus_le (viscousMeasure M ω none) (finite_cellIndex d L (-2)).toFinset L
    (d₁ + (d₁ + 4) * j + 2) _ ((hg ω).add_const 1)
  rw [show L + ((d₁ + (d₁ + 4) * j + 2 : ℕ) : ℤ) = i by rw [hi, hL, rung]; push_cast; ring] at h1
  refine h1.trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator (measurableSet_cube _ _), lintegral_one,
    viscousMeasure_univ]
  rfl

/-- The bound of the ladder for the last event, summed over the cells `U` of `A_*`. -/
theorem sum_allBad_le [NeZero d] {γ c₂ Ke Kh : ℝ} {κ : ℝ≥0∞} (M : ABKModel d) (n : ℕ) {j : ℕ} {L : ℤ} {K : ℕ}
    (hL : L = -2 - K)
    (hκ : ∀ x ∈ cube (0 : Vec d) (-2),
      ∫⁻ ω, {ω | ω ∈ topEvent (d := d) γ c₂ d₁ (d₁ + 4) G.r G.M ∧
          ∀ m < j, ω ∉ goodRung M γ d₁ x Ke Kh (rung (G.top n) d₁ m)}.indicator 1 ω *
            viscousMeasure M ω none (cube 0 0) ∂completedLaw M ≤ κ) (ha : a ≠ ∞) :
    ∑ z ∈ (finite_cellIndex d L (-2)).toFinset, ∫⁻ ω, coreWeight a G d₁ F n (latticePt L z) ω *
        ({ω | ω ∈ topEvent (d := d) γ c₂ d₁ (d₁ + 4) G.r G.M ∧
          ∀ m < j, ω ∉ goodRung M γ d₁ (latticePt L z) Ke Kh (rung (G.top n) d₁ m)}.indicator 1 ω *
            viscousMeasure M ω none (cube 0 0)) ∂completedLaw M ≤
      (3 : ℝ≥0∞) ^ (d * K) * ((1 + a) ^ n * κ) := by
  refine (Finset.sum_le_card_nsmul _ _ ((1 + a) ^ n * κ) fun z hz ↦ ?_).trans_eq ?_
  · refine (lintegral_mono fun ω ↦ mul_le_mul_left (coreWeight_le_pow n _ ω) _).trans ?_
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact mul_le_mul_right (hκ _ (latticePt_mem_of_mem hz)) _
  · rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d L (-2)),
      TwoLevel.ncard_cellIndex_eq_pow (by lia), show (-2 - L).toNat = K by lia]
    push_cast; rfl

end ScalarMultifractal.One.Diff.Core
