module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.One.Blocks.Compact
public import ScalarMultifractal.One.Blocks.Pattern
public import ScalarMultifractal.One.Blocks.Restrict
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Inviscid.MeasureProps.Pos.Extend
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
import Mathlib.Topology.UrysohnsLemma
import QuenchedIntermittency.Flat.Every.Osc
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
import ScalarMultifractal.One.Blocks.DimMeasurable
import ScalarMultifractal.One.Pair.Similarity

/-! # The compact set of witnesses and the closed set `F_S` (Section 14.1, Step 2e)

Source: `sections/14b-one.tex:118-126`. The witnesses are the measures `∑_i (χ_i)_*(e · M'_i e)` with
`M'_i ∈ Z_S`, `|e| = 1` and `χ_i` the maps of one of the patterns of windows; `L(σ, ·) ∈ S`
almost everywhere for a witness `σ`. The source defines `F_S` by a common part of mass `≥ c` of the
law and a witness. Here the closed condition is an inequality between the integrals of the continuous
functions with values in `[0, 1]`, which passes to weak limits at once; the common part follows from it
by a Hahn decomposition. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField MatrixChaos QuenchedIntermittency
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace ScalarMultifractal.One.Pair

open Blocks

variable {d : ℕ} [NeZero d]

/-- `χ_i`, the position in `Q` of the points of the window `i`; `p` is the position of the child. -/
@[expose] noncomputable def windowMap (s₀ : ℕ) (p : Vec d) (i : ℕ) (z : Vec d) : Vec d :=
  windowShift s₀ p i + (3 : ℝ) ^ (-(s₀ : ℤ)) • z

/-- The measure `∑_{i < J} (χ_i)_*(e · M'_i e)`. -/
@[expose] noncomputable def witness (s₀ J : ℕ) (p e : Vec d) (M' : ℕ → VectorMeasure (Vec d) (Mat d)) :
    Measure (Vec d) :=
  ∑ i ∈ Finset.range J, (slopeEnergyMeasure e (M' i)).map (windowMap s₀ p i)

/-- `K_S`, the witnesses. The pattern depends only on the sign of the first coordinate of `p`. -/
@[expose] def witnessSet (Z : Set (VectorMeasure (Vec d) (Mat d))) (s₀ J : ℕ) : Set (Measure (Vec d)) :=
  {σ | ∃ (b : Bool) (e : Vec d) (M' : ℕ → VectorMeasure (Vec d) (Mat d)), vecNorm e = 1 ∧
    (∀ i < J, M' i ∈ Z) ∧ σ = witness s₀ J (if b then Pi.single 0 1 else 0) e M'}

/-- `F_S`: some witness of mass at least `a` is at most `K p + a / 2`, against the continuous functions
with values in `[0, 1]`. -/
@[expose] def commonSet (Z : Set (VectorMeasure (Vec d) (Mat d))) (s₀ J : ℕ) (K a : ℝ) :
    Set (Measure (Vec d)) :=
  {p | ∃ σ ∈ witnessSet Z s₀ J, a ≤ σ.real univ ∧
    ∀ f : Vec d → ℝ, Continuous f → (∀ x, f x ∈ Icc 0 1) → ∫ x, f x ∂σ ≤ K * ∫ x, f x ∂p + a / 2}

theorem windowShift_eq (s₀ : ℕ) (p : Vec d) (i : ℕ) :
    windowShift s₀ (if decide (0 < p 0) then Pi.single 0 1 else 0) i = windowShift s₀ p i := by
  by_cases h : 0 < p 0 <;> simp [windowShift, h]

theorem continuous_windowMap (s₀ : ℕ) (p : Vec d) (i : ℕ) : Continuous (windowMap s₀ p i) :=
  continuous_const.add (continuous_const_smul _)

omit [NeZero d] in
/-- `∫ g d(e · A e) = e · (∫ g dA) e` for a continuous function `g`. -/
theorem integral_slopeEnergyMeasure {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hs : ∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0))) (e : Vec d) {g : Vec d → ℝ}
    (hg : Continuous g) :
    ∫ x, g x ∂slopeEnergyMeasure e A = vecDot e (matVecMul (∫ᵛ x, g x ∂•A) e) := by
  obtain ⟨ρ, hρ, h1, h2⟩ := ivpos_quad_measure hA hs e
  rw [h2 g hg]
  congr 1
  ext E hE
  rw [slopeEnergyMeasure_apply hA e hE, ← h1 E hE, ofReal_measureReal]

omit [NeZero d] in
theorem integrable_slopeEnergyMeasure {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hs : ∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0))) (e : Vec d) {g : Vec d → ℝ}
    (hg : Continuous g) : Integrable g (slopeEnergyMeasure e A) := by
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have h0 : slopeEnergyMeasure e A (closure (cube (0 : Vec d) 0))ᶜ = 0 := by
    rw [slopeEnergyMeasure_apply hA e isClosed_closure.measurableSet.compl,
      hs _ isClosed_closure.measurableSet.compl, compl_inter_self, VectorMeasure.empty]
    simp [vecDot, matVecMul]
  exact Integrable.of_bound hg.measurable.aestronglyMeasurable C
    ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx ↦ hC x (not_not.1 hx))

section Witness

variable {s₀ J : ℕ} {p e : Vec d} {M' : ℕ → VectorMeasure (Vec d) (Mat d)}
  (hA : ∀ i < J, ∀ E, MeasurableSet E → (M' i E).PosSemidef)
  (hs : ∀ i < J, ∀ E, MeasurableSet E → M' i E = M' i (E ∩ closure (cube (0 : Vec d) 0)))

theorem isFiniteMeasure_witness : IsFiniteMeasure (witness s₀ J p e M') :=
  ⟨by rw [witness, Measure.finsetSum_apply]; exact ENNReal.sum_lt_top.2 fun _ _ ↦ measure_lt_top _ _⟩

include hA

include hs

theorem integral_witness {f : Vec d → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂witness s₀ J p e M' = ∑ i ∈ Finset.range J,
      vecDot e (matVecMul (∫ᵛ z, f (windowMap s₀ p i z) ∂•M' i) e) := by
  have hmap (i : ℕ) : Measurable (windowMap s₀ p i) := (continuous_windowMap s₀ p i).measurable
  rw [witness, integral_finsetSum_measure fun i hi ↦ ?_]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_map (hmap i).aemeasurable hf.measurable.aestronglyMeasurable]
    exact integral_slopeEnergyMeasure (hA i (Finset.mem_range.1 hi)) (hs i (Finset.mem_range.1 hi)) e
      (hf.comp (continuous_windowMap s₀ p i))
  · rw [integrable_map_measure hf.measurable.aestronglyMeasurable (hmap i).aemeasurable]
    exact integrable_slopeEnergyMeasure (hA i (Finset.mem_range.1 hi)) (hs i (Finset.mem_range.1 hi)) e
      (hf.comp (continuous_windowMap s₀ p i))

end Witness

omit [NeZero d] in
/-- A sequence of finite families in a sequentially compact set has a convergent subsequence. -/
private theorem exists_subseq_family {Z : Set (VectorMeasure (Vec d) (Mat d))} (hZ : IsWeakSeqCompact Z)
    (J : ℕ) (u : ℕ → ℕ → VectorMeasure (Vec d) (Mat d)) (hu : ∀ n, ∀ i < J, u n i ∈ Z) :
    ∃ (B : ℕ → VectorMeasure (Vec d) (Mat d)) (φ : ℕ → ℕ), (∀ i < J, B i ∈ Z) ∧ StrictMono φ ∧
      ∀ i < J, ∀ f : Vec d → ℝ, Continuous f →
        Tendsto (fun n ↦ ∫ᵛ x, f x ∂•u (φ n) i) atTop (𝓝 (∫ᵛ x, f x ∂•B i)) := by
  induction J with
  | zero => exact ⟨fun _ ↦ 0, id, by simp, strictMono_id, by simp⟩
  | succ J ih =>
    obtain ⟨B, φ, hB, hφ, h⟩ := ih fun n i hi ↦ hu n i (by lia)
    obtain ⟨b, hb, ψ, hψ, h'⟩ := hZ (fun n ↦ u (φ n) J) fun n ↦ hu _ J J.lt_succ_self
    refine ⟨fun i ↦ if i = J then b else B i, φ ∘ ψ, fun i hi ↦ ?_, hφ.comp hψ, fun i hi f hf ↦ ?_⟩
    · by_cases hiJ : i = J
      · simpa [hiJ] using hb
      · simpa [hiJ] using hB i (by lia)
    · by_cases hiJ : i = J
      · subst hiJ
        simpa using h' f hf
      · simpa [hiJ, Function.comp_def] using (h i (by lia) f hf).comp hψ.tendsto_atTop

/-- **`F_S` is weakly closed.** -/
theorem isClosed_commonSet {Z : Set (VectorMeasure (Vec d) (Mat d))} (hZ : IsWeakSeqCompact Z)
    (hA : ∀ A ∈ Z, ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hs : ∀ A ∈ Z, ∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0)))
    (s₀ J : ℕ) (K a : ℝ) :
    IsClosed {p : ProbabilityMeasure (Vec d) | (p : Measure (Vec d)) ∈ commonSet Z s₀ J K a} := by
  let P (b : Bool) : Vec d := if b then Pi.single 0 1 else 0
  have hU : {p : ProbabilityMeasure (Vec d) | (p : Measure (Vec d)) ∈ commonSet Z s₀ J K a} =
      ⋃ b : Bool, {p : ProbabilityMeasure (Vec d) | ∃ (e : Vec d)
        (M' : ℕ → VectorMeasure (Vec d) (Mat d)), vecNorm e = 1 ∧ (∀ i < J, M' i ∈ Z) ∧
        a ≤ (witness s₀ J (P b) e M').real univ ∧ ∀ f : Vec d → ℝ, Continuous f → (∀ x, f x ∈ Icc 0 1) →
          ∫ x, f x ∂witness s₀ J (P b) e M' ≤ K * ∫ x, f x ∂(p : Measure (Vec d)) + a / 2} := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq, commonSet, witnessSet]
    constructor
    · rintro ⟨_, ⟨b, e, M', he, hM, rfl⟩, h1, h2⟩
      exact ⟨b, e, M', he, hM, h1, h2⟩
    · rintro ⟨b, e, M', he, hM, h1, h2⟩
      exact ⟨_, ⟨b, e, M', he, hM, rfl⟩, h1, h2⟩
  rw [hU]
  refine isClosed_iUnion_of_finite fun b ↦ IsSeqClosed.isClosed fun p p₀ hp hlim ↦ ?_
  choose e M' he hM h1 h2 using hp
  obtain ⟨e₀, he₀, φ, hφ, hφe⟩ := QuenchedIntermittency.Flat.qievery_isCompact_sphere.tendsto_subseq he
  obtain ⟨B, ψ, hB, hψ, hψB⟩ := exists_subseq_family hZ J (fun n ↦ M' (φ n)) fun n ↦ hM (φ n)
  have hw {f : Vec d → ℝ} (hf : Continuous f) :
      Tendsto (fun n ↦ ∫ x, f x ∂witness s₀ J (P b) (e (φ (ψ n))) (M' (φ (ψ n)))) atTop
        (𝓝 (∫ x, f x ∂witness s₀ J (P b) e₀ B)) := by
    have hq : Continuous fun x : Vec d × Mat d ↦ vecDot x.1 (matVecMul x.2 x.1) := by
      unfold vecDot matVecMul
      fun_prop
    rw [integral_witness (fun i hi ↦ hA _ (hB i hi)) (fun i hi ↦ hs _ (hB i hi)) hf]
    simp only [fun n ↦ integral_witness (s₀ := s₀) (p := P b) (e := e (φ (ψ n)))
      (fun i hi ↦ hA _ (hM (φ (ψ n)) i hi)) (fun i hi ↦ hs _ (hM (φ (ψ n)) i hi)) hf]
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    exact (hq.tendsto (e₀, _)).comp ((hφe.comp hψ.tendsto_atTop).prodMk_nhds
      (hψB i (Finset.mem_range.1 hi) _ (hf.comp (continuous_windowMap s₀ (P b) i))))
  refine ⟨e₀, B, he₀, hB, ?_, fun f hf hf01 ↦ ?_⟩
  · have h := hw (f := fun _ ↦ 1) continuous_const
    simp only [integral_const, smul_eq_mul, mul_one] at h
    exact ge_of_tendsto' h fun n ↦ h1 _
  · let f' : Vec d →ᵇ ℝ := .ofNormedAddCommGroup f hf 1 fun x ↦ by
      rw [Real.norm_of_nonneg (hf01 x).1]; exact (hf01 x).2
    have h := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f').comp
      (hφ.comp hψ).tendsto_atTop).const_mul K
    exact le_of_tendsto_of_tendsto' (hw hf) (h.add_const (a / 2)) fun n ↦ h2 _ f hf hf01

/-- `L(σ, ·) ∈ S` almost everywhere for the witnesses. -/
theorem ae_localDims_witnessSet {S : Set (EReal × EReal)} (hS : MeasurableSet S)
    {Z : Set (VectorMeasure (Vec d) (Mat d))} (hZ : ∀ A ∈ Z, ∃ (B : VectorMeasure (Vec d) (Mat d))
      (hB : ∀ E, MeasurableSet E → (B E).PosSemidef), A = dimRestrict S B hB) {s₀ J : ℕ}
    {σ : Measure (Vec d)} (hσ : σ ∈ witnessSet Z s₀ J) :
    IsFiniteMeasure σ ∧ ∀ᵐ x ∂σ, localDims σ x ∈ S := by
  obtain ⟨b, e, M', he, hM, rfl⟩ := hσ
  set P : Vec d := if b then Pi.single 0 1 else 0
  have hA (i : ℕ) (hi : i < J) (E : Set (Vec d)) (hE : MeasurableSet E) : (M' i E).PosSemidef := by
    obtain ⟨B, hB, h⟩ := hZ _ (hM i hi)
    rw [h]
    exact posSemidef_dimRestrict hB hS E hE
  have hfin : IsFiniteMeasure (witness s₀ J P e M') := isFiniteMeasure_witness
  refine ⟨hfin, ?_⟩
  have hle (i : ℕ) (hi : i ∈ Finset.range J) :
      (slopeEnergyMeasure e (M' i)).map (windowMap s₀ P i) ≤ witness s₀ J P e M' :=
    Finset.single_le_sum (f := fun i ↦ (slopeEnergyMeasure e (M' i)).map (windowMap s₀ P i))
      (fun i _ ↦ Measure.zero_le _) hi
  have hm : MeasurableSet {x | localDims (witness s₀ J P e M') x ∈ S} :=
    ((measurable_localDim (κ := fun _ : Unit ↦ witness s₀ J P e M') (fun _ ↦ hfin)
      measurable_const).comp (measurable_prodMk_left (x := ()))) hS
  have hsum : ∀ᵐ x ∂∑ i ∈ Finset.range J, (slopeEnergyMeasure e (M' i)).map (windowMap s₀ P i),
      localDims (witness s₀ J P e M') x ∈ S := by
    rw [ae_iff, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [← ae_iff]
    obtain ⟨B, hB, h⟩ := hZ _ (hM i (Finset.mem_range.1 hi))
    have hmap : Measurable (windowMap s₀ P i) := (continuous_windowMap s₀ P i).measurable
    have hA' := hA i (Finset.mem_range.1 hi)
    have htr : ∀ᵐ x ∂traceMeasure (M' i) hA', localDims (traceMeasure (M' i) hA') x ∈ S := by
      have := ae_localDims_dimRestrict hB hS
      simpa only [← h] using this
    have hle' := Dimension.Measures.slopeEnergyMeasure_le_traceMeasure hA' he
    have h1 := Dimension.Measures.ae_localDim_eq_of_le (hle i hi)
    rw [ae_map_iff hmap.aemeasurable hm]
    filter_upwards [ae_of_ae_map hmap.aemeasurable h1, Dimension.Measures.ae_localDim_eq_of_le hle',
      (Measure.absolutelyContinuous_of_le hle').ae_le htr] with x hx1 hx2 hx3
    have hd (y y' : Vec d) : dist (windowMap s₀ P i y) (windowMap s₀ P i y') =
        (3 : ℝ) ^ (-(s₀ : ℤ)) * dist y y' := by
      rw [windowMap, windowMap, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]
    have h3 := localDim_map_of_dist (μ := slopeEnergyMeasure e (M' i)) hmap
      (by positivity : (0 : ℝ) < 3 ^ (-(s₀ : ℤ))) hd x
    rw [localDims, ← hx1.1, ← hx1.2, h3.1, h3.2, hx2.1, hx2.2]
    exact hx3
  exact hsum

/-- An inequality for the integrals of the continuous functions supported in an open set gives the
inequality for the Borel sets. -/
theorem measureReal_inter_le {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] {τ κ : Measure X} [IsFiniteMeasure τ] [IsFiniteMeasure κ] {I : Set X}
    (hI : IsOpen I) {c e : ℝ} (hc : 0 ≤ c)
    (h : ∀ χ : X → ℝ, Continuous χ → (∀ y, χ y ∈ Icc 0 1) → (∀ y ∉ I, χ y = 0) →
      ∫ y, χ y ∂τ ≤ c * ∫ y, χ y ∂κ + e) {E : Set X} (hE : MeasurableSet E) :
    τ.real (E ∩ I) ≤ c * κ.real E + e := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨F, hFE, hF, hτ⟩ := (hE.inter hI.measurableSet).exists_isCompact_lt_add
    (measure_ne_top τ _) (ε := ENNReal.ofReal (ε / 2)) (by positivity)
  obtain ⟨O, hEO, hO, hκ⟩ := E.exists_isOpen_lt_add (μ := κ) (measure_ne_top _ _)
    (ε := ENNReal.ofReal (ε / (2 * (c + 1)))) (by positivity)
  have h1 : τ.real (E ∩ I) ≤ τ.real F + ε / 2 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (half_pos hε).le,
      ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono (by finiteness) hτ.le
  have h2 : κ.real O ≤ κ.real E + ε / (2 * (c + 1)) := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ ε / (2 * (c + 1)) by positivity),
      ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono (by finiteness) hκ.le
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ := exists_continuous_zero_one_of_isClosed
    (hO.inter hI).isClosed_compl hF.isClosed
    (disjoint_compl_left_iff_subset.2 fun y hy ↦ ⟨hEO (hFE hy).1, (hFE hy).2⟩)
  have hint (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable (fun y ↦ χ y) ρ :=
    .of_bound χ.continuous.aestronglyMeasurable 1 (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hχ01 y).1]; exact (hχ01 y).2)
  have h3 := h χ χ.continuous hχ01 fun y hy ↦ hχ0 fun hy' ↦ hy hy'.2
  have h4 : τ.real F ≤ ∫ y, χ y ∂τ := by
    rw [← integral_indicator_one hF.measurableSet]
    refine integral_mono ((integrable_const 1).indicator hF.measurableSet) (hint τ) fun y ↦ ?_
    by_cases hy : y ∈ F
    · rw [indicator_of_mem hy, hχ1 hy]
    · rw [indicator_of_notMem hy]; exact (hχ01 y).1
  have h5 : ∫ y, χ y ∂κ ≤ κ.real O := by
    rw [← integral_indicator_one hO.measurableSet]
    refine integral_mono (hint κ) ((integrable_const 1).indicator hO.measurableSet) fun y ↦ ?_
    by_cases hy : y ∈ O
    · rw [indicator_of_mem hy]; exact (hχ01 y).2
    · rw [indicator_of_notMem hy, hχ0 fun h ↦ hy h.1]; exact le_rfl
  have h6 := mul_le_mul_of_nonneg_left (h5.trans h2) hc
  have h7 : c * (ε / (2 * (c + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- **The common part.** A law in `F_S` gives mass at least `a / (2K)` to the points whose pair of
local dimensions lies in `S`. -/
theorem le_measure_of_mem_commonSet {S : Set (EReal × EReal)} (hS : MeasurableSet S)
    {Z : Set (VectorMeasure (Vec d) (Mat d))} (hZ : ∀ A ∈ Z, ∃ (B : VectorMeasure (Vec d) (Mat d))
      (hB : ∀ E, MeasurableSet E → (B E).PosSemidef), A = dimRestrict S B hB) {s₀ J : ℕ} {K a : ℝ}
    (hK : 1 ≤ K) (ha : 0 < a) {p : Measure (Vec d)} [IsProbabilityMeasure p]
    (hp : p ∈ commonSet Z s₀ J K a) :
    ENNReal.ofReal (a / (2 * K)) ≤ p {x | localDims p x ∈ S} := by
  obtain ⟨σ, hσ, hmass, hint⟩ := hp
  obtain ⟨hfin, hL⟩ := ae_localDims_witnessSet hS hZ hσ
  have hK0 : 0 < K := by linarith
  have hle {E : Set (Vec d)} (hE : MeasurableSet E) : σ.real E ≤ K * p.real E + a / 2 := by
    simpa only [inter_univ] using measureReal_inter_le isOpen_univ hK0.le (fun f h1 h2 _ ↦ hint f h1 h2) hE
  let κ : Measure (Vec d) := ENNReal.ofReal K • p
  have hκfin : IsFiniteMeasure κ := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hκ (E : Set (Vec d)) : κ.real E = K * p.real E := by
    rw [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0.le]
    rfl
  obtain ⟨G, hG, hG1, hG2⟩ := hahn_decomposition κ σ
  -- `ρ` is the minimum of `σ` and `κ`
  let ρ : Measure (Vec d) := σ.restrict G + κ.restrict Gᶜ
  have hρapp {E : Set (Vec d)} (hE : MeasurableSet E) : ρ E = σ (E ∩ G) + κ (E ∩ Gᶜ) := by
    rw [Measure.add_apply, Measure.restrict_apply hE, Measure.restrict_apply hE]
  have hρσ : ρ ≤ σ := Measure.le_iff.2 fun E hE ↦ by
    rw [hρapp hE, ← measure_inter_add_sdiff E hG]
    exact add_le_add_right (hG2 _ (hE.diff hG) inter_subset_right) _
  have hρκ : ρ ≤ κ := Measure.le_iff.2 fun E hE ↦ by
    rw [hρapp hE, ← measure_inter_add_sdiff E hG]
    exact add_le_add_left (hG1 _ (hE.inter hG) inter_subset_right) _
  have hpκ : p ≤ κ := Measure.le_iff.2 fun E _ ↦ by
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hK)
  have hρp : ρ ≪ p := (Measure.absolutelyContinuous_of_le hρκ).trans Measure.smul_absolutelyContinuous
  have hae : ∀ᵐ x ∂ρ, localDims p x ∈ S := by
    filter_upwards [Dimension.Measures.ae_localDim_eq_of_le hρσ, Dimension.Measures.ae_localDim_eq_of_le hρκ,
      hρp.ae_le (Dimension.Measures.ae_localDim_eq_of_le hpκ),
      (Measure.absolutelyContinuous_of_le hρσ).ae_le hL] with x h1 h2 h3 h4
    rw [localDims, h3.1, h3.2, ← h2.1, ← h2.2, h1.1, h1.2]
    exact h4
  have hρmass : ENNReal.ofReal (a / 2) ≤ ρ univ := by
    have h1 := hle hG.compl
    rw [← hκ] at h1
    have h2 := measureReal_add_measureReal_compl (μ := σ) hG
    have h3 : ρ.real univ = σ.real G + κ.real Gᶜ := by
      rw [measureReal_def, hρapp .univ, univ_inter, univ_inter,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rfl
    have hρfin : IsFiniteMeasure ρ := isFiniteMeasure_of_le σ hρσ
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1 : ρ univ ≤ ENNReal.ofReal K * p {x | localDims p x ∈ S} := by
    rw [measure_congr (eventuallyEqSet_iff.2 (hae.mono fun x hx ↦ iff_of_true (mem_univ x) hx) :
      univ =ᵐ[ρ] {x | localDims p x ∈ S})]
    exact hρκ _
  have hKe : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK0).ne'
  rw [show a / (2 * K) = a / 2 / K by field_simp, ENNReal.ofReal_div_of_pos hK0,
    ENNReal.div_le_iff_le_mul (.inl hKe) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hρmass.trans h1

end ScalarMultifractal.One.Pair
