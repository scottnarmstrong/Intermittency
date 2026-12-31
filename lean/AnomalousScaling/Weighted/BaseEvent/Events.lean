module

public import Algsuperdiff.Frozen.Section4.GoodEvents
public import Algsuperdiff.Section4.Support.CgEllipLowerConstant
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Algsuperdiff.Section3.Cutoff.CubeControlTransport

/-!
# The local good event at a bottom window

AZ `sections/08-weighted.tex:350-357` (proof of Lemma `l.wt.base`, Steps 1–2). In the coordinates
of the window, `W_w = □_l`, the event `𝒢^loc(i,z)` is the intersection of `𝒢_0(i,z)`,
`𝒢_2(i,z;1/32,δ)` and `𝒢_1(i,z;1/32,t_b/2)` of ABK26 Definition 4.1, the first sum of `𝒢_1`
running only over the shells of scales in `[i,l]`; here `t_b = (1/32) δ c_*^{1/2} γ^{-1/2}`.
The restricted sum is the full sum for the sample whose shells above `l` are set to zero.
It contains ABK26's event `𝒢(i,z;1/32,δ/2)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ}

private theorem baseControl_zero (k : ℤ) :
    Cutoff.localCubeControl k (ShellField.zero d) = 0 := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (Cutoff.localCubeControl_nonneg _ _)
  rintro _ ⟨o, rfl⟩
  cases o with
  | none => exact le_rfl
  | some u =>
    change Book.Ch02.matrixOperatorNorm (0 : Mat d) ≤ 0
    simp [Book.Ch02.matrixOperatorNorm]

/-- The sample with the shells of scale larger than `l` set to zero. -/
@[expose] noncomputable def baseTruncate (l : ℤ) (η : Cutoff.CutoffSample d) :
    Cutoff.CutoffSample d :=
  ⟨fun k ↦ if k ≤ l then η.1 k else ShellField.zero d, fun ell m ↦ by
    obtain ⟨C, hC⟩ := η.2 ell m
    refine ⟨C, fun q ↦ (Finset.sum_le_sum fun r _ ↦ ?_).trans (hC q)⟩
    dsimp only
    split_ifs
    · exact le_rfl
    · rw [baseControl_zero]
      exact Cutoff.localCubeControl_nonneg _ _⟩

/-- `t_b = (1/32) δ c_*^{1/2} γ^{-1/2}`. -/
@[expose] noncomputable def baseThreshold (cstar γ δ : ℝ) : ℝ :=
  1 / 32 * δ * Real.sqrt cstar * (Real.sqrt γ)⁻¹

/-- `𝒢^loc(i,z)` for a window of scale `l`, in the coordinates of the window. -/
@[expose] noncomputable def baseLocalGood (M : ABKModel d) (l : ℤ) (δ : ℝ) (i : ℤ) (z : Vec d) :
    Set (Cutoff.CutoffSample d) :=
  Cutoff.translateCutoffSample z ⁻¹'
    (eventG0 M (cgEllipLowerConstant d) i ∩
      baseTruncate l ⁻¹' eventG1 M i (1 / 32) (baseThreshold (Disorder.cstar M) M.gamma δ / 2) ∩
      eventG2 M i ⟨1 / 32, by norm_num⟩ δ)

theorem measurable_baseTruncate (l : ℤ) : Measurable (baseTruncate (d := d) l) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun k ↦ ?_)
  by_cases hk : k ≤ l
  · simp only [ite_eq_left hk]
    exact (measurable_pi_apply k).comp measurable_subtype_coe
  · simp only [ite_eq_right hk, measurable_const]

theorem measurableSet_baseLocalGood (M : ABKModel d) (l : ℤ) (δ : ℝ) (i : ℤ) (z : Vec d) :
    MeasurableSet (baseLocalGood M l δ i z) :=
  Cutoff.measurable_translateCutoffSample z
    (((measurableSet_eventG0 M _ i).inter
      (measurable_baseTruncate l (measurableSet_eventG1 M i _ _))).inter
        (measurableSet_eventG2 M i _ δ))

private theorem baseW1_zero (m : ℤ) : shellW1InfGradNorm m (ShellField.zero d) = 0 := by
  simp [shellW1InfGradNorm_def, Provider.Stream.localCubeDerivNorm_zero_field,
    Provider.Stream.localCubeSecondDerivNorm_zero_field]

private theorem baseW2_zero (z : Vec d) (k : ℤ) : shellW2InfNormAt z k (ShellField.zero d) = 0 := by
  have h : ShellField.translate z (ShellField.zero d) = ShellField.zero d :=
    ShellField.ext fun x ↦ by rw [ShellField.translate_apply]; rfl
  simp [shellW2InfNormAt, h, baseW1_zero, baseControl_zero]

/-- Zeroing the upper shells only decreases the two sums of `𝒢_1`. -/
private theorem eventG1_subset_baseTruncate (M : ABKModel d) (i l : ℤ) (s T : ℝ) :
    eventG1 M i s T ⊆ baseTruncate l ⁻¹' eventG1 M i s T := by
  intro η hη
  rw [mem_eventG1_iff] at hη
  rw [Set.mem_preimage, mem_eventG1_iff]
  refine ⟨(ENNReal.tsum_le_tsum fun k ↦ ?_).trans hη.1,
    (ENNReal.tsum_le_tsum fun n ↦ ?_).trans hη.2⟩
  · simp only [baseTruncate]
    split_ifs
    · exact le_rfl
    · simp [baseW1_zero]
  · refine mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ zero_le
      (mul_le_mul_right (iSup_mono fun v ↦ ?_) _) 2) _
    simp only [baseTruncate]
    split_ifs
    · exact le_rfl
    · simp [baseW2_zero]

/-- **Step 2 of `l.wt.base`**: `𝒢^loc(i,z)` contains ABK26's event `𝒢(i,z;1/32,δ/2)`. -/
theorem goodEventAt_subset_baseLocalGood (M : ABKModel d) (l i : ℤ) (z : Vec d) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    Algsuperdiff.Frozen.Section4.goodEventAt M (cgEllipLowerConstant d) i z
      ⟨1 / 32, by norm_num⟩ (δ / 2) ⊆ baseLocalGood M l δ i z := by
  refine Set.preimage_mono fun η hη ↦ ?_
  obtain ⟨⟨h0, h1⟩, h2⟩ := hη
  refine ⟨⟨h0, ?_⟩, eventG2_subset_of_le M i _ (div_nonneg hδ zero_le_two)
    (half_le_self hδ) h2⟩
  have e : (1 / 32 : ℝ) * (δ / 2) * Real.sqrt (Disorder.cstar M) * (Real.sqrt M.gamma)⁻¹ =
      baseThreshold (Disorder.cstar M) M.gamma δ / 2 := by
    unfold baseThreshold
    ring
  exact eventG1_subset_baseTruncate M i l _ _ (e ▸ h1)

/-- The interface for Step 3 (`08:365`): on `𝒢^loc(i,z)`, `i ≤ l`, if the shells above `l`
contribute at most `t_b/2` to the first sum of `𝒢_1`, then the full event `𝒢(i,z;1/32,δ)`
holds. -/
theorem mem_goodEventBase_of_baseLocalGood (M : ABKModel d) {l i : ℤ} (hil : i ≤ l) {δ : ℝ}
    (hδ : 0 ≤ δ) {z : Vec d} {η : Cutoff.CutoffSample d} (hη : η ∈ baseLocalGood M l δ i z)
    (htail : (∑' k : {k : ℤ // l < k}, ENNReal.ofReal ((3 : ℝ) ^ ((2 - M.gamma) * (i : ℝ)) *
        shellW1InfGradNorm i ((Cutoff.translateCutoffSample z η).1 k.1))) ≤
      ENNReal.ofReal (baseThreshold (Disorder.cstar M) M.gamma δ / 2)) :
    Cutoff.translateCutoffSample z η ∈
      goodEventBase M (cgEllipLowerConstant d) i ⟨1 / 32, by norm_num⟩ δ := by
  set ξ := Cutoff.translateCutoffSample z η
  obtain ⟨⟨h0, h1⟩, h2⟩ := hη
  rw [Set.mem_preimage, mem_eventG1_iff] at h1
  refine ⟨⟨h0, ?_⟩, h2⟩
  set t := baseThreshold (Disorder.cstar M) M.gamma δ with ht
  have ht0 : 0 ≤ t := by
    rw [ht]
    unfold baseThreshold
    positivity
  have ht2 : 0 ≤ t / 2 := div_nonneg ht0 zero_le_two
  change ξ ∈ eventG1 M i (1 / 32)
    (1 / 32 * δ * Real.sqrt (Disorder.cstar M) * (Real.sqrt M.gamma)⁻¹)
  rw [show 1 / 32 * δ * Real.sqrt (Disorder.cstar M) * (Real.sqrt M.gamma)⁻¹ = t from rfl,
    mem_eventG1_iff]
  constructor
  · -- the first sum splits at `l`
    set f : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (Real.rpow 3 ((2 - M.gamma) * (i : ℝ)) *
      shellW1InfGradNorm i (ξ.1 k))
    have hsplit : (∑' k : {k : ℤ // i ≤ k}, f k) ≤
        (∑' k : {k : ℤ // i ≤ k}, ENNReal.ofReal (Real.rpow 3 ((2 - M.gamma) * (i : ℝ)) *
          shellW1InfGradNorm i ((baseTruncate l ξ).1 k.1))) +
        ∑' k : {k : ℤ // l < k}, f k := by
      change (∑' k : ({k | i ≤ k} : Set ℤ), f k) ≤
        (∑' k : ({k | i ≤ k} : Set ℤ), ENNReal.ofReal (Real.rpow 3 ((2 - M.gamma) * (i : ℝ)) *
          shellW1InfGradNorm i ((baseTruncate l ξ).1 k.1))) +
        ∑' k : ({k | l < k} : Set ℤ), f k
      rw [tsum_subtype {k | i ≤ k} f, tsum_subtype {k | l < k} f,
        tsum_subtype {k | i ≤ k} (fun k ↦ ENNReal.ofReal (Real.rpow 3 ((2 - M.gamma) * (i : ℝ)) *
          shellW1InfGradNorm i ((baseTruncate l ξ).1 k))), ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun k ↦ ?_
      by_cases hk : k ∈ {k : ℤ | i ≤ k}
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
        by_cases hkl : k ≤ l
        · refine le_trans (le_of_eq ?_) le_self_add
          simp only [f, baseTruncate, ite_eq_left hkl]
        · rw [Set.indicator_of_mem (show k ∈ {k : ℤ | l < k} from not_le.1 hkl)]
          exact le_add_self
      · rw [Set.indicator_of_notMem hk]
        exact zero_le
    refine hsplit.trans ((add_le_add h1.1 htail).trans_eq ?_)
    rw [← ENNReal.ofReal_add ht2 ht2, add_halves]
  · refine le_trans (le_of_eq ?_) (h1.2.trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ ht2 (half_le_self ht0) 2)))
    refine tsum_congr fun n ↦ congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkl : k ≤ l := (Finset.mem_Icc.1 hk).2.trans hil
    simp only [baseTruncate, ite_eq_left hkl]
    rfl

end AnomalousScaling.Weighted
