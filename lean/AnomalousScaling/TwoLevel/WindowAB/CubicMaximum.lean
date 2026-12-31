module

public import AnomalousScaling.Root.Algebra.Maximum
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# A finite maximum of cubic expansions

The common monomials in AZ (09:285) are indexed by degree. Regrouping
countably many coefficients of the same degree costs at most their original
norm sum. The finite maximum can then use the same four indices at every point.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

open AnomalousScaling.Root.Algebra

theorem windowAB_eLpNorm_tsum_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {F : ι → Ω → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    eLpNorm (fun ω ↦ ∑' i, F i ω) q μ ≤ ∑' i, eLpNorm (F i) q μ := by
  classical
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  let G (S : Finset ι) : Ω → ℝ≥0∞ := fun ω ↦ ∑ i ∈ S, F i ω
  have hG (S : Finset ι) : Measurable (G S) := Finset.measurable_sum S (fun i _ ↦ hF i)
  have heq : eLpNorm (fun ω ↦ ∑' i, F i ω) q μ = ⨆ S : Finset ι, eLpNorm (G S) q μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt (Measurable.tsum hF).aestronglyMeasurable]
    simp only [enorm_eq_self, ENNReal.tsum_eq_iSup_sum]
    simp_rw [← ENNReal.orderIsoRpow_apply q.toReal hqr, (ENNReal.orderIsoRpow q.toReal hqr).map_iSup]
    have hg : ∀ S : Finset ι, Measurable fun ω ↦ G S ω ^ q.toReal :=
      fun S ↦ (hG S).pow_const _
    have hd : Directed (· ≤ ·) (fun S : Finset ι ↦ fun ω ↦ G S ω ^ q.toReal) := by
      intro A B
      refine ⟨A ∪ B, ?_, ?_⟩
      · intro ω
        exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg
          Finset.subset_union_left (fun _ _ _ ↦ zero_le)) hqr.le
      · intro ω
        exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg
          Finset.subset_union_right (fun _ _ _ ↦ zero_le)) hqr.le
    change (∫⁻ ω, ⨆ S : Finset ι, G S ω ^ q.toReal ∂μ) ^ (1 / q.toReal) = _
    rw [lintegral_iSup_directed_of_measurable hg hd]
    rw [← ENNReal.orderIsoRpow_apply _ (one_div_pos.2 hqr), OrderIso.map_iSup]
    congr with S
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt (hG S).aestronglyMeasurable]
    rfl
  rw [heq]
  refine iSup_le fun S ↦ ?_
  have hGS : G S = ∑ i ∈ S, F i := by
    funext ω
    rw [Finset.sum_apply]
  rw [hGS]
  exact (eLpNorm_sum_le (μ := μ) (f := F) (s := S) hq).trans (ENNReal.sum_le_tsum _)

/-- Group a cubic expansion by the degree of the common monomial. -/
theorem exists_two_window_cubic_grouping {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (atom : Atom) (E : Expansion ι μ outside ce error Y)
    (hE : ∀ j, (E.index j).rate = 0 ∧
      ∃ n ≤ 3, (E.index j).factors = List.replicate n (atom, 0)) :
    ∃ F : Expansion (Fin 4) μ outside ce error Y,
      (∀ j, F.index j = ⟨0, List.replicate j.val (atom, 0)⟩) ∧
      ∀ CX rad q, 1 ≤ q → q ≠ ⊤ → F.norm CX rad q ≤ E.norm CX rad q := by
  classical
  let index (k : Fin 4) : PureIndex Atom := ⟨0, List.replicate k.val (atom, 0)⟩
  have hlen (i : ι) : (E.index i).factors.length < 4 := by
    obtain ⟨n, hn, h⟩ := (hE i).2
    rw [h, List.length_replicate]
    omega
  let j (i : ι) : Fin 4 := ⟨(E.index i).factors.length, hlen i⟩
  have hj (i : ι) : index (j i) = E.index i := by
    obtain ⟨n, _, hn⟩ := (hE i).2
    have hr := (hE i).1
    have hc : List.replicate (E.index i).factors.length (atom, 0) = (E.index i).factors := by
      rw [hn, List.length_replicate]
    change PureIndex.mk 0 _ = _
    rw [hc, ← hr]
  let coeff (k : Fin 4) (ω : Ω) : ℝ≥0∞ := ∑' i : j ⁻¹' {k}, E.coeff i.1 ω
  let F : Expansion (Fin 4) μ outside ce error Y :=
    ⟨coeff, fun k ↦ Measurable.tsum fun i ↦ E.measurable_coeff i.1, index, by
      filter_upwards [E.dominates] with ω hω
      refine hω.trans_eq ?_
      rw [← ENNReal.tsum_fiberwise (fun i ↦ E.coeff i ω * (E.index i).eval ce error ω) j]
      refine tsum_congr fun k ↦ ?_
      rw [show coeff k ω * (index k).eval ce error ω =
        ∑' i : j ⁻¹' {k}, E.coeff i.1 ω * (index k).eval ce error ω by
          exact (ENNReal.tsum_mul_right).symm]
      exact tsum_congr fun i ↦ by rw [← hj i.1, show j i.1 = k from i.2]⟩
  refine ⟨F, fun _ ↦ rfl, fun CX rad q hq hqt ↦ ?_⟩
  unfold Expansion.norm
  change (∑' k, (index k).profile CX rad * eLpNorm (coeff k) q μ) ≤ _
  rw [← ENNReal.tsum_fiberwise (fun i ↦ (E.index i).profile CX rad * eLpNorm (E.coeff i) q μ) j]
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  calc
    _ ≤ (index k).profile CX rad * ∑' i : j ⁻¹' {k}, eLpNorm (E.coeff i.1) q μ :=
      mul_le_mul' le_rfl (@windowAB_eLpNorm_tsum_le Ω (j ⁻¹' {k}) m _ μ (fun i ↦ E.coeff i.1)
        (fun i ↦ (E.measurable_coeff i.1).mono hout le_rfl) q hq hqt)
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun i ↦ by rw [← hj i.1, show j i.1 = k from i.2]

/-- A common cubic expansion of the maximum at the logarithmically increased
moment order, with a dimensional factor from the four possible monomials. -/
theorem exists_two_window_cubic_maximum {Ω Atom : Type*} {m : MeasurableSpace Ω}
    {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    {N : ℕ} (hN : 1 ≤ N) (Y : Fin N → Ω → ℝ≥0∞) (atom : Atom)
    {ι : Fin N → Type} [∀ j, Countable (ι j)]
    (E : ∀ j, Expansion (ι j) μ outside ce error (Y j))
    (hE : ∀ j k, ((E j).index k).rate = 0 ∧
      ∃ n ≤ 3, ((E j).index k).factors = List.replicate n (atom, 0)) :
    ∃ F : Expansion (Fin 4) μ outside ce error (fun ω ↦ ⨆ j, Y j ω),
      (∀ k, F.index k = ⟨0, List.replicate k.val (atom, 0)⟩) ∧
      ∀ CX rad q, 1 ≤ q →
        F.norm CX rad (ENNReal.ofReal q) ≤ (4 * ENNReal.ofReal (Real.exp 1)) *
          ⨆ j, (E j).norm CX rad (ENNReal.ofReal (max q (1 + Real.log N))) := by
  choose G hG hnorm using fun j ↦ exists_two_window_cubic_grouping hout atom (E j) (hE j)
  let index (k : Fin 4) : PureIndex Atom := ⟨0, List.replicate k.val (atom, 0)⟩
  have hi (j : Fin N) : (G j).index = index := funext (hG j)
  refine ⟨Expansion.finiteMax G index hi, fun _ ↦ rfl, fun CX rad q hq ↦ ?_⟩
  refine (Expansion.norm_finiteMax_le hout hN G index hi CX rad hq).trans ?_
  let r := ENNReal.ofReal (max q (1 + Real.log N))
  have hr : 1 ≤ r := by simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (hq.trans (le_max_left q (1 + Real.log N)))
  let B := ⨆ j, (E j).norm CX rad r
  change ENNReal.ofReal (Real.exp 1) *
      (∑' k, (index k).profile CX rad * ⨆ j, eLpNorm ((G j).coeff k) r μ) ≤
        (4 * ENNReal.ofReal (Real.exp 1)) * B
  have hterm (k : Fin 4) : (index k).profile CX rad *
      (⨆ j, eLpNorm ((G j).coeff k) r μ) ≤ B := by
    rw [ENNReal.mul_iSup]
    refine iSup_le fun j ↦ ?_
    rw [← hi j]
    exact (ENNReal.le_tsum k).trans ((hnorm j CX rad r hr ENNReal.ofReal_ne_top).trans (le_iSup (fun x ↦ (E x).norm CX rad r) j))
  calc
    _ ≤ ENNReal.ofReal (Real.exp 1) * (∑' _ : Fin 4, B) :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hterm)
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end AnomalousScaling.TwoLevel
