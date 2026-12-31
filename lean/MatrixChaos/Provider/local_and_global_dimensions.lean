module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Common.Dimension.Local
import MatrixChaos.Common.Dimension.PackingMass

/-! Proof of `MatrixChaos.local_and_global_dimensions`. -/

public section

open MeasureTheory Filter Topology Set

namespace MatrixChaos.Provider

private theorem exists_smallBallScale {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r) :
    ∃ n : ℕ, ∀ r ∈ Ioo (0 : ℝ) (1 / (n + 1)), P r := by
  obtain ⟨ρ, hρ, hP⟩ := (nhdsGT_basis _).eventually_iff.1 h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  exact ⟨n, fun _ hr => hP ⟨hr.1, hr.2.trans hn⟩⟩

/-- Lemma 12.1 (`12-spectra.tex:3-7`), local and global dimensions of a nonzero finite Borel measure. -/
theorem local_and_global_dimensions {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    ((∀ᵐ x ∂μ, (α : EReal) ≤ lowerLocalDim μ x) →
      ∀ G : Set X, MeasurableSet G → 0 < μ G → (α : EReal) ≤ hausdorffDim G) ∧
    ((∀ᵐ x ∂μ, upperLocalDim μ x ≤ α) →
      ∃ G : Set X, MeasurableSet G ∧ μ Gᶜ = 0 ∧ packingDim G ≤ α) := by
  -- The estimates also apply when the total mass is zero.
  have := hμ
  constructor
  · intro hae G hG hpos
    have hne : G.Nonempty := by
      by_contra! h
      simp only [h, measure_empty, lt_irrefl] at hpos
    have hnonneg := hausdorffDim_nonneg hne
    rcases hα.eq_or_lt with hzero | -
    · rw [← hzero, EReal.coe_zero]
      exact hnonneg
    by_contra! hlt
    obtain ⟨s, hsG, hsα⟩ := EReal.exists_between_coe_real hlt
    have hs : 0 ≤ s := EReal.coe_nonneg.1 (hnonneg.trans hsG.le)
    let A (n : ℕ) := {x | ∀ r ∈ Ioo (0 : ℝ) (1 / (n + 1)),
      μ (Metric.ball x r) ≤ (ENNReal.ofReal r) ^ s}
    have hA (n : ℕ) : MeasurableSet (A n) :=
      (isClosed_ballMass_le_rpow μ s _).measurableSet
    have haeA : ∀ᵐ x ∂μ, x ∈ ⋃ n, A n := by
      filter_upwards [hae] with x hx
      obtain ⟨n, hn⟩ := exists_smallBallScale (eventually_ballMass_le_rpow (hsα.trans_le hx))
      exact mem_iUnion.2 ⟨n, hn⟩
    have hnull : μ (⋃ n, A n)ᶜ = 0 := mem_ae_iff.1 (show (⋃ n, A n) ∈ ae μ from haeA)
    have hUnion : 0 < μ (⋃ n, G ∩ A n) := by
      rwa [← inter_iUnion, measure_inter_conull hnull]
    obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hUnion.ne'
    have hdim := le_hausdorffDim_of_ballMass_le (hG.inter (hA n)) hn hs (ρ := 1 / (n + 1))
      (by positivity) (fun _ hx => hx.2)
    exact hsG.not_ge (hdim.trans (hausdorffDim_mono inter_subset_left))
  · intro hae
    let s (j : ℕ) : ℝ := α + 1 / (j + 1)
    have hs (j : ℕ) : α < s j := lt_add_of_pos_right _ (by positivity)
    let A (j n : ℕ) := {x | ∀ r ∈ Ioo (0 : ℝ) (1 / (n + 1)),
      (ENNReal.ofReal r) ^ (s j) ≤ μ (Metric.ball x r)}
    let H (j : ℕ) := ⋃ n, A j n
    have hH (j : ℕ) : ∀ᵐ x ∂μ, x ∈ H j := by
      filter_upwards [hae] with x hx
      obtain ⟨n, hn⟩ :=
        exists_smallBallScale (eventually_rpow_le_ballMass (hx.trans_lt (EReal.coe_lt_coe_iff.2 (hs j))))
      exact mem_iUnion.2 ⟨n, hn⟩
    refine ⟨⋂ j, H j, MeasurableSet.iInter (fun j => MeasurableSet.iUnion fun n =>
      (isClosed_rpow_le_ballMass μ (s j) _).measurableSet), ?_, ?_⟩
    · exact mem_ae_iff.1 (ae_all_iff.2 hH |>.mono fun _ hx => mem_iInter.2 hx)
    · have hdim (j : ℕ) : packingDim (⋂ j, H j) ≤ (s j : EReal) := by
        refine (packingDim_mono (iInter_subset H j)).trans ?_
        rw [show H j = ⋃ n, A j n from rfl, packingDim_iUnion]
        exact iSup_le fun n => (packingDim_le_upperBoxDim (A j n)).trans
          (upperBoxDim_le_of_rpow_le_ballMass (ρ := 1 / (n + 1)) (by positivity) fun _ hx => hx)
      by_contra! hlt
      obtain ⟨b, hbα, hbG⟩ := EReal.exists_between_coe_real hlt
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 (EReal.coe_lt_coe_iff.1 hbα))
      have hj' : s j < b := (lt_sub_iff_add_lt.mp hj).trans_eq' (add_comm _ _)
      exact hbG.not_ge ((hdim j).trans (EReal.coe_lt_coe_iff.2 hj').le)

end MatrixChaos.Provider
