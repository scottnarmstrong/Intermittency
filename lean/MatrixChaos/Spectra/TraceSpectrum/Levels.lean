module

public import MatrixChaos.Spectra.Variational.Geometry
public import MatrixChaos.Frozen.Defs.traceSpectrum
public import MatrixChaos.Spectra.TraceSpectrum.Rates
import MatrixChaos.Spectra.Variational.Saturation
import MatrixChaos.Spectra.Variational.Value
import MatrixChaos.Spectra.ExactDimension.Restriction

/-! # The trace spectrum from rate bounds and levels (`12-spectra.tex:187–191`)

For one measure, lower bounds on the partition rates at the subcritical orders and lower bounds
on the dimensions of the levels give the limit of the partition exponents and the exact
dimension of every level.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} [NeZero d] {v : ℝ} {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}

/-- Step 1 beyond a saturation order `q₀`: the power comparison (`12-spectra.tex:187`). -/
private theorem traceSpectrum_le_lowerRate_mul (hd : 2 ≤ d) (hv : 0 < v) {q₀ p : ℝ}
    (hq₀ : q₀ ≠ 0) (hp : 1 ≤ p) (hI : qrRate d hd v hv (traceMinimizer d hd v hv q₀) = d)
    (hl : traceSpectrum d hd v hv q₀ ≤ lowerPartitionRate μ q₀ (cubeCells a r hr) hq₀
      1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
        (fun N _ => cubeCells_measurableSet a r hr N)) :
    traceSpectrum d hd v hv (q₀ * p) ≤ lowerPartitionRate μ (q₀ * p) (cubeCells a r hr)
      (mul_ne_zero hq₀ (zero_lt_one.trans_le hp).ne')
      1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
        (fun N _ => cubeCells_measurableSet a r hr N) := by
  rw [traceSpectrum_eq_at_traceMinimizer hd hv q₀ hI.le] at hl
  refine le_trans ?_ (le_lowerPartitionRate_mul_order μ _ _ _ _ hq₀ hp hl)
  refine (traceSpectrum_le_objective hd hv _ (traceMinimizer_spec hd hv q₀).1 hI.le).trans_eq ?_
  rw [hI]
  congr 1
  ring

/-- Step 1: the lower bound at every order (`12-spectra.tex:187`). -/
theorem traceSpectrum_le_lowerPartitionRate (hd : 2 ≤ d) (hv : 0 < v) (hv' : v < 2 * d)
    (hT : ∀ q : ℝ, q < 2 * d / v → ∀ hq : q ≠ 0,
      ((d * (q - 1) - traceK d hd v hv q : ℝ) : EReal) ≤
        lowerPartitionRate μ q (cubeCells a r hr) hq
          1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
            (fun N _ => cubeCells_measurableSet a r hr N)) {q : ℝ} (hq : q ≠ 0) :
    traceSpectrum d hd v hv q ≤ lowerPartitionRate μ q (cubeCells a r hr) hq
      1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
        (fun N _ => cubeCells_measurableSet a r hr N) := by
  have hgood (q : ℝ) (hq : q ≠ 0) (hlt : q < 2 * d / v)
      (hI : qrRate d hd v hv (traceMinimizer d hd v hv q) ≤ d) :
      traceSpectrum d hd v hv q ≤ lowerPartitionRate μ q (cubeCells a r hr) hq
        1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
          (fun N _ => cubeCells_measurableSet a r hr N) :=
    (traceSpectrum_eq_moment_at_admissible hd hv q hI).trans_le (hT q hlt hq)
  have hbeyond (q₀ : ℝ) (hq₀ : q₀ ≠ 0) (hlt : q₀ < 2 * d / v)
      (hI : qrRate d hd v hv (traceMinimizer d hd v hv q₀) = d) (hp : 1 ≤ q / q₀) :
      traceSpectrum d hd v hv q ≤ lowerPartitionRate μ q (cubeCells a r hr) hq
        1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
          (fun N _ => cubeCells_measurableSet a r hr N) := by
    have h := traceSpectrum_le_lowerRate_mul hd hv hq₀ hp hI (hgood q₀ hq₀ hlt hI.le)
    simpa only [mul_div_cancel₀ q hq₀] using h
  have hcrit := criticalOrder_lt_momentThreshold hv hv'
  obtain ⟨hc, hsq⟩ := criticalOrder_pos_and_sq hd hv
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · have hlt {x : ℝ} (hx : x < 0) : x < 2 * d / v := hx.trans (hc.trans hcrit)
    rcases traceMinimizer_negative_saturation hd hv with hall | ⟨q₀, hq₀, hI, hset⟩
    · exact hgood q hq (hlt hneg) (hall q hneg.le)
    · rcases le_total q₀ q with h | h
      · exact hgood q hq (hlt hneg) (hset.ge ⟨h, hneg.le⟩).2
      · exact hbeyond q₀ hq₀.ne (hlt hq₀) hI ((one_le_div_of_neg hq₀).2 h)
  · rcases le_total q (Real.sqrt (2 * d / v)) with h | h
    · exact hgood q hq (h.trans_lt hcrit) ((traceMinimizer_rate_le_iff_of_nonneg hd hv hpos.le).2 h)
    · refine hbeyond _ hc.ne' hcrit ?_ ((one_le_div hc).2 h)
      rw [traceMinimizer_rate_of_nonneg hd hv hc.le, hsq]

/-- Step 2: the levels of strict rate bound the upper partition rate (`12-spectra.tex:189`). -/
theorem upperPartitionRate_le_traceSpectrum (hd : 2 ≤ d) (hv : 0 < v) [IsLocallyFiniteMeasure μ]
    (hlev : ∀ z ∈ qrCone d, qrRate d hd v hv z < d →
      ((d - qrRate d hd v hv z : ℝ) : EReal) ≤ hausdorffDim
        (exactLevelSet μ (qrLevel d v z) (openCube a r hr) (openCube_isOpen a r hr)))
    {q : ℝ} (hq : q ≠ 0) :
    upperPartitionRate μ q (cubeCells a r hr) hq
      1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
        (fun N _ => cubeCells_measurableSet a r hr N) ≤ traceSpectrum d hd v hv q := by
  rw [traceSpectrum_eq_iInf_strict]
  refine le_iInf fun z => le_iInf fun hz => ?_
  refine (upperPartitionRate_le_of_level hd hq (hlev z hz.1 hz.2)).trans_eq ?_
  congr 1
  ring

/-- Step 3, upper bounds: the packing dimension of a level, and the empty levels
(`12-spectra.tex:190–191`). -/
theorem packingDim_traceLevel (hd : 2 ≤ d) (hv : 0 < v) [IsLocallyFiniteMeasure μ] {αm αp : ℝ}
    (hI : qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc αm αp)
    (hl : ∀ q : ℝ, ∀ hq : q ≠ 0, traceSpectrum d hd v hv q ≤
      lowerPartitionRate μ q (cubeCells a r hr) hq
        1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
          (fun N _ => cubeCells_measurableSet a r hr N)) (α : ℝ) :
    (α ∈ Icc αm αp →
      packingDim (exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr)) ≤
        (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
          (qrRate d hd v hv z : EReal)) ∧
    (α ∉ Icc αm αp → exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr) = ∅) := by
  have hdual := traceSpectrum_duality_nonzero hd hv hI α
  refine ⟨fun hα => ?_, fun hα => ?_⟩
  · rw [ite_eq_left hα] at hdual
    rw [← hdual]
    exact le_iInf fun q => le_iInf fun hq => (partitionRate_exactLevelSet hd a hr μ α hq).1.trans
      (EReal.sub_le_sub le_rfl (hl q hq))
  · rw [ite_eq_right hα] at hdual
    have hlt := hdual.trans_lt EReal.bot_lt_zero
    simp only [iInf_lt_iff] at hlt
    obtain ⟨q, hq, hneg⟩ := hlt
    exact (partitionRate_exactLevelSet hd a hr μ α hq).2.1
      ((EReal.sub_le_sub le_rfl (hl q hq)).trans_lt hneg)

/-- Step 3: a level containing the dimension given by its minimizer has exactly this Hausdorff and
packing dimension (`12-spectra.tex:191`). -/
theorem dimensions_traceLevel (hd : 2 ≤ d) (hv : 0 < v) [IsLocallyFiniteMeasure μ] {αm αp α : ℝ}
    (hI : qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d} = Icc αm αp)
    (hl : ∀ q : ℝ, ∀ hq : q ≠ 0, traceSpectrum d hd v hv q ≤
      lowerPartitionRate μ q (cubeCells a r hr) hq
        1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
          (fun N _ => cubeCells_measurableSet a r hr N))
    (hlev : ∀ z ∈ qrCone d, qrRate d hd v hv z < d →
      ((d - qrRate d hd v hv z : ℝ) : EReal) ≤ hausdorffDim
        (exactLevelSet μ (qrLevel d v z) (openCube a r hr) (openCube_isOpen a r hr)))
    (hend : α ∈ ({αm, αp} : Set ℝ) →
      (d : EReal) - (⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
        (qrRate d hd v hv z : EReal)) ≤
      hausdorffDim (exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr)))
    (hα : α ∈ Icc αm αp) :
    hausdorffDim (exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr)) =
        (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
          (qrRate d hd v hv z : EReal) ∧
      packingDim (exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr)) =
        (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
          (qrRate d hd v hv z : EReal) := by
  have hup := (packingDim_traceLevel hd hv hI hl α).1 hα
  have hHP := hausdorffDim_le_packingDim
    (exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr))
  have hlow : (d : EReal) - (⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
      (qrRate d hd v hv z : EReal)) ≤
      hausdorffDim (exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr)) := by
    by_cases he : α ∈ ({αm, αp} : Set ℝ)
    · exact hend he
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
      obtain ⟨w, hw, hwα, hwd⟩ := exists_traceLevel_strict_of_mem_Ioo hd hv hI
        ⟨lt_of_le_of_ne hα.1 (Ne.symm he.1), lt_of_le_of_ne hα.2 he.2⟩
      obtain ⟨z, hz, hzα, _, hmin⟩ := exists_traceLevel_rate_minimizer hd hv (hI.symm ▸ hα)
      rw [iInf_qrRate_eq_of_minimizer hz hzα hmin]
      have h := hlev z hz ((hmin w hw hwα).trans_lt hwd)
      rwa [hzα, EReal.coe_sub] at h
  exact ⟨le_antisymm (hHP.trans hup) hlow, le_antisymm hup (hlow.trans hHP)⟩

end MatrixChaos.Spectra
