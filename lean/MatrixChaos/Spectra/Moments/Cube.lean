module

public import MatrixChaos.Spectra.Moments.Partition
import MatrixChaos.Common.Partition.Scales
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Conversion from normalized cube moments to the triadic partition-sum estimates. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Lebesgue volume of the closed cube `closedCube a r hr` is `r ^ d`. -/
theorem energyLimit_closedCube_volume (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume (closedCube a r hr) = ENNReal.ofReal (r ^ d) := by
  rw [closedCube, (PiLp.volume_preserving_ofLp _).measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, Real.volume_pi_closedBall _ (by positivity)]
  simp [show 2 * (r / 2) = r by ring]

private theorem energyLimit_cube_denormalize
    (μ : Ω → Measure (EuclideanSpace ℝ (Fin d))) {q C s : ℝ}
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (h : let Q := closedCube a r hr
      let F := fun ω => (μ ω Q / volume Q) ^ q
      AEMeasurable F P ∧ (∫⁻ ω, F ω ∂P) ≤ ENNReal.ofReal (C * r ^ s)) :
    let Q := closedCube a r hr
    AEMeasurable (fun ω => μ ω Q ^ q) P ∧
      (∫⁻ ω, μ ω Q ^ q ∂P) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) * q + s)) := by
  let Q := closedCube a r hr
  have hν : volume Q = ENNReal.ofReal (r ^ d) := energyLimit_closedCube_volume a hr
  have hν0 : volume Q ≠ 0 := by rw [hν]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hνt : volume Q ≠ ⊤ := by rw [hν]; exact ENNReal.ofReal_ne_top
  have he (ω : Ω) : μ ω Q ^ q = volume Q ^ q * (μ ω Q / volume Q) ^ q := by
    have hm : volume Q * (μ ω Q / volume Q) = μ ω Q := by
      rw [mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hν0 hνt, mul_one]
    calc
      _ = (volume Q * (μ ω Q / volume Q)) ^ q := congrArg (· ^ q) hm.symm
      _ = _ := by rw [ENNReal.mul_rpow_eq_ite]; simp [hν0, hνt]
  change AEMeasurable (fun ω => μ ω Q ^ q) P ∧
    (∫⁻ ω, μ ω Q ^ q ∂P) ≤ _
  simp only [he]
  refine ⟨aemeasurable_const.mul h.1, ?_⟩
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hν0 hνt)]
  refine (mul_le_mul' le_rfl h.2).trans_eq ?_
  rw [hν, ENNReal.ofReal_rpow_of_pos (pow_pos hr _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hr.le _) _)]
  apply congrArg ENNReal.ofReal
  rw [← Real.rpow_natCast_mul hr.le, mul_left_comm, ← Real.rpow_add hr]

private theorem energyLimit_cubeCells_mean
    (μ : Ω → Measure (EuclideanSpace ℝ (Fin d))) {q C s : ℝ} (hC : 0 ≤ C)
    (h : ∀ a r, ∀ hr : 0 < r, r ≤ 1 → let Q := closedCube a r hr
      let F := fun ω => (μ ω Q / volume Q) ^ q
      AEMeasurable F P ∧ (∫⁻ ω, F ω ∂P) ≤ ENNReal.ofReal (C * r ^ s))
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N in atTop,
      AEMeasurable (fun ω => ∑ Q ∈ cubeCells a r hr N, μ ω Q ^ q) P ∧
      (∫⁻ ω, ∑ Q ∈ cubeCells a r hr N, μ ω Q ^ q ∂P) ≤
        (ENNReal.ofReal C * ENNReal.ofReal r ^ ((d : ℝ) * q + s)) *
          (3 : ℝ≥0∞) ^ (-(N : ℝ) * ((d : ℝ) * (q - 1) + s)) := by
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hR : 0 < R := hr
  have hsmall := (tendsto_nhdsWithin_iff.1 (tendsto_triadicRadius hR)).1.eventually
    (eventually_lt_nhds (zero_lt_one : (0 : ℝ≥0) < 1))
  filter_upwards [hsmall] with N hN
  let ρ := r / (3 : ℝ) ^ N
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hcast : ((R / (3 : ℝ≥0) ^ N : ℝ≥0) : ℝ) = ρ := by
    rfl
  have hρ1 : ρ ≤ 1 := by
    rw [← hcast]
    exact_mod_cast hN.le
  let cells := cubeCells a r hr N
  let s' := (d : ℝ) * q + s
  have hcell (Q : Set (EuclideanSpace ℝ (Fin d))) (hQ : Q ∈ cells) :
      AEMeasurable (fun ω => μ ω Q ^ q) P ∧
        (∫⁻ ω, μ ω Q ^ q ∂P) ≤ ENNReal.ofReal (C * ρ ^ s') := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hQ
    exact energyLimit_cube_denormalize μ _ hρ (h _ ρ hρ hρ1)
  have hc : cells.card ≤ (3 ^ N) ^ d := by
    calc
      _ ≤ (Finset.univ : Finset (Fin d → Fin (3 ^ N))).card := Finset.card_image_le
      _ = _ := by simp
  change AEMeasurable (fun ω => ∑ Q ∈ cells, μ ω Q ^ q) P ∧ _
  refine ⟨Finset.aemeasurable_fun_sum _ (fun Q hQ => (hcell Q hQ).1), ?_⟩
  rw [lintegral_finsetSum' _ (fun Q hQ => (hcell Q hQ).1)]
  refine (Finset.sum_le_sum fun Q hQ => (hcell Q hQ).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (cells.card : ℝ≥0∞) ≤ (3 : ℝ≥0∞) ^ ((N : ℝ) * d) := by
    rw [ENNReal.rpow_mul, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ← Nat.cast_ofNat,
      ← Nat.cast_pow, ← Nat.cast_pow]
    exact Nat.cast_le.mpr hc
  refine (mul_le_mul' hcard le_rfl).trans_eq ?_
  rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_pos hρ]
  have he : ENNReal.ofReal ρ = (↑(R / 3 ^ N) : ℝ≥0∞) := by
    rw [← hcast, ENNReal.ofReal_coe_nnreal]
  rw [he, triadicRadius_rpow]
  have hRr : (R : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hRr]
  calc
    _ = ENNReal.ofReal C * ENNReal.ofReal r ^ s' *
        ((3 : ℝ≥0∞) ^ ((N : ℝ) * d) * (3 : ℝ≥0∞) ^ (-(N : ℝ) * s')) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add _ _ (by norm_num) (by simp)]
      congr 2
      unfold s'
      ring

/-- The normalized cube moment estimates imply the almost-sure conclusions of Lemma 12.6(iii).
The assumptions on the rate function encode continuity on the orders in question and a
positive partition-rate bound at some positive order. -/
theorem energyLimit_ae_cube_consequences_of_normalized_moments (hd : 0 < d)
    (μ : Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (𝒰 : Set (EuclideanSpace ℝ (Fin d) × ℝ)) (h𝒰 : 𝒰.Countable)
    (hpos : ∀ U ∈ 𝒰, 0 < U.2) (hcover : (⋃ U : 𝒰, openCube U.1.1 U.1.2 (hpos U.1 U.2)) = univ)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0 : ℝ) ∉ I) {K : ℝ → ℝ} (hK : ContinuousOn K I)
    {p : ℝ} (hp : 0 < p) (hpI : p ∈ I) (hτp : K p < d * (p - 1))
    {u : ℚ} (hu : (u : ℝ) < 0) (huI : (u : ℝ) ∈ I)
    (hmoment : ∀ q ∈ I, ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ a r, ∀ hr : 0 < r, r ≤ 1 → let Q := closedCube a r hr
        let F := fun ω => (μ ω Q / volume Q) ^ q
        AEMeasurable F P ∧ (∫⁻ ω, F ω ∂P) ≤ ENNReal.ofReal (C * r ^ (-K q - ε))) :
    ∀ᵐ ω ∂P,
      (∀ U (hU : U ∈ 𝒰), ∀ q ∈ I, ∀ (hq : q ≠ 0),
        ((d * (q - 1) - K q : ℝ) : EReal) ≤
          lowerPartitionRate (μ ω) q (cubeCells U.1 U.2 (hpos U hU)) hq 1 (by decide)
            (fun N _ => cubeCells_nonempty U.1 U.2 (hpos U hU) N)
            (fun N _ => cubeCells_measurableSet U.1 U.2 (hpos U hU) N)) ∧
      (∀ x, μ ω {x} = 0) ∧
      ∀ V, IsOpen V → V.Nonempty → 0 < μ ω V := by
  let τ (q : ℝ) := d * (q - 1) - K q
  have hτ : ContinuousOn τ I :=
    ((continuous_id.sub continuous_const).const_mul (d : ℝ)).continuousOn.sub hK
  refine energyLimit_ae_cube_partition_consequences hd μ 𝒰 h𝒰 hpos hcover hI hI0 hτ hp hpI
    (sub_pos.2 hτp) hu huI ?_ ?_
  · intro U hU v hv
    obtain ⟨C, hC, h⟩ := hmoment v hv 1 zero_lt_one
    exact (energyLimit_cubeCells_mean μ hC h U.1 (hpos U hU)).mono fun _ hn => hn.1
  · intro U hU v hv b hb
    let ε := τ v - b
    have hε : 0 < ε := sub_pos.2 hb
    obtain ⟨C, hC, h⟩ := hmoment v hv ε hε
    refine ⟨ENNReal.ofReal C * ENNReal.ofReal U.2 ^ ((d : ℝ) * v + (-K v - ε)),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 (hpos U hU)).ne' ENNReal.ofReal_ne_top), ?_⟩
    have he : (d : ℝ) * ((v : ℝ) - 1) + (-K v - ε) = b := by unfold ε τ; ring
    exact (energyLimit_cubeCells_mean μ hC h U.1 (hpos U hU)).mono fun _ hn => by
      simpa only [he] using hn.2

end MatrixChaos
