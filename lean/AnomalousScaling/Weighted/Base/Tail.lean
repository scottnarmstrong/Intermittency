module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import Algsuperdiff.Section3.Cutoff.ShellIndependence
import AnomalousScaling.Weighted.Shells.Tails

/-!
# A positive-probability upper-tail event

The resampled sum in AZ 08:365 uses shells strictly above the top and the
window's fixed neighborhood. The weight is normalized at the top.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root Cutoff

variable {d : ℕ}

private theorem base_tail_weight_le_half {γ : ℝ} (hγ : γ ≤ 1 / 4) :
    (3 : ℝ) ^ (-(1 - γ)) ≤ 1 / 2 := by
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    (show -(1 - γ) ≤ -(3 / 4 : ℝ) by linarith only [hγ])).trans
  rw [Real.rpow_neg zero_le_three, one_div]
  refine inv_anti₀ (by norm_num) ?_
  calc
    (2 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num), Nat.cast_ofNat]
      norm_num
    _ ≤ ((3 : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num), Nat.cast_ofNat]
      congr 1
      ring

private theorem base_tail_weights {l top : ℤ} (hlt : l ≤ top) {γ : ℝ} (hγ : γ ≤ 1 / 4) :
    let S : Set {k : ℤ // l < k} := {k | top < k.1}
    let α := S.indicator fun k ↦ (3 : ℝ) ^ (-((1 - γ) * ((k.1 : ℝ) - top)))
    Summable α ∧ (∑' k, α k) ≤ 1 := by
  intro S α
  let e : ℕ ≃ S :=
    { toFun := fun n ↦ ⟨⟨top + (n : ℤ) + 1, by omega⟩, by change top < top + (n : ℤ) + 1; omega⟩
      invFun := fun k ↦ (k.1.1 - top - 1).toNat
      left_inv := fun n ↦ by
        change (top + (n : ℤ) + 1 - top - 1).toNat = n
        omega
      right_inv := fun k ↦ by
        have h := k.2
        change top < k.1.1 at h
        apply Subtype.ext
        apply Subtype.ext
        change top + ((k.1.1 - top - 1).toNat : ℤ) + 1 = k.1.1
        omega }
  let r := (3 : ℝ) ^ (-(1 - γ))
  have hr₀ : 0 ≤ r := Real.rpow_nonneg three_pos.le _
  have hr := base_tail_weight_le_half hγ
  let f := fun k : {k : ℤ // l < k} ↦ (3 : ℝ) ^ (-((1 - γ) * ((k.1 : ℝ) - top)))
  have he (n : ℕ) : f (e n).1 = r ^ (n + 1) := by
    change (3 : ℝ) ^ (-((1 - γ) * (((top + (n : ℤ) + 1 : ℤ) : ℝ) - top))) =
      ((3 : ℝ) ^ (-(1 - γ))) ^ (n + 1)
    rw [← Real.rpow_mul_natCast three_pos.le]
    congr 1
    push_cast
    ring
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    summable_geometric_two.comp_injective Nat.succ_injective
  have hd (n : ℕ) : f (e n).1 ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [he]
    exact pow_le_pow_left₀ hr₀ hr _
  have hsum : Summable (fun n ↦ f (e n).1) :=
    .of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg three_pos.le _) hd hgeom
  refine ⟨summable_subtype_iff_indicator.1 (e.summable_iff.1 hsum), ?_⟩
  rw [← tsum_subtype S f, ← e.tsum_eq]
  refine (hsum.tsum_le_tsum hd hgeom).trans_eq ?_
  simp only [pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

private theorem base_positive_shell_event {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    {E : Set Ω} (hE : MeasurableSet E) {X : Ω → ℝ} (hX : Measurable X)
    (hInt : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω ^ 2)) ∂μ ≤ 2)
    (htail : ∀ᵐ ω ∂μ, ω ∈ E ↔ X ω ≤ Real.sqrt (Real.log 4 / c)) :
    μ E ≠ 0 := by
  let B := Real.sqrt (Real.log 4 / c)
  have hB : 0 < B := Real.sqrt_pos.2 (div_pos (Real.log_pos (by norm_num)) hc)
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (c * X ω ^ 2))
  have hFm : Measurable F := ((hX.pow_const 2).const_mul c).exp.ennreal_ofReal
  have hsub : Eᶜ ≤ᵐ[μ] {ω | 4 ≤ F ω} := by
    filter_upwards [htail] with ω hω hmem
    have hlt : B < X ω := lt_of_not_ge (hω.not.1 hmem)
    have hlog : c * B ^ 2 = Real.log 4 := by
      dsimp only [B]
      rw [Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) hc.le)]
      field_simp
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le hlt.le 2) hc.le
    rw [hlog] at h
    change (4 : ℝ≥0∞) ≤ F ω
    have h' := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat] at h'
  have hbad : μ Eᶜ ≤ 2 / 4 := (measure_mono_ae hsub).trans
    ((meas_ge_le_lintegral_div hFm.aemeasurable (by norm_num) (by norm_num)).trans
      (ENNReal.div_le_div_right hInt _))
  intro h0
  rw [measure_compl hE (measure_ne_top _ _), h0, measure_univ, tsub_zero] at hbad
  have hhalf : (2 : ℝ≥0∞) / 4 = ENNReal.ofReal (2 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [hhalf, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hbad
  norm_num at hbad

/-- A fixed upper-shell event of positive probability on which the tail
in (08:365) has the required dimension-only bound. -/
theorem exists_base_upperShellEvent (d : ℕ) :
    ∃ B > (0 : ℝ), ∀ (M : ABKModel d), M.gamma ≤ 1 / 4 →
      ∀ (w : Window d) (top : ℤ), w.scale ≤ top →
      let E := {ω : ShellSeq d | (∑' k : {k : ℤ // top < k},
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 - M.gamma) * ((k.1 : ℝ) - top))) *
          windowShellSize M.gamma k.1 w (ω k.1))) ≤ ENNReal.ofReal B}
      MeasurableSet[shellIndexSigma (Set.Ioi top)] E ∧ M.P.toMeasure E ≠ 0 := by
  obtain ⟨c, hc, _, hprob⟩ := windowShellSum_gaussian d
  let B := Real.sqrt (Real.log 4 / c)
  have hB : 0 < B := Real.sqrt_pos.2 (div_pos (Real.log_pos (by norm_num)) hc)
  refine ⟨B, hB, ?_⟩
  intro M hγ w top hlt E
  let ι := {k : ℤ // w.scale < k}
  let S : Set ι := {k | top < k.1}
  let f := fun k : ι ↦ (3 : ℝ) ^ (-((1 - M.gamma) * ((k.1 : ℝ) - top)))
  let α := S.indicator f
  let X := fun k : ι ↦ fun ω : ShellSeq d ↦ α k * windowShellSize M.gamma k.1 w (ω k.1)
  have hα (k : ι) : 0 ≤ α k := Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg three_pos.le _) k
  obtain ⟨hαs, hαsum⟩ := base_tail_weights hlt hγ
  obtain ⟨hXs, hInt⟩ := (hprob M w).1 α hα hαs hαsum
  have hMeas : MeasurableSet[shellIndexSigma (Set.Ioi top)] E := by
    let : MeasurableSpace (ShellSeq d) := shellIndexSigma (Set.Ioi top)
    apply measurableSet_le ?_ measurable_const
    refine Measurable.tsum (L := SummationFilter.unconditional _) fun k ↦ ?_
    exact (((measurable_windowShellSize _ _ _).comp
      (measurable_shellCoordinate_shellIndexSigma (Set.mem_Ioi.2 k.2))).const_mul _).ennreal_ofReal
  refine ⟨hMeas, ?_⟩
  have hE : MeasurableSet E := shellIndexSigma_le_borel _ _ hMeas
  let e : {k : ℤ // top < k} ≃ S :=
    { toFun := fun k ↦ ⟨⟨k.1, hlt.trans_lt k.2⟩, k.2⟩
      invFun := fun k ↦ ⟨k.1.1, k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htail : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ E ↔ (∑' k, X k ω) ≤ B := by
    filter_upwards [hXs] with ω hs
    have hXnonneg (k : ι) : 0 ≤ X k ω := mul_nonneg (hα k) (windowShellSize_nonneg _ _ _ _)
    have hsum : (∑' k : {k : ℤ // top < k},
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 - M.gamma) * ((k.1 : ℝ) - top))) *
          windowShellSize M.gamma k.1 w (ω k.1))) =
        ∑' k : ι, ENNReal.ofReal (X k ω) := by
      let g := fun k : ι ↦ ENNReal.ofReal (f k * windowShellSize M.gamma k.1 w (ω k.1))
      calc
        _ = ∑' k : S, g k.1 := (e.tsum_eq (fun k : S ↦ g k.1))
        _ = ∑' k : ι, S.indicator g k := tsum_subtype S g
        _ = _ := tsum_congr fun k ↦ by
          by_cases hk : k ∈ S
          · simp only [X, α, Set.indicator_of_mem hk, g]
          · simp only [X, α, Set.indicator_of_notMem hk, zero_mul, ENNReal.ofReal_zero]
    change _ ≤ ENNReal.ofReal B ↔ _
    rw [hsum, ← ENNReal.ofReal_tsum_of_nonneg hXnonneg hs,
      ENNReal.ofReal_le_ofReal_iff hB.le]
  have hmX : Measurable fun ω : ShellSeq d ↦ ∑' k, X k ω :=
    Measurable.tsum (L := SummationFilter.unconditional _) fun k : ι ↦
      ((measurable_windowShellSize M.gamma k.1 w).comp
        (measurable_pi_apply k.1 : Measurable fun ω : ShellSeq d ↦ ω k.1)).const_mul (α k)
  exact base_positive_shell_event hc hE hmX hInt htail

end AnomalousScaling.Weighted
