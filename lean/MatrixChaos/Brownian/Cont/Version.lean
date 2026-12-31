module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Brownian.Cont.Restart
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.SmallTime
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Common.Law.Convergence

/-! # Continuous versions of the dyadic Euler limits

`E |H_{s+u} - H_s|_F⁴ ≤ M u²` for `s + u ≤ T`, from `H_{s+u} - H_s = (H'_u - Id) H_s` and the
eighth moments of the two factors (no independence is needed). The Kolmogorov criterion then gives
a version with continuous paths.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Brownian

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {C₀ : ℝ}
  {Sig : ℝ≥0 → ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}
  {H : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem continuous_frobNorm_pow (n : ℕ) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ => frobNorm A ^ n := by
  simpa only [Real.rpow_natCast] using
    continuous_frobNorm_rpow (d := d) (q := n) n.cast_nonneg

/-- The eighth moments of the dyadic limits are bounded locally in time. -/
private theorem exists_integral_frobNorm_pow_eight_le
    (hB : ∀ s Λ : ℝ≥0, IsEulerDriver P Λ C₀ (fun r ω => B (s + r) ω - B s ω) (Sig s))
    (hH : ∀ t, TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition t (2 ^ n))) atTop (H t))
    (T : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ≤ T, Integrable (fun ω => frobNorm (H s ω) ^ 8) P ∧
      ∫ ω, frobNorm (H s ω) ^ 8 ∂P ≤ K := by
  have := (hB 0 0).isProbabilityMeasure
  obtain ⟨C, hC, hmom⟩ := IsEulerDriver.integral_frobNorm_rpow_limit_sub_one_le
    (Ω := Ω) (d := d) 8 (by norm_num) C₀ T
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℝ, 0 ≤ c ∧ frobNorm (1 : Matrix (Fin d) (Fin d) ℝ) = c :=
    ⟨_, frobNorm_nonneg _, rfl⟩
  refine ⟨2 ^ (8 - 1) * (C * (T : ℝ) ^ 4 + c ^ 8), by positivity, fun s hsT => ?_⟩
  have hHs : TendstoInL2 P (fun n : ℕ =>
      eulerProd (fun r ω => B (0 + r) ω - B 0 ω) (uniformPartition s (2 ^ n))) atTop (H s) := by
    simp only [eulerProd_restart_zero (B := B)]
    exact hH s
  obtain ⟨hi, hI⟩ := hmom hsT (hB 0 s) hHs
  rw [show (8 : ℝ) / 2 = (4 : ℕ) by norm_num] at hI
  simp only [Real.rpow_ofNat, Real.rpow_natCast] at hi hI
  have hpt (ω : Ω) : frobNorm (H s ω) ^ 8 ≤
      2 ^ (8 - 1) * (frobNorm (H s ω - 1) ^ 8 + c ^ 8) := by
    refine (pow_le_pow_left₀ (frobNorm_nonneg _) ?_ 8).trans
      (add_pow_le (frobNorm_nonneg _) hc 8)
    rw [← hc1]
    refine le_trans (le_of_eq (congrArg frobNorm ?_)) (frobNorm_add_le _ _)
    exact (sub_add_cancel _ _).symm
  have hg : Integrable (fun ω => 2 ^ (8 - 1) * (frobNorm (H s ω - 1) ^ 8 + c ^ 8)) P :=
    (hi.add (integrable_const _)).const_mul _
  have hiH : Integrable (fun ω => frobNorm (H s ω) ^ 8) P := by
    refine hg.mono' ((continuous_frobNorm_pow 8).measurable.aestronglyMeasurable.comp_aemeasurable
      (hH s).aemeasurable) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (frobNorm_nonneg _) _)]
    exact hpt ω
  refine ⟨hiH, (integral_mono hiH hg hpt).trans ?_⟩
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const, probReal_univ,
    one_smul]
  refine mul_le_mul_of_nonneg_left (add_le_add (hI.trans ?_) le_rfl) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ s.coe_nonneg (NNReal.coe_le_coe.2 hsT) 4) hC

private theorem pow_four_le_of_le_mul {a b c u : ℝ} (hc : 0 ≤ c) (h : c ≤ a * b) (hu : 0 < u) :
    c ^ 4 ≤ (a ^ 8 / u ^ 2 + u ^ 2 * b ^ 8) / 2 := by
  refine (pow_le_pow_left₀ hc h 4).trans ?_
  have h2 := two_mul_le_add_sq (a ^ 4 / u) (u * b ^ 4)
  have e : 2 * (a ^ 4 / u) * (u * b ^ 4) = 2 * (a * b) ^ 4 := by
    field_simp
  rw [e, div_pow, mul_pow u, ← pow_mul, ← pow_mul] at h2
  linarith only [h2]

/-- The fourth moments of the increments of the dyadic limits, locally in time. -/
private theorem exists_integral_increment_le
    (hB : ∀ s Λ : ℝ≥0, IsEulerDriver P Λ C₀ (fun r ω => B (s + r) ω - B s ω) (Sig s))
    (hH : ∀ t, TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition t (2 ^ n))) atTop (H t))
    (T : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ s u : ℝ≥0, s + u ≤ T →
      Integrable (fun ω => frobNorm (H (s + u) ω - H s ω) ^ 4) P ∧
        ∫ ω, frobNorm (H (s + u) ω - H s ω) ^ 4 ∂P ≤ M * (u : ℝ) ^ 2 := by
  have := (hB 0 0).isProbabilityMeasure
  obtain ⟨C, hC, hmom⟩ := IsEulerDriver.integral_frobNorm_rpow_limit_sub_one_le
    (Ω := Ω) (d := d) 8 (by norm_num) C₀ T
  obtain ⟨K, hK, h8⟩ := exists_integral_frobNorm_pow_eight_le hB hH T
  refine ⟨((C + K) / 2).toNNReal, fun s u hsu => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hmeas : AEStronglyMeasurable (fun ω => frobNorm (H (s + u) ω - H s ω) ^ 4) P := by
    have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
    exact (continuous_frobNorm_pow 4).measurable.aestronglyMeasurable.comp_aemeasurable
      ((hH (s + u)).aemeasurable.sub (hH s).aemeasurable)
  rcases eq_zero_or_pos u with rfl | hu
  · simp [frobNorm, frob]
  obtain ⟨L', hL'⟩ := (hB s u).exists_limit_dyadic
  simp only [eulerProduct_eq_eulerProd, one_smul] at hL'
  have hrestart : H (s + u) =ᵐ[P] fun ω => L' ω * H s ω :=
    ae_eq_mul_of_dyadicLimit (hB 0 (s + u)) (hH s) hL' (hH (s + u))
  obtain ⟨hi', hI'⟩ := hmom (le_add_self.trans hsu) (hB s u) hL'
  rw [show (8 : ℝ) / 2 = (4 : ℕ) by norm_num] at hI'
  simp only [Real.rpow_ofNat, Real.rpow_natCast] at hi' hI'
  obtain ⟨hiH, hIH⟩ := h8 s (le_self_add.trans hsu)
  have hu' : (0 : ℝ) < u := NNReal.coe_pos.mpr hu
  have hsum : Integrable (fun ω => (frobNorm (L' ω - 1) ^ 8 / (u : ℝ) ^ 2 +
      (u : ℝ) ^ 2 * frobNorm (H s ω) ^ 8) / 2) P :=
    ((hi'.div_const _).add (hiH.const_mul _)).div_const _
  have hle : ∀ᵐ ω ∂P, frobNorm (H (s + u) ω - H s ω) ^ 4 ≤
      (frobNorm (L' ω - 1) ^ 8 / (u : ℝ) ^ 2 + (u : ℝ) ^ 2 * frobNorm (H s ω) ^ 8) / 2 := by
    filter_upwards [hrestart] with ω hω
    refine pow_four_le_of_le_mul (frobNorm_nonneg _) ?_ hu'
    refine le_trans (le_of_eq (congrArg frobNorm ?_)) (frobNorm_mul_le _ _)
    rw [hω, sub_mul, one_mul]
  have hif : Integrable (fun ω => frobNorm (H (s + u) ω - H s ω) ^ 4) P := by
    refine hsum.mono' hmeas (hle.mono fun ω h => ?_)
    rwa [Real.norm_of_nonneg (pow_nonneg (frobNorm_nonneg _) _)]
  refine ⟨hif, (integral_mono_ae hif hsum hle).trans ?_⟩
  rw [integral_div, integral_add (hi'.div_const _) (hiH.const_mul _), integral_div,
    integral_const_mul]
  have h1 : (∫ ω, frobNorm (L' ω - 1) ^ 8 ∂P) / (u : ℝ) ^ 2 ≤ C * (u : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact hI'.trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_left hIH (sq_nonneg (u : ℝ))
  linarith only [h1, h2]

/-- Dyadic Euler limits of a driver whose restarts at all times are drivers with one common
bound have a version with continuous paths. -/
theorem exists_continuousVersion_of_dyadicLimit
    (hB : ∀ s Λ : ℝ≥0, IsEulerDriver P Λ C₀ (fun r ω => B (s + r) ω - B s ω) (Sig s))
    (hH : ∀ t, TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition t (2 ^ n))) atTop (H t)) :
    ∃ Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t => Y t ω) ∧ ∀ t, Y t =ᵐ[P] H t := by
  have hX (t : ℝ≥0) : ∃ X : Ω → Fin d → Fin d → ℝ, Measurable X ∧ H t =ᵐ[P] X :=
    ⟨_, (hH t).aemeasurable.measurable_mk, (hH t).aemeasurable.ae_eq_mk⟩
  choose X hXm hXH using hX
  have hinc (T : ℝ≥0) : ∃ M : ℝ≥0, ∀ s ≤ T, ∀ t ≤ T,
      ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ (4 : ℝ) ∂P ≤ M * edist s t ^ (2 : ℝ) := by
    obtain ⟨M, hM⟩ := exists_integral_increment_le hB hH T
    have key : ∀ s u : ℝ≥0, s + u ≤ T →
        ∫⁻ ω, ‖X (s + u) ω - X s ω‖ₑ ^ (4 : ℝ) ∂P ≤ M * edist (s + u) s ^ (2 : ℝ) := by
      intro s u hsu
      obtain ⟨hi, hI⟩ := hM s u hsu
      have hd : edist (s + u) s = ENNReal.ofReal u := by
        rw [edist_dist, NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left,
          abs_of_nonneg u.coe_nonneg]
      rw [hd, ENNReal.rpow_two, ← ENNReal.ofReal_pow u.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul M.coe_nonneg]
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal hI)
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun ω => pow_nonneg (frobNorm_nonneg _) _)]
      refine lintegral_mono_ae ?_
      filter_upwards [hXH (s + u), hXH s] with ω h h'
      rw [← h, ← h', ← ofReal_norm, ENNReal.rpow_ofNat,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 4)
      refine (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).2 fun j => ?_
      exact abs_apply_le_frobNorm (H (s + u) ω - H s ω) i j
    refine ⟨M, fun s hs t ht => ?_⟩
    rcases le_total s t with h | h
    · obtain ⟨u, rfl⟩ := exists_add_of_le h
      rw [edist_comm]
      simp only [← ofReal_norm, norm_sub_rev (X s _)]
      simpa only [ofReal_norm] using key s u ht
    · obtain ⟨u, rfl⟩ := exists_add_of_le h
      exact key t u hs
  obtain ⟨Y, hYm, hYc, hYX⟩ := Kolmogorov.exists_continuous_modification_nnreal (P := P) (X := X)
    hXm (p := 4) (q := 2) (by norm_num) (by norm_num) hinc
  exact ⟨Y, hYm, hYc, fun t => (hYX t).trans (hXH t).symm⟩

end MatrixChaos.Brownian
