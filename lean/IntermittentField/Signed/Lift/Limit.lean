module

public import IntermittentField.Signed.Lift.Field
public import IntermittentField.Signed.Lift.FourierDeriv
public import IntermittentField.Signed.Lift.MollFourier
import IntermittentField.Signed.Mollify.Symbol
import MatrixChaos.Frozen.sobolevNegNorm_sq_eq_lintegral

/-!
# The Fourier bound for the mollified gradient

For `f ∈ L² ∩ L¹` with compact support and `L` as in `sglift_funPairing_molF`:
`∫ (1+4π²|ξ|²)^{-s} 4π²|ξ|² |𝓕ρ_ε(ξ)|² |𝓕f(ξ)|² dξ ≤ ‖L‖²_{H^{-s}}` for every `ε > 0` (the Fourier
formula for the `L¹ ∩ L²` field `∇(ρ_ε * f)`), and then, by Fatou as `ε → 0`, without `ρ_ε`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform MatrixChaos Filter Topology
open scoped ENNReal

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ}

private theorem sglift_enorm_sq_deriv {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hfc : HasCompactSupport f) (a : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
      ((fderiv ℝ (sglift_molF hε hf hfc) x (EuclideanSpace.single a 1) : ℝ) : ℂ)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.pi ^ 2 * ξ a ^ 2) *
        (‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d ε hε x : ℂ)) ξ‖ₑ ^ 2 *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ‖ₑ ^ 2) := by
  rw [sglift_fourier_fderiv, show 𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((sglift_molF hε hf hfc x : ℝ) : ℂ)) ξ =
    _ from sglift_fourier_conv hε hf ξ]
  have key : ∀ c B C : ℂ, ‖c * (B * C)‖ₑ ^ 2 = ‖c‖ₑ ^ 2 * (‖B‖ₑ ^ 2 * ‖C‖ₑ ^ 2) := fun c B C => by
    simp only [enorm_mul, mul_pow]
  rw [key]
  congr 1
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  simp [mul_pow, EuclideanSpace.inner_single_right]
  left; norm_num

private theorem sglift_sum_field {j : Fin d → Fin d} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) (hfc : HasCompactSupport f)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ a, ∑ b, ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
      ((sglift_field j (sglift_molF hε hf hfc) x a b : ℝ) : ℂ)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
        (‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d ε hε x : ℂ)) ξ‖ₑ ^ 2 *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ‖ₑ ^ 2) := by
  have hb : ∀ a, ∑ b, ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
      ((sglift_field j (sglift_molF hε hf hfc) x a b : ℝ) : ℂ)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.pi ^ 2 * ξ a ^ 2) *
        (‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d ε hε x : ℂ)) ξ‖ₑ ^ 2 *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ‖ₑ ^ 2) := fun a => by
    rw [Finset.sum_eq_single (j a)]
    · rw [← sglift_enorm_sq_deriv hε hf hfc a ξ]
      simp [sglift_field, sglift_entries]
    · intro b _ hb
      simp [sglift_field, sglift_entries, hb, Real.fourier_eq]
    · simp
  simp only [hb]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity), ← Finset.mul_sum,
    EuclideanSpace.norm_sq_eq]
  simp

private theorem sglift_field_entries {j : Fin d → Fin d} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) (hfc : HasCompactSupport f) (a b : Fin d) :
    Integrable (fun x => sglift_field j (sglift_molF hε hf hfc) x a b) ∧
      MemLp (fun x => sglift_field j (sglift_molF hε hf hfc) x a b) 2 := by
  unfold sglift_field sglift_entries
  by_cases h : b = j a
  · simp only [Matrix.of_apply, h, ite_true]
    have hc : Continuous fun x => fderiv ℝ (sglift_molF hε hf hfc : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single a 1) :=
      ((sglift_molF hε hf hfc).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport fun x => fderiv ℝ (sglift_molF hε hf hfc : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single a 1) := (sglift_molF hε hf hfc).hasCompactSupport.fderiv_apply ℝ _
    exact ⟨hc.integrable_of_hasCompactSupport hs, hc.memLp_of_hasCompactSupport hs⟩
  · simp only [Matrix.of_apply, h, ite_false]
    exact ⟨integrable_zero _ _ _, MeasureTheory.MemLp.zero⟩

/-- For every `ε > 0`: the Fourier bound for `∇(ρ_ε * f)` from the formula. -/
private theorem sglift_bound_eps {s : ℝ} (hs : 0 < s) {j : Fin d → Fin d} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) (hfc : HasCompactSupport f)
    {L : (Fin d → Fin d → TF d) → ℝ} (hL : IsLinearMap ℝ L)
    (hLf : ∀ (i : Fin d) (φ : TF d), L (Pi.single i (Pi.single (j i) φ)) =
      -∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) {B : ℝ≥0∞}
    (hB : sobolevNegNorm s L ≤ B) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
      (ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
        (‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d ε hε x : ℂ)) ξ‖ₑ ^ 2 *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ‖ₑ ^ 2)) ≤ B ^ 2 := by
  have h := sobolevNegNorm_sq_eq_lintegral hs (g := sglift_field j (sglift_molF hε hf hfc))
    (fun a b => (sglift_field_entries hε hf hfc a b).1) (fun a b => (sglift_field_entries hε hf hfc a b).2)
  simp only [sglift_sum_field hε hf hfc] at h
  rw [← h]
  exact pow_le_pow_left' (sglift_negNorm_field_le hε hf hfc hL hLf hB) 2

/-- **Fatou, `ε → 0`**: the bound of `sglift_bound_eps` without the mollifier. -/
theorem sglift_bound_lim {s : ℝ} (hs : 0 < s) {j : Fin d → Fin d}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) (hfc : HasCompactSupport f)
    {L : (Fin d → Fin d → TF d) → ℝ} (hL : IsLinearMap ℝ L)
    (hLf : ∀ (i : Fin d) (φ : TF d), L (Pi.single i (Pi.single (j i) φ)) =
      -∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) {B : ℝ≥0∞}
    (hB : sobolevNegNorm s L ≤ B) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
      (ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ‖ₑ ^ 2) ≤ B ^ 2 := by
  have hεn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  set h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n ξ =>
    ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
      (ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
        (‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d _ (hεn n) x : ℂ)) ξ‖ₑ ^ 2 *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ‖ₑ ^ 2)) with hh
  have hfc' : Continuous (𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.ofReal
  have hmeas : ∀ n, Measurable (h n) := fun n => by
    have hρ : Continuous (𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d _ (hεn n) x : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
        (sglift_rho_integrable d _ (hεn n)).ofReal
    have hw : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s) :=
      Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)
    exact (hw.measurable.ennreal_ofReal).mul
      ((by fun_prop : Measurable fun ξ : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).mul
        ((hρ.enorm.measurable.pow_const 2).mul (hfc'.enorm.measurable.pow_const 2)))
  have hlim : ∀ ξ, Tendsto (fun n => h n ξ) atTop (𝓝 (ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
      (ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ‖ₑ ^ 2))) := fun ξ => by
    have h1 : Tendsto (fun n : ℕ => 𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d _ (hεn n) x : ℂ)) ξ)
        atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => sgmol_norm_fourier_sub_one_le
        (sglift_rho_integrable d _ (hεn n)) (sglift_rho_nonneg d _ (hεn n)) (sglift_rho_integral d _ (hεn n))
        (fun _ hx => sglift_rho_zero_of_le d _ (hεn n) hx) ξ) ?_
      simpa [mul_assoc] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (2 * Real.pi) |>.mul_const ‖ξ‖
    have h2 := ((ENNReal.continuous_pow 2).tendsto _).comp h1.enorm
    simp only [enorm_one, one_pow] at h2
    have h3 : Tendsto (fun n => ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d _ (hεn n) x : ℂ)) ξ‖ₑ ^ 2 *
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ‖ₑ ^ 2) atTop
        (𝓝 (1 * ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ‖ₑ ^ 2)) :=
      ENNReal.Tendsto.mul_const h2 (Or.inl one_ne_zero)
    have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr (ENNReal.ofReal_ne_top (r := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)))
    have h5 := ENNReal.Tendsto.const_mul h4 (Or.inr (ENNReal.ofReal_ne_top (r := (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s))))
    simpa only [one_mul] using h5
  calc _ = ∫⁻ ξ, liminf (fun n => h n ξ) atTop :=
        lintegral_congr fun ξ => ((hlim ξ).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ξ, h n ξ) atTop := lintegral_liminf_le hmeas
    _ ≤ B ^ 2 := liminf_le_of_frequently_le' (Eventually.frequently
        (Eventually.of_forall fun n => sglift_bound_eps hs (hεn n) hf hfc hL hLf hB))

end IntermittentField
