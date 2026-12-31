module

public import IntermittentField.Inviscid.Coarse.CellMoment
public import IntermittentField.Inviscid.Coarse.CellSum
public import IntermittentField.Inviscid.Bridge.Diffusivity
import AnomalousScaling.Frozen.Defs.IsRotationInvariant

/-!
# Moments of `K_{a,ν}` (Lemma 7.2, first claim)

For `a > γ`, `q ≥ 1` and every `ν > 0`, `E[K_{a,ν}^q] ≤ C_{a,q}` (07:146-148): with
`b = max{q, (d+1)/(a-γ)}`, `K ≤ 1 + (∑_{n ≤ 0, z} (2·3^{(a-γ)n} G_{n,z})^b)^{1/b}` almost surely,
where `G_{n,z}` is the measurable majorant of `σ̄_n λ^{-1}(z + □_n; a_0)` with `E[G^b] ≤ C_b`
(`ivcoarse_cell_majorant`), and `σ̄_0 ≤ 2·3^{-γ n} σ̄_n` (`ivbridge_sigmaBar_bounds`); the sum over
the `3^{-dn}` cells is `ivcoarse_cellSum`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- One cell: `3^{an} σ̄_0 λ^{-1} ≤ 2·3^{(a-γ)n} σ̄_n λ^{-1}` after `ofReal`. -/
private theorem ivcoarse_term_le {a γ σ0 σn l : ℝ} {n : ℤ} {G : ℝ≥0∞} (hσ0 : 0 ≤ σ0)
    (h : σ0 ≤ 2 * (3 : ℝ) ^ (γ * ((0 - n : ℤ) : ℝ)) * σn)
    (hG : ENNReal.ofReal (σn * l) ≤ G) :
    ENNReal.ofReal ((3 : ℝ) ^ (a * n) * σ0 * l) ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ ((a - γ) * (n : ℝ))) * G := by
  rcases le_total 0 l with hl | hl
  · refine le_trans ?_ (mul_le_mul_right hG _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (3 : ℝ) ^ (a * n) * (3 : ℝ) ^ (γ * ((0 - n : ℤ) : ℝ)) = (3 : ℝ) ^ ((a - γ) * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    calc (3 : ℝ) ^ (a * n) * σ0 * l ≤ (3 : ℝ) ^ (a * n) * (2 * (3 : ℝ) ^ (γ * ((0 - n : ℤ) : ℝ)) * σn) * l := by
          gcongr
      _ = 2 * (3 : ℝ) ^ ((a - γ) * (n : ℝ)) * (σn * l) := by
          rw [← h3]; ring
  · have : (3 : ℝ) ^ (a * n) * σ0 * l ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hl
    rw [ENNReal.ofReal_of_nonpos this]
    exact zero_le

/-- The `q`-th moment of `ivcoarse_K`, uniformly in the viscosity `ν`. -/
theorem ivcoarse_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ a : ℝ, γ < a → ∀ q : ℝ, 1 ≤ q →
      ∃ C : ℝ, ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ν : {v : ℝ // 0 < v}, ∫⁻ ω, ivcoarse_K M a ν ω ^ q ∂M.P.toMeasure ≤ ENNReal.ofReal C := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γc, hγc, hcell⟩ := ivcoarse_cell_majorant d hd cstar hc
  obtain ⟨γB, hγB, hB⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  refine ⟨min γc γB, lt_min hγc hγB, fun γ hγ hγle a hγa q hq ↦ ?_⟩
  set b : ℝ := max q ((d + 1) / (a - γ)) with hbdef
  have hb1 : 1 ≤ b := hq.trans (le_max_left _ _)
  have hb0 : 0 < b := by linarith
  have hab : (d + 1 : ℝ) ≤ (a - γ) * b := by
    have h := le_max_right q ((d + 1) / (a - γ))
    rw [← hbdef, div_le_iff₀ (by linarith)] at h
    linarith
  obtain ⟨Cc0, hCc⟩ := hcell γ hγ (hγle.trans (min_le_left _ _)) b hb1
  set Cc : ℝ := max Cc0 0 with hCcdef
  have hCc0 : 0 ≤ Cc := le_max_right _ _
  have hlt : ENNReal.ofReal (1 / 3) < 1 := by
    rw [ENNReal.ofReal_lt_one]; norm_num
  have hfin : 2 ^ (b - 1) * (1 + ENNReal.ofReal (2 ^ b * Cc) * (1 - ENNReal.ofReal (1 / 3))⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hlt).ne')⟩)
  refine ⟨(2 ^ (b - 1) * (1 + ENNReal.ofReal (2 ^ b * Cc) * (1 - ENNReal.ofReal (1 / 3))⁻¹)).toReal,
    fun M hM hrot ν ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hfin]
  obtain ⟨s₀, -, hall⟩ := hB γ hγ (hγle.trans (min_le_right _ _)) M hM
  obtain ⟨-, -, hcmp, -⟩ := hall 0 ν
  choose G hGm hGae hGint using fun i : (Σ n : {n : ℤ // n ≤ 0}, ↥(cellIndex d n.1 0)) ↦
    hCc M hM hrot ν i.1.1 i.1.2 (ivcoarse_centre i.1.1 i.2.1)
  set f : (Σ n : {n : ℤ // n ≤ 0}, ↥(cellIndex d n.1 0)) → (ℤ → ShellField d) → ℝ≥0∞ :=
    fun i ω ↦ ENNReal.ofReal (2 * (3 : ℝ) ^ ((a - γ) * (i.1.1 : ℝ))) * G i ω with hf
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ∀ i, ENNReal.ofReal ((3 : ℝ) ^ (a * (i.1.1 : ℝ)) *
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
      (lowerEllipticity (1 / 4) (.finite 2) 1 (ivcoarse_centre i.1.1 i.2.1) i.1.1
        (coeffField ν.1 0 ω).toFun)⁻¹) ≤ f i ω := by
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [hGae i] with ω hω
    exact ivcoarse_term_le (Annealed.sigmaBar _ _).2.le ((hcmp i.1.1 i.1.2).2) hω
  have hK : ∀ᵐ ω ∂M.P.toMeasure, ivcoarse_K M a ν ω ^ q ≤
      2 ^ (b - 1) * (1 + ∑' i, f i ω ^ b) := by
    filter_upwards [hae] with ω hω
    have hS : ivcoarse_K M a ν ω ≤ 1 + (∑' i, f i ω ^ b) ^ (1 / b) := by
      unfold ivcoarse_K
      gcongr
      refine iSup_le fun n ↦ iSup_le fun hn ↦ iSup₂_le fun z hz ↦ ?_
      refine (hω ⟨⟨n, hn⟩, ⟨z, hz⟩⟩).trans ?_
      calc f ⟨⟨n, hn⟩, ⟨z, hz⟩⟩ ω = (f ⟨⟨n, hn⟩, ⟨z, hz⟩⟩ ω ^ b) ^ (1 / b) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hb0.ne', ENNReal.rpow_one]
        _ ≤ _ := ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun i ↦ f i ω ^ b) ⟨⟨n, hn⟩, ⟨z, hz⟩⟩)
            (by positivity)
    have hK1 : 1 ≤ ivcoarse_K M a ν ω := by
      unfold ivcoarse_K
      exact le_self_add
    calc ivcoarse_K M a ν ω ^ q ≤ ivcoarse_K M a ν ω ^ b :=
          ENNReal.rpow_le_rpow_of_exponent_le hK1 (le_max_left _ _)
      _ ≤ (1 + (∑' i, f i ω ^ b) ^ (1 / b)) ^ b := ENNReal.rpow_le_rpow hS hb0.le
      _ ≤ 2 ^ (b - 1) * (1 ^ b + ((∑' i, f i ω ^ b) ^ (1 / b)) ^ b) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hb1
      _ = _ := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hb0.ne', ENNReal.rpow_one, ENNReal.one_rpow]
  have hfm : ∀ i, Measurable fun ω ↦ f i ω ^ b := fun i ↦
    (measurable_const.mul (hGm i)).pow_const b
  have hfi : ∀ i, ∫⁻ ω, f i ω ^ b ∂M.P.toMeasure ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ ((a - γ) * (i.1.1 : ℝ))) ^ b * ENNReal.ofReal Cc := by
    intro i
    simp_rw [hf, ENNReal.mul_rpow_of_nonneg _ _ hb0.le]
    rw [lintegral_const_mul _ ((hGm i).pow_const b)]
    exact mul_le_mul_right ((hGint i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  calc ∫⁻ ω, ivcoarse_K M a ν ω ^ q ∂M.P.toMeasure
      ≤ ∫⁻ ω, 2 ^ (b - 1) * (1 + ∑' i, f i ω ^ b) ∂M.P.toMeasure := lintegral_mono_ae hK
    _ = 2 ^ (b - 1) * (1 + ∑' i, ∫⁻ ω, f i ω ^ b ∂M.P.toMeasure) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)),
          lintegral_add_left measurable_const, lintegral_tsum fun i ↦ (hfm i).aemeasurable]
        simp
    _ ≤ _ := by
        gcongr
        exact (ENNReal.tsum_le_tsum hfi).trans
          (ivcoarse_cellSum d hb1 hab Cc hCc0)
end IntermittentField
