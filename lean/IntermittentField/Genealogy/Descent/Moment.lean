module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Block.Factors.Scales
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.log_structureFn_sub_height_le

/-! # Lemma 9.1(1): moments of the cell matrices of the outer cube (`06:17`)

`E ⨍_Q |𝔹_{□_s,Q}|_F^p ≤ C` for `Q ∈ 𝒞_n(□_{s-2})`, `H_s(n) ≤ T`. From Proposition 4.1(2) applied with each
coordinate vector, and `|B|_F^p ≤ d^{p/2-1} Σ_α |Bᵗ e_α|^p`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `|B|_F^p ≤ d^{p/2-1} Σ_α |Bᵗ e_α|^p` for `p ≥ 2`. -/
theorem gndesc_matInner_rpow_le (hd : 0 < d) (B : Mat d) {p : ℝ} (hp : 2 ≤ p) :
    matInner B B ^ (p / 2) ≤
      (d : ℝ) ^ (p / 2 - 1) * ∑ a, vecNorm (matVecMul (matTranspose B) (Pi.single a 1)) ^ p := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set x : Fin d → ℝ := fun a ↦ vecNorm (matVecMul (matTranspose B) (Pi.single a 1)) with hx
  have hx0 : ∀ a, 0 ≤ x a := fun a ↦ vecNorm_nonneg _
  have hsum : matInner B B = ∑ a, x a ^ 2 := bkrem_matInner_self_eq_sum B
  have hconv := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin d))
    (fun _ ↦ (d : ℝ)⁻¹) (fun a ↦ x a ^ 2) (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, hd0.ne']) (fun a _ ↦ sq_nonneg _) (p := p / 2) (by linarith)
  have hpow : ∀ a, (x a ^ 2) ^ (p / 2) = x a ^ p := fun a ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx0 a)]; congr 1; push_cast; ring
  simp only [hpow, ← Finset.mul_sum] at hconv
  rw [hsum]
  have hnn : 0 ≤ ∑ a, x a ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have : (∑ a, x a ^ 2) = (d : ℝ) * ((d : ℝ)⁻¹ * ∑ a, x a ^ 2) := by field_simp
  rw [this, Real.mul_rpow hd0.le (by positivity)]
  calc (d : ℝ) ^ (p / 2) * ((d : ℝ)⁻¹ * ∑ a, x a ^ 2) ^ (p / 2)
      ≤ (d : ℝ) ^ (p / 2) * ((d : ℝ)⁻¹ * ∑ a, x a ^ p) := by gcongr
    _ = _ := by
      rw [Real.rpow_sub hd0, Real.rpow_one]; field_simp; rfl

/-- Abstract form of the Frobenius moment bound: for a finite family of random matrices. -/
theorem gndesc_lintegral_matInner_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set (Fin d → ℤ)} (hS : S.Finite) (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p)
    (B : S → Ω → Mat d) (hB : ∀ y, AEMeasurable (B y) μ) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ matInner (B y ω) (B y ω) ^ (p / 2)) ∂μ ≤
      ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1)) * ∑ a : Fin d, ∫⁻ ω, ENNReal.ofReal
        (cellAvg S fun y ↦ vecNorm (matVecMul (matTranspose (B y ω)) (Pi.single a 1)) ^ p) ∂μ := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ (p / 2 - 1) := by positivity
  have hnn : ∀ a : Fin d, ∀ ω, 0 ≤ cellAvg S fun y ↦
      vecNorm (matVecMul (matTranspose (B y ω)) (Pi.single a 1)) ^ p := fun a ω ↦ by
    have := hS.to_subtype
    have := Fintype.ofFinite S
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  have hmeas : ∀ a : Fin d, AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg S fun y ↦
      vecNorm (matVecMul (matTranspose (B y ω)) (Pi.single a 1)) ^ p)) μ := fun a ↦
    (gndesc_aemeasurable_cellAvg hS fun y ↦
      ((gndesc_continuous_vecNorm_transpose (Pi.single a 1)).measurable.pow_const
        p).comp_aemeasurable (hB y)).ennreal_ofReal
  have hpt : ∀ ω, cellAvg S (fun y ↦ matInner (B y ω) (B y ω) ^ (p / 2)) ≤
      (d : ℝ) ^ (p / 2 - 1) * ∑ a, cellAvg S fun y ↦
        vecNorm (matVecMul (matTranspose (B y ω)) (Pi.single a 1)) ^ p := fun ω ↦ by
    refine (gndesc_cellAvg_mono hS fun y ↦ gndesc_matInner_rpow_le hd (B y ω) hp).trans_eq ?_
    rw [gndesc_cellAvg_const_mul hS, gndesc_cellAvg_sum hS Finset.univ]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1) * ∑ a, cellAvg S fun y ↦
        vecNorm (matVecMul (matTranspose (B y ω)) (Pi.single a 1)) ^ p) ∂μ :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt ω)
    _ = _ := by
        simp_rw [ENNReal.ofReal_mul hd1, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a _]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ fun a _ ↦ hmeas a]

/-- The bound of Lemma 9.1(1) from the bounds of `𝒮_p(s; n)` in the directions `e_α`. -/
theorem gndesc_moment_of_structureFn (hd : 0 < d) (M : ABKModel d) {p : ℝ} (hp : 2 ≤ p) {n s : ℤ}
    (hns : n + 2 ≤ s) {E : ℝ}
    (hbound : ∀ a : Fin d, structureFn M (Pi.single a 1) p s n hns ≤ ENNReal.ofReal E) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω) ^ (p / 2)) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ (p / 2) * E) := by
  have := neZero_of_model M
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hz0 : latticePt n (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  have hmem : ∀ y : cellIndex d n (s - 2), (y : Fin d → ℤ) - 0 ∈ cellIndex d n (s - 2) :=
    fun y ↦ by simp
  have hBm : ∀ y : cellIndex d n (s - 2), AEMeasurable
      (cubeMatrix M.nu_pos s 0 (cube (latticePt n (y : Fin d → ℤ)) n)) M.P.toMeasure := fun y ↦ by
    obtain ⟨hm, hsub⟩ := gndesc_cell_subset (x := 0) hns (hmem y)
    rw [hz0] at hsub
    exact gndesc_aemeasurable_cubeMatrix M s 0 hm hsub
  refine (gndesc_lintegral_matInner_rpow_le (finite_cellIndex d n (s - 2)) hd hp
    (fun y ω ↦ cubeMatrix M.nu_pos s 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω) hBm).trans ?_
  have hB : ∀ (y : cellIndex d n (s - 2)) (ω : ℤ → ShellField d),
      cubeMatrix M.nu_pos s 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω =
      cellMatrix M.nu_pos hns (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω := fun y ω ↦ by
    have := cubeMatrix_eq_cellMatrix M.nu_pos hns (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω
    rwa [hz0] at this
  have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ (p / 2 - 1) := by positivity
  simp only [hB]
  calc _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1)) * ∑ a : Fin d, ENNReal.ofReal E := by
        gcongr with a
        exact hbound a
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd1, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.rpow_sub hd0, Real.rpow_one]
        field_simp

/-- `𝒮_p(s; n) ≤ C` in every unit direction when `H_s(n) ≤ T` (Proposition 4.1(2), upper bound). -/
theorem gndesc_structureFn_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T p : ℝ) (hp : 2 ≤ p) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n s : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R → height M.nu γ cstar s n ≤ T →
    ∀ hns : n + 2 ≤ s, ∀ e' : Vec d, vecNorm e' = 1 →
      structureFn M e' p s n hns ≤ ENNReal.ofReal C := by
  obtain ⟨c, γhat, C₀, Hstar, hc0, hc1, hγhat0, hγhat1, hC₀, hH, H⟩ :=
    log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  obtain ⟨γ₁, hγ₁0, -, hγ₁⟩ := bkfac_threshold hκ.1 (c := (c / p) ^ 2) (by positivity)
  have hp0 : 0 < p := by linarith
  refine ⟨Hstar, hH, Real.exp (C₀ * p + 3 / 2 * growthExponent d p * T),
    min γhat γ₁, lt_min hγhat0 hγ₁0, fun R hR γ hγ hγle hh M hM hRot n s hϱ hT hns e' he' ↦ ?_⟩
  have hγ' : γ ≤ γhat := hγle.trans (min_le_left _ _)
  obtain ⟨hhpos, hγh⟩ := hγ₁ γ hγ (hγle.trans (min_le_right _ _))
  have hh0 : 0 < γ * (blockLength κ γ : ℝ) := mul_pos hγ (by exact_mod_cast hhpos)
  have hpγ : p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    have hs : Real.sqrt (γ * blockLength κ γ) ≤ c / p := by
      calc _ ≤ Real.sqrt ((c / p) ^ 2) := Real.sqrt_le_sqrt hγh
        _ = c / p := Real.sqrt_sq (by positivity)
    rw [Real.rpow_neg hh0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 hh0)]
    calc p * Real.sqrt (γ * blockLength κ γ) ≤ p * (c / p) := by gcongr
      _ = c := by field_simp
  have := (H R hR γ hγ hγ' hh M hM hRot n hϱ p hp hpγ e' he' s hns).2.2.2
  refine this.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hsq : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hA),
    mul_le_mul_of_nonneg_left hsq (mul_nonneg (by linarith : (0 : ℝ) ≤ C₀) hp0.le)]

/-- **Lemma 9.1(1)** (`06:17`): `E ⨍_{Q ∈ 𝒞_n(□_{s-2})} |𝔹_{□_s,Q}|_F^p ≤ C`, for `H_s(n) ≤ T`; `C` and
`γ₀` depend only on `d, c*, κ, T, p`. -/
theorem gndesc_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T p : ℝ) (hp : 2 ≤ p) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n s : ℤ, n ≤ s - 2 → molecularRatio M.nu γ cstar (n + 2) ≤ R → height M.nu γ cstar s n ≤ T →
      haveI := neZero_of_model M
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω)
          (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω) ^ (p / 2)) ∂M.P.toMeasure ≤
        ENNReal.ofReal C := by
  obtain ⟨Hs, hHs, Cs, γs, hγs, H⟩ := gndesc_structureFn_le d hd cstar hcstar κ hκ T p hp
  refine ⟨Hs, hHs, (d : ℝ) ^ (p / 2) * Cs, γs, hγs, fun R hR γ hγ hγle hh M hM hRot n s hns hϱ hT ↦ ?_⟩
  exact gndesc_moment_of_structureFn (by omega) M hp (by omega) fun a ↦
    H R hR γ hγ hγle hh M hM hRot n s hϱ hT (by omega) _ (bkrem_vecNorm_single a)

end IntermittentField
