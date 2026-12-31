module

public import LagrangianIntermittency.Peclet.Faces.Def
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
import LagrangianIntermittency.Peclet.Faces.Holder
import LagrangianIntermittency.Peclet.Faces.Reduce
import IntermittentField.Block.Remainders.Columns
import LagrangianIntermittency.Peclet.Faces.Arith
import LagrangianIntermittency.Peclet.Lower.Growth
import LagrangianIntermittency.Frozen.chainOscillation_moment_growing_le
import LagrangianIntermittency.Cubes.Oscillation.Arith
import LagrangianIntermittency.Cubes.Oscillation.Height
import IntermittentField.Exponents.Oscillation.Sum.Sum
import LagrangianIntermittency.Cubes.Oscillation.Assemble
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Similarity.Moments.Err
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Ceiling.Basic.HeightBounds
import IntermittentField.Exponents.Dimension.Sphere
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations

/-! # The upper bound of Proposition 3.14 for `m ≥ n + k_b + 6` (`sections/05-peclet.tex:121-124`)

`(e.pe.cell)` on every cell `y + □_{n+2}`, Hölder's inequality with exponents `p h` and
`p h/(h-1)`, the exponential moments of the Hölder scale and Proposition 4.3 at `R = C_mol`,
`j = n + 3`. -/

public section

open MeasureTheory Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField IntermittentField.Dimension
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `E ≤ ∫ ⨍_{𝒞_n} U^p` as soon as, almost surely, `U` bounds the increments of the coordinate
solutions on every cell in the sense of `lifaces_zint_le`. -/
theorem lifaces_le_of_cells (M : ABKModel d) {m n : ℤ} (i : Fin d) {p : ℝ} (hp : 0 ≤ p)
    {B : Fin d → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ}
    (hB : ∀ᵐ ω ∂M.P.toMeasure, haveI := neZero_of_model M
      ∀ z ∈ cellIndex d n (m - 2), ∀ k : Fin d, ∀ t ∈ cube (0 : Vec d) 0,
      |(3 : ℝ) ^ (-n) * (continuousSolution M m (Pi.single k 1) ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
      continuousSolution M m (Pi.single k 1) ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ≤ B k z ω) :
    lifacesE M n m p i ≤ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      (∑ k, B k y ω) ^ p) ∂M.P.toMeasure := by
  have hN := neZero_of_model M
  have := isProbabilityMeasure_sphereProb (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold lifacesE
  refine lintegral_mono_ae ?_
  filter_upwards [hB] with ω hω
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
    (∑ k, B k y ω) ^ p)) fun ξ ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq (by simp)
  have hξ : ∀ k, |WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)) k| ≤ 1 := fun k ↦
    (PiLp.norm_apply_le (ξ : EuclideanSpace ℝ (Fin d)) k).trans (by simp)
  exact gndesc_cellAvg_mono (finite_cellIndex d n (m - 2)) fun y ↦
    lifaces_zint_le M m n y ω i hp (fun k ↦ hω y y.2 k) _ hξ

/-- **The upper bound for `m ≥ n + k_b + 6`**. -/
theorem lifaces_far (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ) (hCmol : 0 ≤ Cmol) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∃ c C γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + kb + 6 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) → ∀ i : Fin d,
      lifacesE M n m p i ≤ ENNReal.ofReal (Real.exp (growthExponent d p * γ * (m - n) * Real.log 3 +
        C * p + C / blockLength κ γ * growthExponent d p * γ * (m - n))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨kb, hkb, HP⟩ := chainOscillation_moment_growing_le d hd
  obtain ⟨cx, γx, CP, Hx, hcx, hcx1, hγx, hCP, hHx, HP'⟩ := HP cstar hcstar κ hκ
  obtain ⟨Creg, γSS, hCreg, hγSS, -, -, Hh⟩ := lifaces_holder d cstar hcstar.1
  obtain ⟨γ₂, hγ₂, H₂⟩ := Peclet.lipec_le_blockLength hκ.1 (Hx * (1 + Cmol))
  set K₀ := Creg * (3 : ℝ) ^ (3 / 2 : ℝ) with hK₀
  set a := K₀ * (1 + Creg) * Real.exp (Real.log 3 / 4 * (Creg + 2)) with ha
  have hK₀1 : 1 ≤ K₀ := one_le_mul_of_one_le_of_one_le hCreg
    (Real.one_le_rpow (by norm_num) (by norm_num))
  have ha1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK₀1 (by linarith))
    (Real.one_le_exp (mul_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
      (by linarith)))
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdaC : 1 ≤ (d : ℝ) * a * CP :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hdr ha1) hCP
  have hC₀0 : 0 ≤ Real.log ((d : ℝ) * a * CP) := Real.log_nonneg hdaC
  have hK0 : 0 ≤ CP * (1 + Cmol) := mul_nonneg (by linarith) (by linarith)
  have hcR : 0 < 1 / (2 * Creg) := by positivity
  refine ⟨kb, hkb, min (cx / 2) (1 / (2 * Creg)),
    Real.log ((d : ℝ) * a * CP) + 2 * (2 + 3 * (CP * (1 + Cmol))) + 1,
    min (min γx γSS) (min γ₂ (1 / 256)), lt_min (by positivity) hcR,
    (min_le_left _ _).trans (by linarith), by linarith,
    lt_min (lt_min hγx hγSS) (lt_min hγ₂ (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγle M hM hrot n m hnm hmol p hp hpc i
  have hγx' : γ ≤ γx := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγSS' : γ ≤ γSS := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ₂' : γ ≤ γ₂ := hγle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ256 : γ ≤ 1 / 256 := hγle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hHxh : Hx * (1 + Cmol) ≤ blockLength κ γ := H₂ γ hγ hγ₂'
  have hh4 : (4 : ℝ) ≤ blockLength κ γ := Peclet.lipec_four_le_blockLength hκ.1 hγ hγ256
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = blockLength κ γ := ⟨_, rfl⟩
  rw [← hh] at hHxh hh4 hmol hpc ⊢
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hmolC : molecularRatio M.nu γ cstar (n + 2) ≤ Cmol :=
    hmol.trans (div_le_self hCmol (by linarith))
  have hγh : 0 < γ * h := mul_pos hγ hh0
  set c := min (cx / 2) (1 / (2 * Creg)) with hc
  have hc0 : 0 < c := lt_min (by positivity) hcR
  have hcc : c ≤ cx / 2 := min_le_left _ _
  have hcC : c ≤ 1 / (2 * Creg) := min_le_right _ _
  -- the order `q = p h/(h - 1)` of Proposition 4.3
  set q := p * h / (h - 1) with hq
  have hpq : p ≤ q := by rw [hq, le_div_iff₀ hh1]; nlinarith
  have hq2p : q ≤ 2 * p := by rw [hq, div_le_iff₀ hh1]; nlinarith
  have hq0 : 0 < q := by linarith
  have hqc : q ≤ cx * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    have h2 : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
    have h3 := mul_le_mul_of_nonneg_right hcc h2
    linarith
  have hlam : p * h * (Real.log 3 / 4) ≤ (8 * Creg * γ)⁻¹ :=
    lifaces_lam_le hCreg hγ hh0 hp hc0 hcC hpc
  -- the Hölder scale
  obtain ⟨X, hXm, hXe, hXp⟩ := Hh γ hγSS' M hM n
  set I := cellIndex d n (m - 2) with hI
  have : Finite I := (finite_cellIndex d n (m - 2)).to_subtype
  have : Fintype I := Fintype.ofFinite I
  have : Nonempty I := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  set A : Fin d → I → (ℤ → ShellField d) → ℝ :=
    fun _ y ω ↦ K₀ * (3 : ℝ) ^ (X (latticePt n y) ω / 4) with hA
  set F : Fin d → I → (ℤ → ShellField d) → ℝ :=
    fun k y ω ↦ chainOscillation M m (Pi.single k 1) n y (n + 3) ω with hF
  have hAm : ∀ k y, Measurable (A k y) := fun k y ↦
    ((Real.continuous_const_rpow (by norm_num : (3 : ℝ) ≠ 0)).measurable.comp
      ((hXm (latticePt n y)).div_const 4)).const_mul _
  have hFm : ∀ k y, Measurable (F k y) := fun k y ↦
    limomA_measurable_chainOscillation M m (Pi.single k 1) (by omega) y.2
  have hA0 : ∀ k y ω, 0 ≤ A k y ω := fun k y ω ↦ mul_nonneg (by linarith) (by positivity)
  have hF0 : ∀ k y ω, 0 ≤ F k y ω := fun k y ω ↦ by
    have := neZero_of_model M
    exact exosc_cubeOscillation_nonneg _ _ _
  -- `E ≤ ∫ ⨍ U^p`
  set U : I → (ℤ → ShellField d) → ℝ := fun y ω ↦ ∑ k, A k y ω * F k y ω with hU
  have hEU : lifacesE M n m p i ≤ ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ U y ω ^ p) ∂M.P.toMeasure := by
    classical
    set B : Fin d → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun k z ω ↦
      K₀ * (3 : ℝ) ^ (X (latticePt n z) ω / 4) *
        chainOscillation M m (Pi.single k 1) n z (n + 3) ω with hBdef
    refine lifaces_le_of_cells M i hp0.le (B := B) ?_
    filter_upwards [hXp m (by omega)] with ω hω z hz k t ht
    exact hω z hz k i t ht
  -- the two moments
  have hp' : 1 ≤ p * h := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hAint : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ A k y ω ^ (p * h)) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (a ^ (p * h)) := fun k _ ↦ by
    refine limomA_lintegral_cellAvg_le M.P.toMeasure I (fun y ω ↦ A k y ω ^ (p * h))
      (fun y ↦ (Real.continuous_rpow_const (by positivity)).measurable.comp (hAm k y))
      (fun y ω ↦ Real.rpow_nonneg (hA0 k y ω) _) fun y ↦ ?_
    exact lifaces_scale_moment M.P.toMeasure (X (latticePt n y)) (hXe (latticePt n y))
      (by linarith) (by linarith) hp' hlam
  set H := height M.nu γ cstar m (n + 3 - 2) with hH
  set b := CP * Real.exp (growthExponent d q / q * (H + CP / h * heightError Cmol H)) with hb
  have hb0 : 0 ≤ b := mul_nonneg (by linarith) (Real.exp_nonneg _)
  have hFint : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ F k y ω ^ q) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (b ^ q) := fun k _ ↦ by
    have := (HP' Cmol hCmol γ hγ hγx' (hh ▸ hHxh) M hM hrot (Pi.single k 1)
      (bkrem_vecNorm_single k) n m hnm hmolC (n + 3) le_rfl (by omega) q (hp.trans hpq) (hh ▸ hqc)).2
    rw [← hh] at this
    exact liosc_pow_of_root hq0 hb0 this
  have hhol : 1 / p = 1 / (p * h) + 1 / q := by
    rw [hq]; field_simp; ring
  have hmain := liosc_assemble M.P.toMeasure I (Finset.univ : Finset (Fin d)) (w := fun _ ↦ 1)
    (L := d) (fun _ _ ↦ zero_le_one) (by simp) (A := A) (F := F) (fun k _ ↦ hAm k)
    (fun k _ ↦ hFm k) (fun k _ ↦ hA0 k) (fun k _ ↦ hF0 k) (U := U)
    (fun y ω ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA0 k y ω) (hF0 k y ω))
    (fun y ω ↦ by simp [hU]) (r := p) (p := p * h) (q := q) (a := a) (b := b) (by linarith)
    (by positivity) hq0 hhol (by linarith) hb0 hAint hFint
  refine hEU.trans ((liosc_pow_of_root hp0 (by positivity) hmain).trans (ENNReal.ofReal_le_ofReal ?_))
  -- the constants
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hmn : (0 : ℝ) ≤ (m : ℝ) - n := by
    have : ((n : ℤ) : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
    linarith
  have hHG : H ≤ γ * ((m : ℝ) - n) * Real.log 3 := by
    have := height_le_mul_sub M.nu hγ hcstar.1 (m := m) (n := n + 3 - 2) (by omega)
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hγ.le)
      (Real.log_nonneg (by norm_num)))
    push_cast; linarith
  have hBG : heightError Cmol H ≤ (1 + Cmol) * (γ * ((m : ℝ) - n) * Real.log 3) :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hHG (by linarith))
  have hAp0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  exact lifaces_upper_exp hdaC (by linarith) hCmol hγ.le hmn (by linarith) hp0 hH0 hHG
    (liosc_heightError_nonneg hCmol hH0) hBG hAp0 (lifaces_ratio_le d hp0 (by linarith))

end LagrangianIntermittency
