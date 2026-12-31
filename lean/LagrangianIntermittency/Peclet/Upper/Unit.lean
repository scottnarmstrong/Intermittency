module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import IntermittentField.Frozen.Defs.chainOscillation
import LagrangianIntermittency.Peclet.Upper.Cover
import LagrangianIntermittency.Peclet.Upper.Deep
import LagrangianIntermittency.Peclet.Upper.Holder3
import LagrangianIntermittency.Peclet.Upper.Meas
import LagrangianIntermittency.Similarity.Moments.Upper
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Oscillation.Sum.Sum

/-!
# The unit-direction moment of Theorem 3.13, Step 4 (`sections/05:91-96`)

For a unit direction `e`, the pathwise bound `lipeu_deep` (with `j = n + 3`, `l = n_ν`), Hölder's
inequality with the exponents `2h, 2h, q/p` (`lipeu_expect_bound`) and the moments of `θ_z` and of the
cutoff depth `X` bound `E ⨍_{□_{m-2}} |∇u_m[e]|^p` by a constant times the `p`-th power of the
`q`-th moment bound `B` of the chain oscillation, `q = p h/(h-1)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `ofReal` of a cell average is the average of the `ofReal`s. -/
theorem lipeu_ofReal_cellAvg {s : Set (Fin d → ℤ)} [Fintype s] [Nonempty s] {f : s → ℝ}
    (hf : ∀ y, 0 ≤ f y) :
    ENNReal.ofReal (cellAvg s f) =
      (Fintype.card s : ℝ≥0∞)⁻¹ * ∑ y, ENNReal.ofReal (f y) := by
  unfold cellAvg
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ENNReal.ofReal_div_of_pos
    (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hf y,
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

/-- `3^{(n+3-l)/2} ≤ 3^{3/2} h^{1/(4γ)}` when `3^{n-l} ≤ h^{1/(2γ)}`. -/
theorem lipeu_scale_bound {γ h : ℝ} (hγ : 0 < γ) (hh0 : 0 < h) {n l : ℤ}
    (hscale : (3 : ℝ) ^ (n - l) ≤ h ^ (1 / (2 * γ))) :
    (3 : ℝ) ^ ((((n + 3 : ℤ) : ℝ) - l) / 2) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) * h ^ (1 / (4 * γ)) := by
  have h1 : (3 : ℝ) ^ ((((n + 3 : ℤ) : ℝ) - l) / 2) =
      (3 : ℝ) ^ (3 / 2 : ℝ) * ((3 : ℝ) ^ (n - l)) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ((3 : ℝ) ^ (n - l)) ^ (1 / 2 : ℝ) ≤ (h ^ (1 / (2 * γ))) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hscale (by norm_num)
    _ = h ^ (1 / (4 * γ)) := by
        rw [← Real.rpow_mul hh0.le]; congr 1; field_simp; ring

/-- The `p`-th power of a product bound, in `[0, ∞]`. -/
theorem lipeu_ofReal_pow_le {Kc T U V B p : ℝ} (hp : 0 ≤ p) (hKc : 0 ≤ Kc) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hB : 0 ≤ B) (h : B ≤ Kc * T * U * V) :
    ENNReal.ofReal (B ^ p) ≤ ENNReal.ofReal (Kc ^ p) *
      (ENNReal.ofReal (T ^ p) * ENNReal.ofReal (U ^ p) * ENNReal.ofReal V ^ p) := by
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hB h hp)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hV, Real.mul_rpow (by positivity) hU, Real.mul_rpow hKc hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hV hp]
  ring

/-- The `2h`-th moment of `((1+θ)^r)^p`, from the `(2hrp)`-th moment of `1 + θ`. -/
theorem lipeu_a_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {θ : Ω → ℝ≥0∞}
    (hθ : ∀ᵐ ω ∂μ, θ ω ≠ ⊤) {r p h q' K : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hq' : q' = r * p * (2 * h)) (hmom : ∫⁻ ω, (1 + θ ω) ^ q' ∂μ ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (((1 + (θ ω).toReal) ^ r) ^ p) ^ (2 * h) ∂μ ≤ ENNReal.ofReal K := by
  subst hq'
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hmom
  filter_upwards [hθ] with ω hω
  have e : (1 + θ ω) = ENNReal.ofReal (1 + (θ ω).toReal) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hω]
  have h0 : 0 ≤ 1 + (θ ω).toReal := by positivity
  rw [e, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul h0, ← Real.rpow_mul h0]

/-- The `2h`-th moment of `(3^{X/4})^p`, from an exponential moment of `X`. -/
theorem lipeu_b_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X : Ω → ℝ} {p h lam K : ℝ}
    (hh : 0 ≤ h) (hlam : lam = h * p / 2 * Real.log 3)
    (hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂μ ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (((3 : ℝ) ^ (X ω / 4)) ^ p) ^ (2 * h) ∂μ ≤ ENNReal.ofReal K := by
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) hmom
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    Real.rpow_def_of_pos (by norm_num)]
  congr 2; rw [hlam]; ring

/-- The assembly of Step 4: Hölder (`lipeu_expect_bound`) for the measurable majorant
`c0 · ⨍_y ⨍_w a b D^p`. -/
theorem lipeu_assemble {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Y W : Type*} [Fintype Y]
    [Fintype W] [Nonempty Y] [Nonempty W] {p q h : ℝ} (hp : 0 < p) (hh : 1 < h)
    (hq : q = p * h / (h - 1)) {a : Y → W → Ω → ℝ≥0∞} {b D : Y → Ω → ℝ≥0∞}
    (ha : ∀ y w, AEMeasurable (a y w) μ) (hb : ∀ y, AEMeasurable (b y) μ)
    (hD : ∀ y, AEMeasurable (D y) μ) {Ka Kb R c0 : ℝ≥0∞}
    (hKa : ∀ y w, ∫⁻ ω, a y w ω ^ (2 * h) ∂μ ≤ Ka) (hKb : ∀ y, ∫⁻ ω, b y ω ^ (2 * h) ∂μ ≤ Kb)
    (hc0 : c0 ≠ ⊤)
    (hR : (∫⁻ ω, (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, D y ω ^ q ∂μ) ^ (p / q) ≤ R) :
    AEMeasurable (fun ω ↦ c0 * ((Fintype.card Y : ℝ≥0∞)⁻¹ *
      ∑ y, ((Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, a y w ω * b y ω * D y ω ^ p))) μ ∧
    ∫⁻ ω, c0 * ((Fintype.card Y : ℝ≥0∞)⁻¹ *
      ∑ y, ((Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, a y w ω * b y ω * D y ω ^ p)) ∂μ ≤
      c0 * (Ka ^ (1 / (2 * h)) * Kb ^ (1 / (2 * h)) * R) := by
  refine ⟨AEMeasurable.const_mul (AEMeasurable.const_mul (Finset.aemeasurable_fun_sum _ fun y _ ↦
    AEMeasurable.const_mul (Finset.aemeasurable_fun_sum _ fun w _ ↦
      ((ha y w).mul (hb y)).mul ((hD y).pow_const _)) _) _) _, ?_⟩
  exact (lintegral_const_mul' _ _ hc0).trans_le <|
    mul_le_mul' le_rfl ((lipeu_expect_bound μ hp hh hq ha hb hD hKa hKb).trans (by gcongr))

/-- `⨍_{□_{m-2}} |∇u_m[ξ]|^p` in `[0, ∞]`, the integrand of `G_p(m)`. -/
@[expose] noncomputable def lipeu_avgGrad (M : ABKModel d) (m : ℤ) (p : ℝ) (ξ : Vec d)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  haveI := neZero_of_model M
  (volume (cube (0 : Vec d) (m - 2)))⁻¹ * (∫⁻ x in cube (0 : Vec d) (m - 2),
    ENNReal.ofReal (vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x) ^ p))

/-- **The unit-direction moment** (Theorem 3.13, Step 4, `sections/05:91-96`). -/
theorem lipeu_unit (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ Creg * Real.sqrt γSS ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γSS → ∀ p h : ℝ, 1 ≤ p → 2 ≤ h →
      h * p * Real.log 3 ≤ (4 * Creg * γ)⁻¹ →
      ∃ K : ℝ, 0 < K ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ l n m : ℤ,
        1 ≤ molecularRatio M.nu γ cstar l → l ≤ n → (3 : ℝ) ^ (n - l) ≤ h ^ (1 / (2 * γ)) →
        n + 6 ≤ m → ∀ (e : Vec d) (B : ℝ), 0 ≤ B →
        (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            chainOscillation M m e n y (n + 3) ω ^ (p * h / (h - 1))) ∂M.P.toMeasure) ^
          (1 / (p * h / (h - 1))) ≤ ENNReal.ofReal B →
        ∃ F : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable F M.P.toMeasure ∧
          (∀ᵐ ω ∂M.P.toMeasure, lipeu_avgGrad M m p e ω ≤ F ω) ∧
          ∫⁻ ω, F ω ∂M.P.toMeasure ≤ ENNReal.ofReal (K * B ^ p) := by
  obtain ⟨Cd, Cl, Creg, γSS, hCd, hCl, hCreg, hγSS, hγ32, hcap, hdeep⟩ := lipeu_deep d cstar hc
  obtain ⟨Cs, hCs, hth⟩ := lipeu_theta_moment d cstar hc
  refine ⟨Creg, γSS, hCreg, hγSS, hγ32, hcap, fun γ hγ hγS p h hp hh hlm ↦ ?_⟩
  have hh0 : 0 < h := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = Cd * Real.exp (Cl / γ) * (3 : ℝ) ^ (3 / 2 : ℝ) * h ^ (1 / (4 * γ)) :=
    ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = h * p / 2 * Real.log 3 := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : ℝ, q' = (1 + (d : ℝ) / γ) * p * (2 * h) := ⟨_, rfl⟩
  obtain ⟨Ka, hKa⟩ : ∃ Ka : ℝ, Ka = (1 + Cs * γ⁻¹ * Real.sqrt q') ^ q' := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = (1 + Creg) * Real.exp (lam * (Creg + 2)) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hq'1 : 1 ≤ q' := by
    have h0 : (0 : ℝ) ≤ (d : ℝ) / γ := by positivity
    have h1 : 1 ≤ (1 + (d : ℝ) / γ) * p := by nlinarith
    rw [hq']; nlinarith
  refine ⟨Kc ^ p * Ka ^ (1 / (2 * h)) * Kb ^ (1 / (2 * h)), by rw [hKc, hKa, hKb]; positivity,
    fun M hM l n m hl hln hscale hnm e B hB0 hD ↦ ?_⟩
  obtain ⟨X, hXm, hXe, hXp⟩ := hdeep γ hγS M hM (n + 3)
  have hfN := (finite_cellIndex d n (m - 2)).fintype
  have hfW := (finite_cellIndex d l n).fintype
  have hneN : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  have hneW : Nonempty (cellIndex d l n) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d l n⟩⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : cellIndex d n (m - 2) → Vec d, ∀ y, cc y =
      (0 : Vec d) + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨zc, hzc⟩ : ∃ zc : cellIndex d n (m - 2) → cellIndex d l n → Vec d, ∀ y w, zc y w =
      cc y + (3 : ℝ) ^ l • fun i ↦ (w.1 i : ℝ) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : cellIndex d n (m - 2) → cellIndex d l n → (ℤ → ShellField d) → ℝ≥0∞,
      ∀ y w ω, a y w ω = ENNReal.ofReal
        (((1 + (streamTheta M l m (zc y w) ω).toReal) ^ (1 + (d : ℝ) / γ)) ^ p) := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ≥0∞,
      ∀ y ω, b y ω = ENNReal.ofReal (((3 : ℝ) ^ (X (cc y) ω / 4)) ^ p) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ≥0∞,
      ∀ y ω, D y ω = ENNReal.ofReal (chainOscillation M m e n y (n + 3) ω) := ⟨_, fun _ _ ↦ rfl⟩
  have hD0 : ∀ y ω, 0 ≤ chainOscillation M m e n y (n + 3) ω := fun y ω ↦
    exosc_cubeOscillation_nonneg _ _ _
  have hscale' := lipeu_scale_bound hγ hh0 hscale
  have hpt : ∀ᵐ ω ∂M.P.toMeasure, ∀ (y : cellIndex d n (m - 2)) (w : cellIndex d l n),
      (volume (cube (zc y w) l))⁻¹ * ∫⁻ x in cube (zc y w) l, ENNReal.ofReal
        (vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0 x) ^ p) ≤
        ENNReal.ofReal (Kc ^ p) * (a y w ω * b y ω * D y ω ^ p) := by
    rw [ae_all_iff]; intro y; rw [ae_all_iff]; intro w
    have hc1 : cc y ∈ cube (0 : Vec d) (m - 2) := by
      simpa [hcc] using lipeu_mem_cube_of_cellIndex y.2
    have hsub1 : cube (cc y) (n + 3) ⊆ cube (0 : Vec d) m := lipeu_geom_outer hnm hc1
    have hsub2 : cube (zc y w) (l + 1) ⊆ cube (cc y) (n + 3 - 1) := by
      rw [show n + 3 - 1 = n + 2 by ring, hzc]
      exact lipeu_geom_inner hln (by simpa using lipeu_mem_cube_of_cellIndex w.2)
    filter_upwards [hXp m l (cc y) (zc y w) (by omega) hsub1 hsub2,
      lipeu_theta_ae_ne_top d cstar hc M γ hM l m (zc y w) hl] with ω hω hθ
    have hdom := cube_isDomain (zc y w) l
    have hB := lipeu_avg_pow_le (hdom.1.measure_pos volume hdom.2.2).ne' hdom.2.1.measure_lt_top.ne
      hp0.le (fun x ↦ vecNorm_nonneg _) (hω e hθ)
    refine hB.trans ?_
    have hV : cubeOscillation (cube (cc y) (n + 3)) (n + 3) (TwoLevel.solutionFun (cube 0 m)
        (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0) =
        chainOscillation M m e n y (n + 3) ω := by
      simp only [chainOscillation, latticePt, hcc, zero_add]
    rw [hV] at hB ⊢
    rw [ha, hb, hDd]
    have hT : 0 ≤ (1 + (streamTheta M l m (zc y w) ω).toReal) ^ (1 + (d : ℝ) / γ) := by positivity
    have hU : 0 ≤ (3 : ℝ) ^ (X (cc y) ω / 4) := by positivity
    refine lipeu_ofReal_pow_le hp0.le hKc0 hT hU (hD0 y ω)
      (by have := hD0 y ω; positivity) ?_
    have h3 := mul_le_mul_of_nonneg_left hscale' (by positivity : 0 ≤ Cd * Real.exp (Cl / γ))
    calc _ = (Cd * Real.exp (Cl / γ) * (3 : ℝ) ^ ((((n + 3 : ℤ) : ℝ) - l) / 2)) *
          ((1 + (streamTheta M l m (zc y w) ω).toReal) ^ (1 + (d : ℝ) / γ) *
            (3 : ℝ) ^ (X (cc y) ω / 4) * chainOscillation M m e n y (n + 3) ω) := by ring
      _ ≤ (Cd * Real.exp (Cl / γ) * ((3 : ℝ) ^ (3 / 2 : ℝ) * h ^ (1 / (4 * γ)))) *
          ((1 + (streamTheta M l m (zc y w) ω).toReal) ^ (1 + (d : ℝ) / γ) *
            (3 : ℝ) ^ (X (cc y) ω / 4) * chainOscillation M m e n y (n + 3) ω) :=
        mul_le_mul_of_nonneg_right h3 (by have := hD0 y ω; positivity)
      _ = _ := by rw [hKc]; ring
  have hnm' : n + 3 ≤ m - 2 := by omega
  have hq0 : 0 < p * h / (h - 1) := by
    have : 0 < h - 1 := by linarith
    positivity
  have hKa' : ∀ (y : cellIndex d n (m - 2)) (w : cellIndex d l n),
      ∫⁻ ω, a y w ω ^ (2 * h) ∂M.P.toMeasure ≤ ENNReal.ofReal Ka := fun y w ↦ by
    simp only [ha]
    exact lipeu_a_le _ (lipeu_theta_ae_ne_top d cstar hc M γ hM l m (zc y w) hl)
      (by positivity) hp0.le hh0.le hq' (by rw [hKa]; exact hth M γ hM l m (zc y w) hl q' hq'1)
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ (8 * Creg * γ)⁻¹ := by
    rw [show 8 * Creg * γ = 2 * (4 * Creg * γ) by ring, mul_inv, hlam]
    nlinarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num)]
  have hKb' : ∀ y : cellIndex d n (m - 2), ∫⁻ ω, b y ω ^ (2 * h) ∂M.P.toMeasure ≤ ENNReal.ofReal Kb :=
    fun y ↦ by
      simp only [hb]
      exact lipeu_b_le _ hh0.le hlam (by rw [hKb]; exact hXe (cc y) lam hlam0 hlam1)
  have hmeas_a : ∀ y w, AEMeasurable (a y w) M.P.toMeasure := fun y w ↦ by
    rw [show a y w = fun ω ↦ _ from funext (ha y w)]
    exact ((((measurable_const.add (lipeu_measurable_streamTheta M l m (zc y w)).ennreal_toReal).pow_const
      _).pow_const _).ennreal_ofReal).aemeasurable
  have hmeas_b : ∀ y, AEMeasurable (b y) M.P.toMeasure := fun y ↦ by
    rw [show b y = fun ω ↦ _ from funext (hb y)]
    exact ((measurable_const.pow ((hXm (cc y)).div_const 4)).pow_const _).ennreal_ofReal.aemeasurable
  have hmeas_D : ∀ y, AEMeasurable (D y) M.P.toMeasure := fun y ↦ by
    rw [show D y = fun ω ↦ _ from funext (hDd y)]
    exact (limomA_measurable_chainOscillation M m e (by omega) y.2).ennreal_ofReal.aemeasurable
  have hI : ∫⁻ ω, (Fintype.card (cellIndex d n (m - 2)) : ℝ≥0∞)⁻¹ *
      ∑ y, D y ω ^ (p * h / (h - 1)) ∂M.P.toMeasure = ∫⁻ ω, ENNReal.ofReal
        (cellAvg (cellIndex d n (m - 2)) fun y ↦
          chainOscillation M m e n y (n + 3) ω ^ (p * h / (h - 1))) ∂M.P.toMeasure :=
    lintegral_congr fun ω ↦ by
      rw [lipeu_ofReal_cellAvg (s := cellIndex d n (m - 2)) (f := fun y ↦
        chainOscillation M m e n y (n + 3) ω ^ (p * h / (h - 1))) fun y ↦ Real.rpow_nonneg (hD0 y ω) _]
      simp only [hDd, ENNReal.ofReal_rpow_of_nonneg (hD0 _ ω) hq0.le]
  have hR : (∫⁻ ω, (Fintype.card (cellIndex d n (m - 2)) : ℝ≥0∞)⁻¹ *
      ∑ y, D y ω ^ (p * h / (h - 1)) ∂M.P.toMeasure) ^ (p / (p * h / (h - 1))) ≤
        ENNReal.ofReal (B ^ p) := by
    rw [hI, show p / (p * h / (h - 1)) = 1 / (p * h / (h - 1)) * p by field_simp, ENNReal.rpow_mul,
      ← ENNReal.ofReal_rpow_of_nonneg hB0 hp0.le]
    exact ENNReal.rpow_le_rpow hD hp0.le
  have hF : ∀ᵐ ω ∂M.P.toMeasure, lipeu_avgGrad M m p e ω ≤
      ENNReal.ofReal (Kc ^ p) * ((Fintype.card (cellIndex d n (m - 2)) : ℝ≥0∞)⁻¹ *
        ∑ y, ((Fintype.card (cellIndex d l n) : ℝ≥0∞)⁻¹ * ∑ w, a y w ω * b y ω * D y ω ^ p)) := by
    filter_upwards [hpt] with ω hω
    unfold lipeu_avgGrad
    refine (lipeu_avg_two_level hln (by omega) _ (fun y w ↦ ENNReal.ofReal (Kc ^ p) *
      (a y w ω * b y ω * D y ω ^ p)) (fun y w ↦ by
        have := hω y w
        rw [hzc, hcc] at this
        exact this)).trans (le_of_eq ?_)
    simp only [← Finset.mul_sum]
    ring
  obtain ⟨hFm, hFi⟩ := lipeu_assemble M.P.toMeasure hp0 (by linarith) rfl hmeas_a hmeas_b hmeas_D hKa' hKb'
    ENNReal.ofReal_ne_top hR
  refine ⟨_, hFm, hF, hFi.trans (le_of_eq ?_)⟩
  have hKa0 : 0 ≤ Ka := by rw [hKa]; positivity
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hKa0 (by positivity), ENNReal.ofReal_rpow_of_nonneg hKb0 (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hKa0 _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end LagrangianIntermittency
