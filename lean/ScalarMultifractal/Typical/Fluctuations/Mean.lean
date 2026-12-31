module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import ScalarMultifractal.Typical.Fluctuations.TestNorm
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Ceiling.Basic.Molecular
import IntermittentField.Frozen.block_mean_startup
import IntermittentField.Frozen.exists_design
import IntermittentField.Frozen.height_eq_log_profile_div
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Heights.Profile
import IntermittentField.Propagation.Law.Meas
import IntermittentField.Propagation.Law.Scales
import IntermittentField.Propagation.Law.Semi
import IntermittentField.Variance.Main.Cells
import Mathlib.Analysis.Complex.ExponentialBounds
import ScalarMultifractal.Typical.Fluctuations.OneStep
import ScalarMultifractal.Typical.Fluctuations.Semigroup
import ScalarMultifractal.Typical.Fluctuations.Startup
import ScalarMultifractal.Typical.Height.Gradient

/-! # The mean of the single-cell averages (Lemma 10.9, Step 1)

Source: `sections/10b-heights.tex:96-98`. The mean of the average over the cells is carried from the
scale of the cells to the outer scale, one block of `h` scales at a time, against the Brownian
semigroup. All constants depend on the height `H` through `e^{CH}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- The first scale `s₀ = m - K h ∈ [n + 2 + (j₁ - 1) h, n + 2 + j₁ h)` of the blocks. -/
private theorem exists_start {a h m : ℤ} (hh : 0 < h) (ha : a ≤ m) : ∃ K : ℕ, a ≤ m - K * h ∧
    m - K * h < a + h := by
  refine ⟨((m - a) / h).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hh.le)]
  have h1 := Int.emod_nonneg (m - a) hh.ne'
  have h2 := Int.emod_lt_of_pos (m - a) hh
  have h3 := Int.emod_add_mul_ediv (m - a) h
  constructor <;> nlinarith

/-- The sum over the blocks in the final form: `K ρ ≤ 2 H` with `ρ = γ h ℓ`. -/
private theorem blocks_arith {K A γ h ℓ H : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ) (hh : 0 < h) (hℓ : 1 ≤ ℓ)
    (hℓ2 : ℓ ≤ 2)
    (hH : 0 ≤ H) (hKH : K * (γ * h * ℓ / 2) ≤ H) :
    K * (A * γ + (γ * h * ℓ) ^ ((3 : ℝ) / 2)) ≤ 2 * A * (H / h) + 4 * H * Real.sqrt (γ * h) := by
  have hρ : 0 < γ * h * ℓ := by positivity
  have e : (γ * h * ℓ) ^ ((3 : ℝ) / 2) = γ * h * ℓ * Real.sqrt (γ * h * ℓ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hρ.le (by norm_num)]
    norm_num
  have h1 : Real.sqrt (γ * h * ℓ) ≤ 2 * Real.sqrt (γ * h) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_pos hγ hh]
  have h2 : K * (A * γ) ≤ 2 * A * (H / h) := by
    rw [mul_div_assoc', le_div_iff₀ hh]
    have h3 : K * (γ * h) ≤ 2 * H := by nlinarith [mul_pos hγ hh]
    nlinarith [mul_le_mul_of_nonneg_left h3 hA]
  have h3 : K * (γ * h * ℓ * Real.sqrt (γ * h * ℓ)) ≤ 4 * H * Real.sqrt (γ * h) := by
    calc _ = K * (γ * h * ℓ) * Real.sqrt (γ * h * ℓ) := by ring
      _ ≤ 2 * H * (2 * Real.sqrt (γ * h)) := mul_le_mul (by linarith) h1 (Real.sqrt_nonneg _)
        (by positivity)
      _ = _ := by ring
  rw [e, mul_add]
  exact add_le_add h2 h3

/-- The constants of the chain in the final form. -/
private theorem chain_arith {Q H u s a A : ℝ} (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (ha : 0 < a) (hA : 0 < A) :
    a * Real.exp (a * H) * Q * (2 * (A * Real.exp (3 / 2 * H)) * (H * u) + 4 * H * s) ≤
      (2 * a * A + 5 * a + 2) * Q * Real.exp ((2 * a * A + 5 * a + 2) * H) * (H * u + s) := by
  have hp : 0 < a * A := mul_pos ha hA
  set C := 2 * a * A + 5 * a + 2 with hC
  set E := Real.exp (C * H)
  have mono {x : ℝ} (hx : x ≤ C) : Real.exp (x * H) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hx hH)
  have e1 : Real.exp (a * H) * Real.exp (3 / 2 * H) ≤ E := by
    rw [← Real.exp_add, ← add_mul]; exact mono (by linarith)
  have e2 : Real.exp (a * H) * H ≤ E := by
    have : H ≤ Real.exp (1 * H) := by rw [one_mul]; linarith [Real.add_one_le_exp H]
    refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← add_mul]; exact mono (by linarith)
  have hE : 0 < E := Real.exp_pos _
  have hHu : 0 ≤ H * u := mul_nonneg hH hu
  have t1 : 2 * a * A * Q * (Real.exp (a * H) * Real.exp (3 / 2 * H)) * (H * u) ≤ C * Q * E *
    (H * u) := by
    gcongr
    linarith
  have t2 : 4 * a * Q * (Real.exp (a * H) * H) * s ≤ C * Q * E * s := by
    gcongr
    linarith
  linarith

/-- The four errors of Step 1 in the final form. -/
private theorem mean_arith {Q H u s a b c j : ℝ} (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hj : 0 ≤ j) :
    a * Q * Real.exp (a * H) * (H * u + s) + b * Real.exp (b * H) * Q * s + c * Real.exp (c * H) *
      Q * (j * s) + b * s * Q ≤
    (a + 2 * b + c * j + c) * Q * Real.exp ((a + 2 * b + c * j + c) * H) * ((1 + H) * u + s) := by
  have hp : 0 ≤ c * j := by positivity
  set C := a + 2 * b + c * j + c with hC
  set E := Real.exp (C * H)
  have mono {x : ℝ} (hx : x ≤ C) : Real.exp (x * H) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hx hH)
  have e5 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE : 0 < E := Real.exp_pos _
  have hHu : 0 ≤ H * u := mul_nonneg hH hu
  have t1 : a * Q * Real.exp (a * H) * (H * u + s) ≤ a * Q * E * (H * u + s) := by
    gcongr
    exact mono (by linarith)
  have t2 : b * Real.exp (b * H) * Q * s ≤ b * E * Q * s := by
    gcongr
    exact mono (by linarith)
  have t3 : c * Real.exp (c * H) * Q * (j * s) ≤ c * E * Q * (j * s) := by
    gcongr
    exact mono (by linarith)
  have t4 : b * s * Q * 1 ≤ b * s * Q * E := by gcongr
  have t5 : a * Q * E * (H * u) ≤ C * Q * E * ((1 + H) * u) := by
    gcongr <;> linarith
  have t6 : 0 ≤ c * Q * E * s := by positivity
  rw [hC] at t5 ⊢
  linarith

/-- Two bounded functions that differ by at most `c` have averages over the cells with means that
differ by at most `c`. -/
theorem integral_cellAvg_sub_le (M : ABKModel d) [NeZero d] {n s : ℤ} (hs : n + 2 ≤ s)
    {f g : Mat d → ℝ} (hf : Continuous f)
    (hg : Continuous g) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hfa : ∀ A, |f A| ≤ a)
    (hga : ∀ A, |g A| ≤ a)
    (hfg : ∀ A, |f A - g A| ≤ c) :
    |∫ ω, cellAvg (cellIndex d n (s - 2))
      (fun y ↦ f (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω)) ∂M.P.toMeasure -
      ∫ ω, cellAvg (cellIndex d n (s - 2))
        (fun y ↦ g (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω)) ∂M.P.toMeasure| ≤
      c := by
  have hfin := finite_cellIndex d n (s - 2)
  have int {u : Mat d → ℝ} (hu : Continuous u) (hua : ∀ A, |u A| ≤ a) : Integrable (fun ω ↦
      cellAvg (cellIndex d n (s - 2)) fun y ↦
        u (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω)) M.P.toMeasure :=
    Integrable.of_bound (gndesc_aemeasurable_cellAvg hfin fun y ↦
      (measurable_test hu).comp_aemeasurable (aemeasurable_cell M hs y)).aestronglyMeasurable a
      (ae_of_all _ fun ω ↦ crvar2_abs_cellAvg_le hfin ha fun y ↦ hua _)
  rw [← integral_sub (int hf hfa) (int hg hga)]
  rw [← Real.norm_eq_abs]
  refine le_of_le_of_eq (norm_integral_le_of_norm_le_const (μ := M.P.toMeasure) (C :=
    c) (ae_of_all _ fun ω ↦ ?_))
    (by rw [Measure.real, measure_univ, ENNReal.toReal_one, mul_one])
  have := hfin.fintype
  have e : cellAvg (cellIndex d n (s - 2))
    (fun y ↦ f (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω)) -
      cellAvg (cellIndex d n (s - 2))
        (fun y ↦ g (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω)) =
      cellAvg (cellIndex d n (s - 2)) fun y ↦
        f (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω) -
        g (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, sub_div]
  rw [Real.norm_eq_abs, e]
  exact crvar2_abs_cellAvg_le hfin hc fun y ↦ hfg _

/-- The triangle inequality along five numbers. -/
private theorem four_abs_le {a b c e f x y z w : ℝ} (h1 : |a - b| ≤ w) (h2 : |b - c| ≤ x)
    (h3 : |c - e| ≤ y) (h4 : |f - e| ≤ z) :
    |a - f| ≤ x + y + z + w := by
  rw [abs_le] at *
  constructor <;> linarith

/-- The scales `s₀ + k h` of the blocks and the times of the blocks. -/
private theorem exists_blocks {ν γ cstar : ℝ} (hν : 0 ≤ ν) (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) {n m h : ℤ}
    (hh : 0 < h) {j : ℕ} (hj : 1 ≤ j) (hnm : n + 2 + j * h ≤ m)
    (hρ : molecularRatio ν γ cstar (n + 2) ≤ 1) :
    ∃ (K : ℕ) (s₀ : ℤ) (Δ : ℕ → ℝ≥0), s₀ + K * h = m ∧ n + 2 ≤ s₀ ∧ n + 2 + j * h ≤ s₀ + h ∧
      s₀ - n - 2 ≤ j * h ∧
      (∀ k : ℕ, (Δ k : ℝ) = Real.log (profile ν γ cstar ((s₀ + k * h + h : ℤ) : ℝ)) -
        Real.log (profile ν γ cstar ((s₀ + k * h : ℤ) : ℝ))) ∧
      (∀ k, (Δ k : ℝ) ≤ γ * h * Real.log 3) ∧
      ((∑ k ∈ Finset.range K, Δ k : ℝ≥0) : ℝ) ≤ height ν γ cstar m n ∧
      height ν γ cstar m n - (∑ k ∈ Finset.range K, Δ k : ℝ≥0) ≤ 2 * j * (γ * h) ∧
      K * (γ * h * Real.log 3 / 2) ≤ height ν γ cstar m n := by
  have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hjh : 0 ≤ ((j : ℤ) - 1) * h := mul_nonneg (by omega) hh.le
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨K, hK1, hK2⟩ := exists_start (a := n + 2 + ((j : ℤ) - 1) * h) (m := m) hh (by nlinarith)
  set s₀ : ℤ := m - K * h with hs₀
  have hs₀n : n + 2 ≤ s₀ := by omega
  have hKh : 0 ≤ (K : ℤ) * h := by positivity
  let ℓ : ℤ → ℝ := fun x ↦ Real.log (profile ν γ cstar (x : ℝ))
  have hℓ {x y : ℤ} (hxy : x ≤ y) : 0 ≤ ℓ y - ℓ x ∧ ℓ y - ℓ x ≤ γ * ((y : ℝ) - x) * Real.log 3 :=
    log_profile_sub_mem hγ hc.1 (by exact_mod_cast hxy)
  have hlog2 : Real.log 3 ≤
    2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hlog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hHe : height ν γ cstar m n = ℓ m - ℓ (n + 2) := by
    have hp := profile_pos (ν := ν) hγ hc.1
    simp only [ℓ]
    rw [height_eq_log_profile_div ν hγ hc.1 (by omega), Real.log_div (hp _).ne' (hp _).ne']
    push_cast
    rfl
  let sc : ℕ → ℤ := fun k ↦ s₀ + k * h
  have hscK : sc K = m := by simp only [sc, hs₀]; ring
  have hscS (k : ℕ) : sc (k + 1) = sc k + h := by simp only [sc]; push_cast; ring
  have hsc0 (k : ℕ) : s₀ ≤ sc k := le_add_of_nonneg_right (by positivity)
  let Δ : ℕ → ℝ≥0 := fun k ↦ (ℓ (sc (k + 1)) - ℓ (sc k)).toNNReal
  have hΔ (k : ℕ) : (Δ k : ℝ) = ℓ (sc (k + 1)) - ℓ (sc k) :=
    Real.coe_toNNReal _ (hℓ (by rw [hscS]; omega)).1
  have hsum : ((∑ k ∈ Finset.range K, Δ k : ℝ≥0) : ℝ) = ℓ m - ℓ s₀ := by
    rw [NNReal.coe_sum]
    simp only [hΔ]
    rw [Finset.sum_range_sub fun k ↦ ℓ (sc k), hscK]
    simp [sc]
  have hδ := hℓ hs₀n
  have hinc (k : ℕ) := pglaw_increment hc ⟨hγ, hγ4⟩ hν (sc k) hh.le
  have hτH : ((∑ k ∈ Finset.range K, Δ k : ℝ≥0) : ℝ) ≤ height ν γ cstar m n := by
    rw [hsum, hHe]; linarith [hδ.1]
  refine ⟨K, s₀, Δ, hscK, hs₀n, by linarith, by linarith, fun k ↦ ?_, fun k ↦ ?_, hτH, ?_,
    le_trans ?_ hτH⟩
  · rw [hΔ, hscS]
  · rw [hΔ, hscS]
    exact (hinc k).2
  · rw [hsum, hHe]
    have h1 : ((s₀ : ℝ) - ((n + 2 : ℤ) : ℝ)) ≤ j * h := by
      have : s₀ - (n + 2) ≤ j * h := by linarith
      exact_mod_cast this
    calc _ = ℓ s₀ - ℓ (n + 2) := by ring
      _ ≤ γ * ((s₀ : ℝ) - ((n + 2 : ℤ) : ℝ)) * Real.log 3 := hδ.2
      _ ≤ γ * (j * h) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hγ.le) hlog2 hlog0
        (by positivity)
      _ = _ := by ring
  · rw [NNReal.coe_sum]
    calc _ = ∑ _k ∈ Finset.range K, γ * h * Real.log 3 / 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
          have h1 := (hinc k).1
          rw [← hscS] at h1
          rw [hΔ]
          have h2 := pglaw_molecular_anti ν hγ hc.1 (hs₀n.trans (hsc0 k))
          have h3 := molecularRatio_nonneg ν hγ hc.1 (sc k)
          exact (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)).trans h1

/-- The start of the chain: the semigroup at the scale `s₀`. -/
private theorem start_semigroup_le (M : ABKModel d) [NeZero d] {n s : ℤ} (hs : n + 2 ≤ s)
    (D : Design d 1) (hD : D.ambient = n)
    (hD' : D.slot = fun _ ↦ n) {G : (Fin 1 → Fin 1 → Mat d) → ℝ} (hG : ContDiff ℝ 4 G)
    (hn : pgsemiNorm G ≠ ∞) {t c : ℝ}
    (hb : |meanFactor M s - 1| ≤ 1 / 4) (ht : 0 < t) (hc : 0 ≤ c)
    (hB : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)
        (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)) ∂M.P.toMeasure ≤
          ENNReal.ofReal (c * t ^ 2)) :
    |∫ x, G x ∂pglawOne M D s - G fun _ _ ↦ 1| ≤ (pgsemiNorm G).toReal *
      (2 * |meanFactor M s - 1| + (1 + c) * t) := by
  let g : Mat d → ℝ := fun A ↦ G fun _ _ ↦ A
  have hgl : (fun W : Fin 1 → Fin 1 → Mat d ↦ g (W 0 0)) = G := funext fun W ↦
    congrArg G (funext fun i ↦ funext fun j ↦ by rw [Subsingleton.elim i 0, Subsingleton.elim j 0])
  have hgt : testNorm g = pgsemiNorm G := by unfold testNorm; rw [hgl]
  have hg : ContDiff ℝ 4 g := hG.comp (contDiff_pi.2 fun _ ↦ contDiff_pi.2 fun _ ↦ contDiff_id)
  have hgn : testNorm g ≠ ∞ := by rw [hgt]; exact hn
  have h3 := startup_le M hs hg hgn hb ht hc hB
  rwa [← integral_pglawOne M D hD hD' hs hg hgn, hgt, show ∫ x, g (x 0 0) ∂pglawOne M D s =
    ∫ x, G x ∂pglawOne M D s by
    rw [← hgl]] at h3

/-- The factor `b_m` changes the mean by at most `2 |b_m - 1| ‖f‖`. -/
private theorem meanFactor_removal_le (M : ABKModel d) [NeZero d] {n m : ℤ} (hs : n + 2 ≤ m)
    (D : Design d 1) (hD : D.ambient = n)
    (hD' : D.slot = fun _ ↦ n) {f : Mat d → ℝ} (hf : ContDiff ℝ 4 f) (hn : testNorm f ≠ ∞)
    (hb : |meanFactor M m - 1| ≤ 1 / 4) :
    |∫ ω, cellAvg (cellIndex d n (m - 2))
      (fun y ↦ f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) ∂M.P.toMeasure -
      ∫ x, f (x 0 0) ∂pglawOne M D m| ≤ 2 * |meanFactor M m - 1| * (testNorm f).toReal := by
  have hQ : 0 ≤ (testNorm f).toReal := ENNReal.toReal_nonneg
  rw [integral_pglawOne M D hD hD' hs hf hn]
  refine integral_cellAvg_sub_le M hs hf.continuous (g := fun A ↦ f ((meanFactor M m)⁻¹ • A))
    (hf.continuous.comp (continuous_const_smul _)) hQ (by positivity) (abs_le_testNorm hn)
    (fun A ↦ abs_le_testNorm hn _) fun A ↦ ?_
  have h3 := abs_le.1 hb
  rw [abs_sub_comm]
  exact abs_inv_smul_sub_le hf hn (by linarith) (by linarith) A

/-- The chain of the blocks from the scale `s₀` to the scale `m`. -/
private theorem exists_chain (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      ∀ D : Design d 1, D.ambient = n → D.slot = (fun _ ↦ n) → D.HasMarginalConstant 1 →
      ∀ (K : ℕ) (s₀ m : ℤ) (Δ : ℕ → ℝ≥0), s₀ + K * blockLength κ γ = m →
        n + 2 + j₁ * blockLength κ γ ≤ s₀ + blockLength κ γ →
        (∀ k : ℕ, (Δ k : ℝ) =
          Real.log (profile M.nu γ cstar ((s₀ + k * blockLength κ γ + blockLength κ γ : ℤ) : ℝ)) -
          Real.log (profile M.nu γ cstar ((s₀ + k * blockLength κ γ : ℤ) : ℝ))) →
        (∀ k, (Δ k : ℝ) ≤ γ * blockLength κ γ * Real.log 3) →
        ((∑ k ∈ Finset.range K, Δ k : ℝ≥0) : ℝ) ≤ height M.nu γ cstar m n →
        K * (γ * blockLength κ γ * Real.log 3 / 2) ≤ height M.nu γ cstar m n →
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
        {G₀ : ℝ≥0 → Ω₀ → Mat d}
        (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      ∀ F : (Fin 1 → Fin 1 → Mat d) → ℝ, ContDiff ℝ 4 F → pgsemiNorm F ≠ ∞ →
        |∫ x, F x ∂pglawOne M D m - ∫ x, pgsemiP hG₀ (∑ k ∈ Finset.range K, Δ k) F x
          ∂pglawOne M D s₀| ≤
          C * (pgsemiNorm F).toReal * Real.exp (C * height M.nu γ cstar m n) *
            (height M.nu γ cstar m n * (blockLength κ γ : ℝ)⁻¹ +
              Real.sqrt (γ * blockLength κ γ)) := by
  obtain ⟨J₁, H1⟩ := exists_one_step d hd cstar hcstar κ hκ
  obtain ⟨a, ha, S1⟩ := semigroup_chain d hd
  refine ⟨J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨A, γ₁, hA, hγ₁, H1⟩ := H1 J j₀ j₁ hJ hJ1 hj₀ hj₁
  obtain ⟨γ₃, hγ₃, hγ₃', H3⟩ := Height.exists_threshold hκ.1 1 2 one_pos
  refine ⟨2 * a * A + 5 * a + 2, min γ₁ γ₃, by positivity, by positivity,
    fun γ hγ hle M hM hrot n hρ D hD hD' hDc K s₀ m Δ
    hK hs₀1 hΔ hΔle hτH hKH Ω₀ _ P₀ _ G₀ hG₀ F hF hFn ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh1, hγh, -⟩ := H3 γ hγ hle.2
  replace H1 := H1 γ hγ hle.1 M hM hrot n
  clear H3
  set h : ℤ := blockLength κ γ
  set H := height M.nu γ cstar m n
  have hh0 : (0 : ℝ) < h := by linarith
  have hhZ : 0 < h := by exact_mod_cast hh0
  have hH0 : 0 ≤ H := (NNReal.coe_nonneg _).trans hτH
  have hγh0 : 0 < γ * h := by positivity
  have hlog1 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog2 : Real.log 3 ≤
    2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have T1 := S1 (N := 1) (r := 1) (by norm_num) hG₀ (fun k ↦ pglawOne M D (s₀ + k * h)) Δ K
    (A * Real.exp (3 / 2 * H) * γ) (γ * h * Real.log 3) (by positivity) (by positivity)
    (by nlinarith) (fun k _ ↦ hΔle k)
    (fun k hk g hg hgn ↦ by
      have e : s₀ + ((k + 1 : ℕ) : ℤ) * h = s₀ + k * h + h := by push_cast; ring
      have h1 : s₀ + k * h + h ≤ m := by
        have h2 : ((k + 1 : ℕ) : ℤ) * h ≤ K * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hhZ.le
        rw [← e]; linarith
      have h2 : n + 2 + j₁ * h ≤ s₀ + k * h + h := by
        have : 0 ≤ (k : ℤ) * h := by positivity
        linarith
      have h3 := H1 (s₀ + k * h + h) m h1 h2 hρ D hD hD' hDc g hg hgn
      rw [add_sub_cancel_right, ← hΔ] at h3
      rw [e]
      exact h3) hF hFn
  rw [← NNReal.coe_sum] at T1
  simp only [hK, Nat.cast_zero, zero_mul, add_zero] at T1
  refine T1.trans
    (le_trans ?_ (chain_arith ENNReal.toReal_nonneg hH0 (by positivity) (Real.sqrt_nonneg _) ha hA))
  rw [mul_left_comm]
  exact mul_le_mul (by gcongr) (blocks_arith (by positivity) hγ hh0 hlog1 hlog2 hH0 hKH)
    (by positivity) (by positivity)

/-- The two errors at the ends of the chain: the start at the scale `s₀` and the factor `b_m`. -/
private theorem exists_ends (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (D : Design d 1), D.ambient = n → D.slot = (fun _ ↦ n) →
      (∀ s₀ : ℤ, n + 2 ≤ s₀ → s₀ - n - 2 ≤ j₁ * blockLength κ γ →
        ∀ G : (Fin 1 → Fin 1 → Mat d) → ℝ, ContDiff ℝ 4 G → pgsemiNorm G ≠ ∞ →
          |∫ x, G x ∂pglawOne M D s₀ - G fun _ _ ↦ 1| ≤ (pgsemiNorm G).toReal *
            (C * Real.sqrt (γ * blockLength κ γ))) ∧
      ∀ m : ℤ, n + 2 ≤ m → ∀ f : Mat d → ℝ, ContDiff ℝ 4 f → testNorm f ≠ ∞ →
        haveI := neZero_of_model M
        |∫ ω, cellAvg (cellIndex d n (m - 2))
          (fun y ↦ f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) ∂M.P.toMeasure -
          ∫ x, f (x 0 0) ∂pglawOne M D m| ≤ C * Real.sqrt (γ * blockLength κ γ) *
            (testNorm f).toReal := by
  obtain ⟨J₂, H2⟩ := block_mean_startup d hd cstar hcstar κ hκ
  refine ⟨J₂, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨B, γ₂, hγ₂, H2⟩ := H2 J j₀ j₁ hJ hJ1 hj₀ hj₁
  obtain ⟨γ₃, hγ₃, hγ₃', H3⟩ := Height.exists_threshold hκ.1 1 1 one_pos
  refine ⟨1 + 3 * |B|, min γ₂ γ₃, by positivity, by positivity, fun γ hγ hle M hM hrot n D hD hD' ↦
    ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh1, hγh, -⟩ := H3 γ hγ hle.2
  have := neZero_of_model M
  replace H2 := H2 γ hγ hle.1 M hM hrot
  clear H3
  set h : ℤ := blockLength κ γ
  have hγh0 : 0 < γ * h := mul_pos hγ (by linarith)
  set t : ℝ := Real.sqrt (γ * h)
  have ht0 : 0 < t := Real.sqrt_pos.2 hγh0
  have htt : t ^ 2 = γ * h := Real.sq_sqrt hγh0.le
  have hγt : Real.sqrt γ ≤ t := Real.sqrt_le_sqrt (by nlinarith)
  have hbB (s : ℤ) (hs : n + 2 ≤ s) : |meanFactor M s - 1| ≤ |B| * t ∧ |meanFactor M s - 1| ≤
    1 / 4 := by
    obtain ⟨-, h1, h2, -⟩ := H2 s 0 n (by omega)
    exact ⟨h1.trans (mul_le_mul (le_abs_self B) hγt (Real.sqrt_nonneg _) (abs_nonneg _)),
      h1.trans h2⟩
  refine ⟨fun s₀ hs₀ hs₀2 G hG hGn ↦ ?_, fun m hm f hf hfn ↦ ?_⟩
  · obtain ⟨-, -, -, h1⟩ := H2 s₀ 0 n (by omega)
    have h2 := h1 hs₀2
    have hz : latticePt (s₀ - 2) (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
    have hS : {y : Fin d → ℤ | cube (latticePt n y) n ⊆ cube (latticePt (s₀ - 2) (0 : Fin d → ℤ))
      (s₀ - 2)} =
        cellIndex d n (s₀ - 2) := by rw [hz]; exact gndesc_cellIndex_eq (by omega)
    rw [hS] at h2
    simp only [hz] at h2
    refine (start_semigroup_le M hs₀ D hD hD' hG hGn (hbB s₀ hs₀).2 ht0 (abs_nonneg B)
      (h2.trans (ENNReal.ofReal_le_ofReal ?_))).trans (mul_le_mul_of_nonneg_left ?_
        ENNReal.toReal_nonneg)
    · rw [htt, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self B) hγh0.le
    · linarith [(hbB s₀ hs₀).1]
  · refine (meanFactor_removal_le M hm D hD hD' hf hfn (hbB m hm).2).trans
      (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    nlinarith [(hbB m hm).1, mul_nonneg (abs_nonneg B) ht0.le]

/-- **The mean of the single-cell averages at positive viscosity** (Step 1 of Lemma 10.9). -/
theorem exists_viscous_test_mean (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 + j₁ * blockLength κ γ ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
        {G₀ : ℝ≥0 → Ω₀ → Mat d}
        (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      ∀ f : Mat d → ℝ, ContDiff ℝ 4 f → testNorm f ≠ ∞ →
        haveI := neZero_of_model M
        let H := height M.nu γ cstar m n
        |∫ ω, cellAvg (cellIndex d n (m - 2))
          (fun y ↦ f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) ∂M.P.toMeasure -
            ∫ ω₀, f (MatrixChaos.brownianSL hG₀ H.toNNReal ω₀) ∂P₀| ≤
          C * (testNorm f).toReal * Real.exp (C * H) *
            ((1 + H) * (blockLength κ γ : ℝ)⁻¹ + Real.sqrt (γ * blockLength κ γ)) := by
  obtain ⟨J₁, H1⟩ := exists_chain d hd cstar hcstar κ hκ
  obtain ⟨J₂, H2⟩ := exists_ends d hd cstar hcstar κ hκ
  obtain ⟨a₂, ha₂, S2⟩ := semigroup_norm_le d hd
  obtain ⟨a₃, ha₃, S3⟩ := semigroup_time_le d hd
  refine ⟨max J₁ J₂, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨a₁, γ₁, ha₁, hγ₁, H1⟩ := H1 J j₀ j₁ ((le_max_left _ _).trans hJ) hJ1 hj₀ hj₁
  obtain ⟨B, γ₂, hB, hγ₂, H2⟩ := H2 J j₀ j₁ ((le_max_right _ _).trans hJ) hJ1 hj₀ hj₁
  obtain ⟨γ₃, hγ₃, hγ₃', H3⟩ := Height.exists_threshold hκ.1 1 (2 * (j₁ + 1)) one_pos
  set b := (1 + a₂) * (1 + B) with hbd
  have hb1 : a₂ ≤ b := by nlinarith [mul_pos ha₂ hB]
  have hb2 : B ≤ b := by nlinarith [mul_pos ha₂ hB]
  have hb3 : a₂ * B ≤ b := by nlinarith [mul_pos ha₂ hB]
  have hb : 0 < b := ha₂.trans_le hb1
  refine ⟨a₁ + 2 * b + a₃ * (2 * j₁) + a₃, min γ₁ (min γ₂ γ₃),
    by positivity, by positivity, fun γ hγ hle M hM hrot n m hnm hρ Ω₀ _ P₀ _ G₀ hG₀ f hf hfn ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh1, hγh, -⟩ := H3 γ hγ hle.2.2
  have := neZero_of_model M
  intro H
  have hγ4 : γ ≤ 1 / 4 := by linarith [hle.2.2]
  obtain ⟨D, hD, hD', -, hDc⟩ := exists_design (d := d) 1 n (fun _ ↦ n) fun _ ↦ le_rfl
  replace H1 := H1 γ hγ hle.1 M hM hrot n hρ D hD hD' hDc
  replace H2 := H2 γ hγ hle.2.1 M hM hrot n D hD hD'
  clear H3
  set h : ℤ := blockLength κ γ
  have hh0 : (0 : ℝ) < h := by linarith
  have hhZ : 0 < h := by exact_mod_cast hh0
  obtain ⟨K, s₀, Δ, hK, hs₀n, hs₀1, hs₀2, hΔ, hΔle, hτH, hδ, hKH⟩ :=
    exists_blocks M.nu_pos.le hcstar hγ hγ4 hhZ (show 1 ≤ j₁ by omega) hnm hρ
  have hF : ContDiff ℝ 4 fun W : Fin 1 → Fin 1 → Mat d ↦ f (W 0 0) := contDiff_lift hf
  have T1 := H1 K s₀ m Δ hK hs₀1 hΔ hΔle hτH hKH hG₀ _ hF hfn
  clear H1
  change _ ≤ H at hτH
  change H - _ ≤ _ at hδ
  set τ : ℝ≥0 := ∑ k ∈ Finset.range K, Δ k
  have hH0 : 0 ≤ H := (NNReal.coe_nonneg τ).trans hτH
  have hj0 : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
  have hγh0 : 0 < γ * h := by positivity
  set t : ℝ := Real.sqrt (γ * h)
  have ht0 : 0 < t := Real.sqrt_pos.2 hγh0
  have hsq : γ * h ≤ t := by
    have h1 : t ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    have h2 : t ^ 2 = γ * h := Real.sq_sqrt hγh0.le
    nlinarith
  set Q : ℝ := (testNorm f).toReal
  have hQ0 : 0 ≤ Q := ENNReal.toReal_nonneg
  -- the start
  obtain ⟨hg, hgn, hgle⟩ := S2 (by norm_num) hG₀ τ hF hfn
  have m1 {a : ℝ} (ha : 0 < a) : a * Real.exp (a * τ) * Q ≤ a * Real.exp (a * H) * Q := by gcongr
  have T2 :=
    (H2.1 s₀ hs₀n hs₀2 _ hg hgn).trans (mul_le_mul_of_nonneg_right (hgle.trans (m1 ha₂)) (by
    positivity))
  have T2' : a₂ * Real.exp (a₂ * H) * Q * (B * t) ≤ b * Real.exp (b * H) * Q * t := by
    calc _ = a₂ * B * Real.exp (a₂ * H) * Q * t := by ring
      _ ≤ _ := by gcongr
  -- the time shift
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ≥0, (δ : ℝ) = H - τ := ⟨⟨H - τ, by linarith⟩, rfl⟩
  have hδle : (δ : ℝ) ≤ 2 * j₁ * (γ * h) := by rw [hδe]; exact hδ
  have hδ1 : δ ≤ 1 := by
    have : (δ : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have T3 := S3 (by norm_num) hG₀ τ δ hδ1 hF hfn fun _ _ ↦ 1
  have eH : δ + τ = H.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, hδe, Real.coe_toNNReal _ hH0]; ring
  have e3 := pglaw_semi_one hG₀ H.toNNReal (fun U : Fin 1 → Mat d ↦ f (U 0)) fun _ ↦ 1
  simp only [one_mul] at e3
  rw [eH, e3] at T3
  have T3' :=
    T3.trans (mul_le_mul (m1 ha₃) (hδle.trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
    (NNReal.coe_nonneg δ)
    (by positivity))
  -- the factor `b_m`
  have T4 := (H2.2 m (by
    have : 0 ≤ (j₁ : ℤ) * h := by positivity
    linarith) f hf hfn).trans (show B * t * Q ≤ b * t * Q by gcongr)
  exact (four_abs_le T4 T1 (T2.trans T2') T3').trans
    (mean_arith hQ0 hH0 (by positivity) ht0.le ha₁ hb ha₃ (by positivity))

end ScalarMultifractal.Typical.Fluctuations
