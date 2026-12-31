module

public import IntermittentField.Propagation.Step.Step23
import IntermittentField.Propagation.Semigroup.Regularity
import Mathlib.Probability.Independence.Integration

/-! # Step 1 of the one-step estimate: the pointwise reduction to the lagged cube

`04:112`–`04:116`. With `Φ(V) = Df(V)[V]`, `Z = W + Δ` and `Δ = −δ W + (1−δ)(UΣ + R^d)`, `Y = U·P = W − R^v`,
`H = U·Σ`: `f(Z) = f(W) − δ Φ(Y) + (1−δ) Df(Y)[H] + e` with
`|e| ≤ ‖f‖* (½|Δ|² + 2|δ||R^v| + |1−δ||R^v||H| + |1−δ||R^d|)`, pointwise (`pgstep_step1_pt`); the proof uses Taylor's
formula of order two for `f`, and the bounds `|Φ(Y) − Φ(W)| ≤ 2‖f‖*|Y − W|` and
`|Df(W)[H] − Df(Y)[H]| ≤ ‖f‖*|W − Y||H|`.

**Step 2 of the one-step estimate: the normalization.** `04:117`–`04:118`: for `Φ(V) = Df(V)[V]`, `U ⟂ P`, `E[P] = Id`
and `E|P − Id|² ≤ c₂`, `|E Φ(U·P) − E Φ(U)| ≤ 16 N² c₂ ‖f‖* E|U|`. Three-term split
`Φ(UP) − Φ(U) = [Df(UP)[U] − Df(U)[U]] + Df(U)[UE] + [Df(UP)[UE] − Df(U)[UE]]`, `E = P − 1`.
-/

public section

open Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

/-- Taylor's formula of order two: `|f(W + Δ) − f(W) − Df(W)[Δ]| ≤ ½ ‖f‖* |Δ|²`. -/
theorem pgstep_taylor_two {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hfn : pgsemiNorm f ≠ ⊤) (W Δ : Fin N → Fin r → Mat d) :
    |f (W + Δ) - f W - fderiv ℝ f W Δ| ≤ (1 / 2) * ((pgsemiNorm f).toReal * pgsemiFrob Δ ^ 2) := by
  obtain ⟨θ, -, h⟩ := pgstep_taylor_line (g := f) (q := 2) (by norm_num) (hf.of_le (by norm_num)) W Δ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.cast_one, inv_one,
    one_mul] at h
  have h2 := pgsemi_weighted_eval_le hfn (by norm_num : 2 ≤ 4) (W + θ • Δ) (fun _ ↦ Δ)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  have hx := pgsemi_frob_nonneg (W + θ • Δ)
  have h3 : |iteratedFDeriv ℝ 2 f (W + θ • Δ) (fun _ ↦ Δ)| ≤
      (pgsemiNorm f).toReal * pgsemiFrob Δ ^ 2 :=
    le_trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith))) h2
  have e : f (W + Δ) - f W - fderiv ℝ f W Δ =
      (1 / 2) * iteratedFDeriv ℝ 2 f (W + θ • Δ) (fun _ ↦ Δ) := by
    rw [show (1 / 2 : ℝ) = (Nat.factorial 2 : ℝ)⁻¹ by norm_num [Nat.factorial], ← h, sub_sub]
    rfl
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- `Df(W)[H] − Df(Y)[H]` is at most `‖f‖* |W − Y| |H|`. -/
theorem pgstep_grad_diff {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hfn : pgsemiNorm f ≠ ⊤) (W Y H : Fin N → Fin r → Mat d) :
    |fderiv ℝ f W H - fderiv ℝ f Y H| ≤ (pgsemiNorm f).toReal * pgsemiFrob (W - Y) * pgsemiFrob H := by
  have hc := hf.fderiv_right (m := 3) (by norm_num)
  have hg : ContDiff ℝ 1 (fun V ↦ fderiv ℝ f V H) :=
    ((hc.clm_apply contDiff_const).of_le (by norm_num))
  obtain ⟨θ, -, h⟩ := pgstep_taylor_line (g := fun V ↦ fderiv ℝ f V H) (q := 1) le_rfl hg Y (W - Y)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul] at h
  rw [add_sub_cancel] at h
  have h2 := pgsemi_weighted_eval_le hfn (by norm_num : 2 ≤ 4) (Y + θ • (W - Y)) ![W - Y, H]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    iteratedFDeriv_two_apply] at h2
  have hx := pgsemi_frob_nonneg (Y + θ • (W - Y))
  have h3 := le_trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith) :
    (1 : ℝ) ≤ (1 + pgsemiFrob (Y + θ • (W - Y))) ^ 2)) h2
  rw [h]
  refine le_of_eq_of_le (congrArg abs (pgstep_fderiv_dir hf (Y + θ • (W - Y)) H (W - Y))) ?_
  rw [mul_assoc]
  exact h3

/-- `|Φ(Y) − Φ(W)| ≤ 2 ‖f‖* |Y − W|` for `Φ(V) = Df(V)[V]`. -/
theorem pgstep_phi_diff {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hfn : pgsemiNorm f ≠ ⊤) (W Y : Fin N → Fin r → Mat d) :
    |fderiv ℝ f Y Y - fderiv ℝ f W W| ≤ 2 * ((pgsemiNorm f).toReal * pgsemiFrob (Y - W)) := by
  have hc := hf.fderiv_right (m := 3) (by norm_num)
  have hg : ContDiff ℝ 1 (fun V ↦ fderiv ℝ f V V) :=
    ((hc.clm_apply contDiff_id).of_le (by norm_num))
  obtain ⟨θ, -, h⟩ := pgstep_taylor_line (g := fun V ↦ fderiv ℝ f V V) (q := 1) le_rfl hg W (Y - W)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul] at h
  rw [add_sub_cancel] at h
  set ξ := W + θ • (Y - W)
  have hD : fderiv ℝ (fun V ↦ fderiv ℝ f V V) ξ (Y - W) =
      fderiv ℝ (fderiv ℝ f) ξ (Y - W) ξ + fderiv ℝ f ξ (Y - W) := by
    have := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ f) (u := fun V ↦ V) (x := ξ)
      (hc.differentiable (by norm_num) ξ) differentiableAt_id
    refine (congrArg (fun L ↦ L (Y - W)) this).trans ?_
    simp
    exact add_comm _ _
  have h2 := pgsemi_weighted_eval_le hfn (by norm_num : 2 ≤ 4) ξ ![Y - W, ξ]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    iteratedFDeriv_two_apply] at h2
  have hx := pgsemi_frob_nonneg ξ
  have hK := pgsemi_frob_nonneg (Y - W)
  have hB : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  have h3 : |fderiv ℝ (fderiv ℝ f) ξ (Y - W) ξ| ≤ (pgsemiNorm f).toReal * pgsemiFrob (Y - W) := by
    have hp : 0 < (1 + pgsemiFrob ξ) ^ 2 := by positivity
    rw [← mul_le_mul_iff_of_pos_left hp]
    calc _ ≤ _ := h2
      _ ≤ (1 + pgsemiFrob ξ) ^ 2 * ((pgsemiNorm f).toReal * pgsemiFrob (Y - W)) := by
          have : pgsemiFrob ξ ≤ (1 + pgsemiFrob ξ) ^ 2 := by nlinarith
          nlinarith [mul_nonneg hB hK]
  have h4 := pgstep_fderiv_le hfn ξ (Y - W)
  rw [h]
  refine le_of_eq_of_le (congrArg abs hD) ?_
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h3 h4
    _ = _ := by ring

/-- **Step 1** (`04:112`–`04:116`), pointwise: with `Δ = −δ W + (1−δ)(H + R^d)` and `Y = W − R^v`,
`|f(W + Δ) − f(W) + δ Φ(Y) − (1−δ) Df(Y)[H]| ≤ ‖f‖* (½|Δ|² + 2|δ||R^v| + 2|R^v||H| + 2|R^d|)`
when `|δ| ≤ 1`. -/
theorem pgstep_step1_pt {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hfn : pgsemiNorm f ≠ ⊤) (W Rv H Rd : Fin N → Fin r → Mat d) {δ : ℝ} (hδ : |δ| ≤ 1) :
    |f (W + ((-δ) • W + (1 - δ) • (H + Rd))) - f W + δ * fderiv ℝ f (W - Rv) (W - Rv) -
        (1 - δ) * fderiv ℝ f (W - Rv) H| ≤
      (pgsemiNorm f).toReal * (1 / 2 * pgsemiFrob ((-δ) • W + (1 - δ) • (H + Rd)) ^ 2 +
        2 * |δ| * pgsemiFrob Rv + 2 * (pgsemiFrob Rv * pgsemiFrob H) + 2 * pgsemiFrob Rd) := by
  set Y := W - Rv with hY
  set Δ := (-δ) • W + (1 - δ) • (H + Rd) with hΔ
  set B := (pgsemiNorm f).toReal with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hRv : pgsemiFrob (W - Y) = pgsemiFrob Rv := by rw [hY, sub_sub_cancel]
  have hRv' : pgsemiFrob (Y - W) = pgsemiFrob Rv := by
    rw [← hRv, ← neg_sub W Y]
    simpa using pgsemi_frob_smul (-1 : ℝ) (W - Y)
  have h1 := pgstep_taylor_two hf hfn W Δ
  have h2 := pgstep_phi_diff hf hfn W Y
  have h3 := pgstep_grad_diff hf hfn W Y H
  have h4 := pgstep_fderiv_le hfn W Rd
  rw [hRv'] at h2
  rw [hRv] at h3
  have hlin : fderiv ℝ f W Δ = -δ * fderiv ℝ f W W + (1 - δ) * fderiv ℝ f W H +
      (1 - δ) * fderiv ℝ f W Rd := by
    simp only [hΔ, map_add, map_smul, smul_eq_mul]
    ring
  have hR := pgsemi_frob_nonneg Rv
  have hH := pgsemi_frob_nonneg H
  have hd := abs_le.1 hδ
  have h1δ : |1 - δ| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have e : f (W + Δ) - f W + δ * fderiv ℝ f Y Y - (1 - δ) * fderiv ℝ f Y H =
      (f (W + Δ) - f W - fderiv ℝ f W Δ) + δ * (fderiv ℝ f Y Y - fderiv ℝ f W W) +
        (1 - δ) * (fderiv ℝ f W H - fderiv ℝ f Y H) + (1 - δ) * fderiv ℝ f W Rd := by
    rw [hlin]; ring
  rw [e]
  have t2 : |δ * (fderiv ℝ f Y Y - fderiv ℝ f W W)| ≤ |δ| * (2 * (B * pgsemiFrob Rv)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have t3 : |(1 - δ) * (fderiv ℝ f W H - fderiv ℝ f Y H)| ≤ 2 * (B * pgsemiFrob Rv * pgsemiFrob H) := by
    rw [abs_mul]
    exact mul_le_mul h1δ h3 (abs_nonneg _) (by norm_num)
  have t4 : |(1 - δ) * fderiv ℝ f W Rd| ≤ 2 * (B * pgsemiFrob Rd) := by
    rw [abs_mul]
    exact mul_le_mul h1δ h4 (abs_nonneg _) (by norm_num)
  have tri : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
    have := abs_add_le (a + b + c) e
    have := abs_add_le (a + b) c
    have := abs_add_le a b
    linarith
  refine (tri _ _ _ _).trans ?_
  nlinarith [mul_nonneg hB0 hR, abs_nonneg δ]

section
open MeasureTheory ProbabilityTheory Homogenization
open scoped Matrix.Norms.Elementwise

variable {d N r : ℕ}

/-- Step 2: the normalization term `Φ(V) = Df(V)[V]` changes by at most `16 N² c₂ ‖f‖* E|U|`
when `U` is replaced by `U·P`. -/
theorem pgstep_step2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Fin N → Fin r → Mat d} {P : Ω → Fin N → Mat d} (hU : Measurable U)
    (hP : Measurable P) (hind : IndepFun U P μ)
    (hP1 : ∀ ι a b, Integrable (fun ω ↦ P ω ι a b) μ ∧
      ∫ ω, P ω ι a b ∂μ = (1 : Mat d) a b)
    (hmom : ∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (P ω ι - 1) ^ 2) μ) {c2 : ℝ}
    (hc2 : ∀ ι, ∫ ω, MatrixChaos.frobNorm (P ω ι - 1) ^ 2 ∂μ ≤ c2)
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤)
    (hUi : Integrable (fun ω ↦ pgsemiFrob (U ω)) μ) :
    |∫ ω, fderiv ℝ f (fun i j ↦ U ω i j * P ω i) (fun i j ↦ U ω i j * P ω i) ∂μ -
        ∫ ω, fderiv ℝ f (U ω) (U ω) ∂μ| ≤
      16 * N ^ 2 * c2 * ((pgsemiNorm f).toReal * ∫ ω, pgsemiFrob (U ω) ∂μ) := by
  classical
  have : BorelSpace (Fin N → Fin r → Mat d) := inferInstance
  have : SecondCountableTopology (Fin N → Fin r → Mat d) := inferInstance
  have : BorelSpace ((Fin N → Fin r → Mat d) × (Fin N → Fin r → Mat d)) := Prod.borelSpace
  set F := (pgsemiNorm f).toReal with hF
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  have hdf : Continuous (fun V ↦ fderiv ℝ f V) := hf.continuous_fderiv (by norm_num)
  have hxt : Continuous (fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦
      fun k j ↦ p.1 k j * p.2 k) := by
    refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)).matrix_mul
      ((continuous_apply k).comp continuous_snd)
  let E : Ω → Fin N → Mat d := fun ω ι ↦ P ω ι - 1
  have hφ' : Measurable fun t : Fin N → Mat d ↦ fun ι ↦ t ι - 1 :=
    Measurable.of_eval fun ι ↦ (measurable_pi_apply ι).sub_const _
  have hEm : Measurable E := hφ'.comp hP
  have hind' : IndepFun U E μ := hind.comp measurable_id hφ'
  let ε : Ω → ℝ := fun ω ↦ pgstepEps (P ω)
  have hε0 (ω : Ω) : 0 ≤ ε ω := pgstepEps_nonneg _
  have hεle (ι : Fin N) (ω : Ω) : MatrixChaos.frobNorm (E ω ι) ≤ ε ω := pgstepEps_le _ ι
  obtain ⟨hint2, hE2⟩ := pgstepEps_moment hP hmom hc2
  have hεm : Measurable ε := measurable_pgstepEps.comp hP
  have hεi : Integrable ε μ :=
    (hint2.add (integrable_const (1 : ℝ))).mono' hεm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hε0 ω), Pi.add_apply]
        nlinarith [sq_nonneg (ε ω - 1)])
  have hUm : Measurable fun ω ↦ pgsemiFrob (U ω) :=
    (pgstep_frob_continuous (N := N) (r := r)).measurable.comp hU
  have hindUε : IndepFun (fun ω ↦ pgsemiFrob (U ω)) ε μ :=
    hind.comp (pgstep_frob_continuous.measurable) measurable_pgstepEps
  have hindUε2 : IndepFun (fun ω ↦ pgsemiFrob (U ω)) (fun ω ↦ ε ω ^ 2) μ :=
    hind.comp (pgstep_frob_continuous.measurable) (measurable_pgstepEps.pow_const 2)
  have hUε : Integrable (fun ω ↦ pgsemiFrob (U ω) * ε ω) μ := hindUε.integrable_mul hUi hεi
  have hUε2 : Integrable (fun ω ↦ pgsemiFrob (U ω) * ε ω ^ 2) μ := hindUε2.integrable_mul hUi hint2
  -- the tuples
  have hxtm : Measurable (fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦
      fun k j ↦ p.1 k j * p.2 k) := hxt.measurable
  let H0 : Ω → Fin N → Fin r → Mat d := fun ω k j ↦ U ω k j * E ω k
  have hH0m : Measurable H0 := hxtm.comp (hU.prodMk hEm)
  have hH0 (ω : Ω) : pgsemiFrob (H0 ω) ≤ pgsemiFrob (U ω) * ε ω :=
    pgsemi_frob_mul_right_le (U ω) (E ω) (hε0 ω) (hεle · ω)
  let UP : Ω → Fin N → Fin r → Mat d := fun ω i j ↦ U ω i j * P ω i
  have hUPe (ω : Ω) : UP ω = U ω + H0 ω := by
    funext i j
    simp [UP, H0, E, mul_sub]
  have hUPm : Measurable UP := by
    have : UP = fun ω i j ↦ U ω i j * (1 + E ω i) := by funext ω i j; simp [UP, E]
    rw [this]
    exact (continuous_pi fun k ↦ continuous_pi fun j ↦
      ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)).matrix_mul
      (continuous_const.add ((continuous_apply k).comp continuous_snd)) :
      Continuous fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦
        fun i j ↦ p.1 i j * (1 + p.2 i)).measurable.comp (hU.prodMk hEm)
  -- measurability of `ω ↦ Df(V ω)[H ω]`
  have hmeas : ∀ {V H : Ω → Fin N → Fin r → Mat d}, Measurable V → Measurable H →
      Measurable fun ω ↦ fderiv ℝ f (V ω) (H ω) := fun hV hH ↦
    have hc : Continuous fun p : (Fin N → Fin r → Mat d) × (Fin N → Fin r → Mat d) ↦
        fderiv ℝ f p.1 p.2 := (hdf.comp continuous_fst).clm_apply continuous_snd
    have : OpensMeasurableSpace ((Fin N → Fin r → Mat d) × (Fin N → Fin r → Mat d)) := inferInstance
    hc.measurable.comp (hV.prodMk hH)
  have hbd : ∀ (V H : Ω → Fin N → Fin r → Mat d) (ω : Ω),
      |fderiv ℝ f (V ω) (H ω)| ≤ F * pgsemiFrob (H ω) := fun V H ω ↦ pgstep_fderiv_le hfn _ _
  -- three terms
  let T1 : Ω → ℝ := fun ω ↦ fderiv ℝ f (UP ω) (U ω) - fderiv ℝ f (U ω) (U ω)
  let T2 : Ω → ℝ := fun ω ↦ fderiv ℝ f (U ω) (H0 ω)
  let T3 : Ω → ℝ := fun ω ↦ fderiv ℝ f (UP ω) (H0 ω) - fderiv ℝ f (U ω) (H0 ω)
  have hiU : ∀ V : Ω → Fin N → Fin r → Mat d, Measurable V →
      Integrable (fun ω ↦ fderiv ℝ f (V ω) (U ω)) μ := fun V hV ↦
    (hUi.const_mul F).mono' (hmeas hV hU).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hbd V U ω)
  have hiH : ∀ V : Ω → Fin N → Fin r → Mat d, Measurable V →
      Integrable (fun ω ↦ fderiv ℝ f (V ω) (H0 ω)) μ := fun V hV ↦
    (hUε.const_mul F).mono' (hmeas hV hH0m).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (hbd V H0 ω).trans (mul_le_mul_of_nonneg_left (hH0 ω) hF0))
  have hT2i : Integrable T2 μ := hiH U hU
  have hT3b (ω : Ω) : |T3 ω| ≤ 4 * (F * (pgsemiFrob (U ω) * ε ω ^ 2)) := by
    have h := pgstep_taylor (q := 1) le_rfl (g := fun V ↦ fderiv ℝ f V (H0 ω))
      (hf.fderiv_right (m := 3) (by norm_num) |>.clm_apply contDiff_const |>.of_le (by norm_num))
      (B := F * pgsemiFrob (H0 ω))
      (fun l hl V H ↦ pgstep_dirderiv_le hf hfn (H0 ω) (l := l) (by omega) V H) (U ω) (E ω)
      (hε0 ω) (hεle · ω)
    have e1 : (fun i j ↦ U ω i j * (1 + E ω i)) = UP ω := by funext i j; simp [UP, E]
    simp only [e1, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedFDeriv_zero_apply] at h
    refine (show |T3 ω| ≤ _ from h).trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hH0 ω) hF0) (hε0 ω)
    norm_num
    nlinarith [this]
  have hT3m : Measurable T3 := (hmeas hUPm hH0m).sub (hmeas hU hH0m)
  have hT3i : Integrable T3 μ :=
    (hUε2.const_mul (4 * F)).mono' hT3m.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; refine (hT3b ω).trans (le_of_eq ?_); ring)
  have hT1i : Integrable T1 μ := (hiU UP hUPm).sub (hiU U hU)
  -- term 2 has mean zero
  have hT20 : ∫ ω, T2 ω ∂μ = 0 := by
    refine pgstep_mean_zero (G := fun p ↦ fderiv ℝ f p.1 (fun k j ↦ p.1 k j * p.2 k)) hU hEm hind'
      (fun ι a b ↦ (hP1 ι a b).1.sub (integrable_const _)) (fun ι a b ↦ ?_)
      ((hdf.comp continuous_fst).clm_apply hxt).stronglyMeasurable (fun x s t ↦ ?_)
      (fun x c t ↦ ?_) hT2i
    · change ∫ ω, (P ω ι a b - (1 : Mat d) a b) ∂μ = 0
      rw [integral_sub (hP1 ι a b).1 (integrable_const _), (hP1 ι a b).2]
      simp
    · have : (fun k j ↦ x k j * (s + t) k) = (fun k j ↦ x k j * s k) + fun k j ↦ x k j * t k := by
        funext k j; simp [mul_add]
      simp only [this, map_add]
    · have : (fun k j ↦ x k j * (c • t) k) = c • fun k j ↦ x k j * t k := by
        funext k j; simp
      simp only [this, map_smul, smul_eq_mul]
  -- term 1
  have hT1 : |∫ ω, T1 ω ∂μ| ≤ 12 * N ^ 2 * c2 * (F * ∫ ω, pgsemiFrob (U ω) ∂μ) := by
    have h := pgstep_lagged_dir (dir := id) hU hP hind hP1 hmom hc2 hf hfn continuous_id hUi
    simp only [id] at h
    rw [← integral_sub (hiU UP hUPm) (hiU U hU)] at h
    exact h
  have hΦ (ω : Ω) : fderiv ℝ f (UP ω) (UP ω) =
      fderiv ℝ f (UP ω) (U ω) + fderiv ℝ f (UP ω) (H0 ω) := by
    have := map_add (fderiv ℝ f (UP ω)) (U ω) (H0 ω)
    rw [← hUPe ω] at this
    exact this
  have hsplit : ∫ ω, fderiv ℝ f (UP ω) (UP ω) ∂μ - ∫ ω, fderiv ℝ f (U ω) (U ω) ∂μ =
      ∫ ω, T1 ω ∂μ + ∫ ω, T2 ω ∂μ + ∫ ω, T3 ω ∂μ := by
    have e1 : ∫ ω, fderiv ℝ f (UP ω) (UP ω) ∂μ = ∫ ω, fderiv ℝ f (UP ω) (U ω) ∂μ +
        ∫ ω, fderiv ℝ f (UP ω) (H0 ω) ∂μ := by
      rw [← integral_add (hiU UP hUPm) (hiH UP hUPm)]
      exact integral_congr_ae (ae_of_all _ hΦ)
    have e2 : ∫ ω, fderiv ℝ f (UP ω) (H0 ω) ∂μ = ∫ ω, T2 ω ∂μ + ∫ ω, T3 ω ∂μ := by
      rw [← integral_add hT2i hT3i]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [T2, T3]; ring)
    have e3 : ∫ ω, T1 ω ∂μ = ∫ ω, fderiv ℝ f (UP ω) (U ω) ∂μ - ∫ ω, fderiv ℝ f (U ω) (U ω) ∂μ :=
      integral_sub (hiU UP hUPm) (hiU U hU)
    linarith
  have hT3 : |∫ ω, T3 ω ∂μ| ≤ 4 * N ^ 2 * c2 * (F * ∫ ω, pgsemiFrob (U ω) ∂μ) := by
    have h1 := norm_integral_le_of_norm_le (hUε2.const_mul (4 * F)) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; refine (hT3b ω).trans (le_of_eq ?_); ring)
    have h2 := hindUε2.integral_mul_eq_mul_integral hUi.aestronglyMeasurable
      hint2.aestronglyMeasurable
    simp only [Pi.mul_apply] at h2
    rw [Real.norm_eq_abs, integral_const_mul, h2] at h1
    refine h1.trans ?_
    have hU0 : 0 ≤ ∫ ω, pgsemiFrob (U ω) ∂μ := integral_nonneg fun ω ↦ pgsemi_frob_nonneg _
    have := mul_le_mul_of_nonneg_left hE2 hU0
    nlinarith [this, mul_nonneg hF0 hU0]
  rw [hsplit, hT20, add_zero]
  calc _ ≤ |∫ ω, T1 ω ∂μ| + |∫ ω, T3 ω ∂μ| := abs_add_le _ _
    _ ≤ _ := by linarith

end

end IntermittentField
