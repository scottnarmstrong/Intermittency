module

public import AnomalousScaling.Fresh.Shell.Matrix
public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Frozen.cube_isDomain
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Shell.MeanValue
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# The stationary one-shell matrix

AZ Lemma 6.1(c), `06-fresh.tex:47–53` and `67`. `Ψ_k(x)` is the limit of `Ψ_{k,B_ρ(x)}(x)` as
`ρ → ∞`. It is defined here as the limit along `ρ = 3ⁿ`, which exists almost surely; the
convergence in `L²(P)` along all `ρ` is part of the estimates. The matrix of shell `k` of the
environment `ω` is `oneShellStationary x (ω k)`.
-/

public section

open MeasureTheory Filter Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

variable {d : ℕ}

/-- Euclidean balls are nonempty bounded open sets. -/
theorem isDomain_oneShellBall (x : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpen (euclideanBall x ρ) ∧ Bornology.IsBounded (euclideanBall x ρ) ∧
      (euclideanBall x ρ).Nonempty :=
  ⟨isOpen_euclideanBall x ρ, Metric.isBounded_ball.subset (euclideanBall_subset_metricBall hρ),
    x, center_mem_euclideanBall x hρ⟩

private theorem oneShellBall_mono (x : Vec d) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') :
    euclideanBall x ρ ⊆ euclideanBall x ρ' :=
  fun _ hy ↦ lt_of_lt_of_le (b := ρ ^ 2) hy (pow_le_pow_left₀ hρ h 2)

variable [NeZero d]

/-- The sequence `Ψ_{B_{3ⁿ}(x)}(x)`. -/
@[expose] noncomputable def oneShellBallSeq (x : Vec d) (j : ShellField d) (n : ℕ) : Mat d :=
  oneShellMatrix (isDomain_oneShellBall x (show (0 : ℝ) < 3 ^ n by positivity)) j x

/-- The stationary one-shell matrix `Ψ(x)` of the shell field `j`. -/
@[expose] noncomputable def oneShellStationary (x : Vec d) (j : ShellField d) : Mat d :=
  Matrix.of fun i m ↦ limUnder atTop fun n ↦ oneShellBallSeq x j n i m

private theorem measurable_oneShellBallSeq (x : Vec d) (n : ℕ) (i m : Fin d) :
    Measurable fun j : ShellField d ↦ oneShellBallSeq x j n i m :=
  measurable_oneShellMatrix _ (center_mem_euclideanBall x (by positivity)) i m

theorem measurable_oneShellStationary_apply (x : Vec d) (i m : Fin d) :
    Measurable fun j : ShellField d ↦ oneShellStationary x j i m :=
  (StronglyMeasurable.limUnder (l := atTop)
    fun n ↦ (measurable_oneShellBallSeq x n i m).stronglyMeasurable).measurable

/-- AZ Lemma 6.1(b) (`06-fresh.tex:41–46`), in the moment form used in the proof of (c)
(`06-fresh.tex:69`). There is `C(d) > 0` such that, for every shell model `M` with exponent `γ`
(the paper's `\cgamma`) and constant `cstar`, every shell index `k`, all nonempty bounded open
sets `U ⊆ U'`, every `x ∈ U` and every `ρ > 0` with `B_ρ(x) ⊆ U`, writing `Ψ_{k,U}(x)` for
`oneShellMatrix hU (ω k) x` (the matrix of shell `k` of the environment `ω`, under `M.P`):

* every entry of `Ψ_{k,U}(x) - Ψ_{k,U'}(x)` has first absolute moment at most
  `C 3^{γk} (3^k/ρ)^{d/2}` (the `L¹` form of the `ψ₂` bound of 6.1(b));
* `E[‖Ψ_{k,U}(x) - Ψ_{k,U'}(x)‖² ]` is at most `C (3^{γk})² (3^k/ρ)^d`, `‖·‖` the matrix
  operator norm;
* `E[(tr Ψ_{k,U}(x))²]` is at most `C (3^{γk})² (3^k/ρ)^d`.

The second moments are bounded in `ENNReal` through `∫⁻`, so finiteness is part of the claim.
It is the input to the `L²` convergence in 6.1(c) and to the fresh-shell variance bounds. -/
theorem exists_lintegral_sq_sub_trace_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (U U' : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (hU' : IsOpen U' ∧ Bornology.IsBounded U' ∧ U'.Nonempty), U ⊆ U' →
      ∀ x ∈ U, ∀ ρ : ℝ, 0 < ρ → euclideanBall x ρ ⊆ U →
      (∀ i m : Fin d,
        ∫⁻ ω : ℤ → ShellField d,
            ‖oneShellMatrix hU (ω k) x i m - oneShellMatrix hU' (ω k) x i m‖ₑ ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * ((3 : ℝ) ^ k / ρ) ^ ((d : ℝ) / 2))) ∧
      ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal (matrixOperatorNorm
            (oneShellMatrix hU (ω k) x - oneShellMatrix hU' (ω k) x) ^ 2) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * ((3 : ℝ) ^ (γ * (k : ℝ))) ^ 2 * ((3 : ℝ) ^ k / ρ) ^ d) ∧
      ∫⁻ ω : ℤ → ShellField d,
          ENNReal.ofReal (Matrix.trace (oneShellMatrix hU (ω k) x) ^ 2) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * ((3 : ℝ) ^ (γ * (k : ℝ))) ^ 2 * ((3 : ℝ) ^ k / ρ) ^ d) := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_oneShellMatrix_sub_trace_le d
  refine ⟨8 * C ^ 2 + 2 * C, by positivity, ?_⟩
  intro M γ cstar hM k U U' hU hU' hUU x hx ρ hρ hball
  have hh := h M γ cstar hM k U U' hU hU' hUU x hx ρ hρ hball
  set a := (3 : ℝ) ^ (γ * (k : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  set R := (3 : ℝ) ^ k / ρ with hRdef
  have hR : 0 < R := div_pos (zpow_pos (by norm_num) _) hρ
  set q := R ^ ((d : ℝ) / 2) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hR _
  have hq2 : q ^ 2 = R ^ d := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R d]
    congr 1
    push_cast
    ring
  have h1 := (le_self_add.trans hh : psi2Norm _ M.P.toMeasure ≤ ENNReal.ofReal (C * a * q))
  have h2 := (le_add_self.trans hh : psi2Norm _ M.P.toMeasure ≤ ENNReal.ofReal (C * a * q))
  have hsq (X : (ℤ → ShellField d) → ℝ)
      (hψ : psi2Norm X M.P.toMeasure ≤ ENNReal.ofReal (C * a * q)) :
      ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((8 * C ^ 2 + 2 * C) * a ^ 2 * R ^ d) := by
    have h := (eLpNorm'_le_psi2Norm (μ := M.P.toMeasure) (X := X) (q := 2) one_le_two).trans
      (mul_le_mul_right hψ _)
    rw [eLpNorm'_eq_lintegral_enorm, ← ENNReal.ofReal_mul (by positivity), one_div,
      ENNReal.rpow_inv_le_iff two_pos, ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by norm_num)] at h
    refine (le_of_eq (lintegral_congr fun ω ↦ ?_)).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    · rw [Real.rpow_two, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
        show (2 : ℝ) ^ 2 * 2 * (C * a * q) ^ 2 = 8 * C ^ 2 * a ^ 2 * q ^ 2 by ring, hq2]
      have : 0 ≤ C * a ^ 2 * R ^ d := by positivity
      nlinarith only [this]
  refine ⟨fun i m ↦ ?_, hsq _ h1, hsq _ h2⟩
  have h := (eLpNorm'_le_psi2Norm (μ := M.P.toMeasure)
    (X := fun ω : ℤ → ShellField d ↦
      (oneShellMatrix hU (ω k) x - oneShellMatrix hU' (ω k) x) i m) (q := 1) le_rfl).trans
    (mul_le_mul_right ((psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans h1) _)
  swap
  · rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
    exact abs_entry_le_matrixOperatorNorm _ i m
  rw [eLpNorm'_eq_lintegral_enorm, ← ENNReal.ofReal_mul (by positivity), div_one] at h
  simp only [ENNReal.rpow_one, Real.sqrt_one, mul_one, Matrix.sub_apply] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 : 0 ≤ C ^ 2 * (a * q) := by positivity
  nlinarith only [h0]

/-- The sequence defining the stationary one-shell matrix converges almost surely. -/
theorem ae_tendsto_oneShellStationary (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar)
    (k : ℤ) (x : Vec d) :
    ∀ᵐ ω ∂M.P.toMeasure, Tendsto (oneShellBallSeq x (ω k)) atTop
      (𝓝 (oneShellStationary x (ω k))) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_sq_sub_trace_le d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hentry (i m : Fin d) : ∀ᵐ ω ∂M.P.toMeasure,
      Tendsto (fun n ↦ oneShellBallSeq x (ω k) n i m) atTop
        (𝓝 (oneShellStationary x (ω k) i m)) := by
    set a := (3 : ℝ) ^ (γ * (k : ℝ))
    have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    let θ : ℝ := (3 : ℝ) ^ (-((d : ℝ) / 2))
    have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
    have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hd])
    let A := C * a * ((3 : ℝ) ^ k) ^ ((d : ℝ) / 2)
    have hA : 0 ≤ A := mul_nonneg (mul_nonneg hC.le ha.le)
      (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _)
    let Δ (n : ℕ) (ω : ℤ → ShellField d) :=
      ‖oneShellBallSeq x (ω k) n i m - oneShellBallSeq x (ω k) (n + 1) i m‖ₑ
    have hΔm (n : ℕ) : Measurable (Δ n) :=
      (((measurable_oneShellBallSeq x n i m).sub (measurable_oneShellBallSeq x (n + 1) i m)).comp
        (ShellField.measurable_shellCoordinate k)).enorm
    have hΔ (n : ℕ) : ∫⁻ ω, Δ n ω ∂M.P.toMeasure ≤ ENNReal.ofReal (A * θ ^ n) := by
      have hr : (0 : ℝ) < 3 ^ n := by positivity
      have hxn := center_mem_euclideanBall x hr
      have h := (h M γ cstar hM k _ _ (isDomain_oneShellBall x hr)
        (isDomain_oneShellBall x (show (0 : ℝ) < 3 ^ (n + 1) by positivity))
        (oneShellBall_mono x hr.le (pow_le_pow_right₀ (by norm_num) n.le_succ)) x hxn _ hr
        subset_rfl).1 i m
      refine h.trans_eq (congrArg ENNReal.ofReal ?_)
      have he : ((3 : ℝ) ^ k / 3 ^ n) ^ ((d : ℝ) / 2) =
          ((3 : ℝ) ^ k) ^ ((d : ℝ) / 2) * θ ^ n := by
        rw [Real.div_rpow (zpow_nonneg (by norm_num) _) hr.le, div_eq_mul_inv]
        congr 1
        simp only [θ]
        rw [Real.rpow_neg (by norm_num), inv_pow, ← Real.rpow_natCast 3 n,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((3 : ℝ) ^ ((d : ℝ) / 2)) n,
          ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ)]
      change C * a * ((3 : ℝ) ^ k / 3 ^ n) ^ ((d : ℝ) / 2) = A * θ ^ n
      rw [he]
      simp only [A, mul_assoc]
    have hfin : ∫⁻ ω, ∑' n, Δ n ω ∂M.P.toMeasure ≠ ⊤ := by
      rw [lintegral_tsum fun n ↦ (hΔm n).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hΔ)
      exact ((summable_geometric_of_lt_one hθ.le hθ1).mul_left A).tsum_ofReal_ne_top
    filter_upwards [ae_lt_top (Measurable.tsum hΔm) hfin] with ω hω
    have hc : CauchySeq fun n ↦ oneShellBallSeq x (ω k) n i m :=
      cauchySeq_of_edist_le_of_tsum_ne_top (fun n ↦ Δ n ω)
        (fun n ↦ (edist_eq_enorm_sub _ _).le) hω.ne
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun m ↦ hentry i m] with ω hω
  exact tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun m ↦ hω i m

omit [NeZero d] in
private theorem measurable_oneShellNormSq (A B : (ℤ → ShellField d) → Mat d)
    (hA : ∀ i m, Measurable fun ω ↦ A ω i m) (hB : ∀ i m, Measurable fun ω ↦ B ω i m) :
    Measurable fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (A ω - B ω) ^ 2) :=
  ((ShellField.continuous_matrixOperatorNorm.measurable.comp
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦ (hA i m).sub (hB i m))).pow_const
      2).ennreal_ofReal

omit [NeZero d] in
private theorem oneShellNormSq_sub_le (A B : Mat d) :
    ENNReal.ofReal (matrixOperatorNorm (A - B) ^ 2) ≤
      2 * ENNReal.ofReal (matrixOperatorNorm A ^ 2) +
        2 * ENNReal.ofReal (matrixOperatorNorm B ^ 2) := by
  have h : matrixOperatorNorm (A - B) ≤ matrixOperatorNorm A + matrixOperatorNorm B := by
    change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A - B)‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ +
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖
    rw [map_sub]
    exact norm_sub_le _ _
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (pow_le_pow_left₀ (matrixOperatorNorm_nonneg _) h 2).trans ?_
  have h0 := sq_nonneg (matrixOperatorNorm A - matrixOperatorNorm B)
  nlinarith only [h0]

/-- AZ Lemma 6.1(c): the limit, its second moment and the comparison with `Ψ_U`. -/
theorem exists_oneShellStationary_bounds (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (x : Vec d),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ ρ : ℝ in atTop, ∀ hρ : 0 < ρ,
        ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal (matrixOperatorNorm
          (oneShellMatrix (isDomain_oneShellBall x hρ) (ω k) x -
            oneShellStationary x (ω k)) ^ 2) ∂M.P.toMeasure ≤ ENNReal.ofReal ε) ∧
      ∫⁻ ω : ℤ → ShellField d,
          ENNReal.ofReal (matrixOperatorNorm (oneShellStationary x (ω k)) ^ 2) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (2 * γ * (k : ℝ))) ∧
      ∀ (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (ρ : ℝ),
        0 < ρ → euclideanBall x ρ ⊆ U →
        ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal (matrixOperatorNorm
            (oneShellMatrix hU (ω k) x - oneShellStationary x (ω k)) ^ 2) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (2 * γ * (k : ℝ)) * ((3 : ℝ) ^ k / ρ) ^ d) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_sq_sub_trace_le d
  obtain ⟨C₁, hC₁, hpt⟩ := exists_psi2Norm_oneShellMatrix_le d
  refine ⟨16 * C₁ ^ 2 + 8 * C + 1, by positivity, fun M γ cstar hM k x ↦ ?_⟩
  set a := (3 : ℝ) ^ (γ * (k : ℝ)) with hadef
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha2 : (3 : ℝ) ^ (2 * γ * (k : ℝ)) = a ^ 2 := by
    rw [hadef, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [ha2]
  have hmeas (V : Set (Vec d)) (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
      (hxV : x ∈ V) (i m : Fin d) :
      Measurable fun ω : ℤ → ShellField d ↦ oneShellMatrix hV (ω k) x i m :=
    (measurable_oneShellMatrix hV hxV i m).comp (ShellField.measurable_shellCoordinate k)
  have hS (i m : Fin d) : Measurable fun ω : ℤ → ShellField d ↦
      oneShellStationary x (ω k) i m :=
    (measurable_oneShellStationary_apply x i m).comp (ShellField.measurable_shellCoordinate k)
  have hcmp (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (ρ : ℝ)
      (hρ : 0 < ρ) (hball : euclideanBall x ρ ⊆ U) :
      ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal (matrixOperatorNorm
          (oneShellMatrix hU (ω k) x - oneShellStationary x (ω k)) ^ 2) ∂M.P.toMeasure ≤
        ENNReal.ofReal (4 * C * a ^ 2 * ((3 : ℝ) ^ k / ρ) ^ d) := by
    set R := (3 : ℝ) ^ k / ρ
    have hR : 0 < R := div_pos (zpow_pos (by norm_num) _) hρ
    have hxU : x ∈ U := hball (center_mem_euclideanBall x hρ)
    let F (n : ℕ) (ω : ℤ → ShellField d) := ENNReal.ofReal (matrixOperatorNorm
      (oneShellMatrix hU (ω k) x - oneShellBallSeq x (ω k) n) ^ 2)
    have hFm (n : ℕ) : Measurable (F n) :=
      measurable_oneShellNormSq _ _ (hmeas U hU hxU) fun i m ↦
        (measurable_oneShellBallSeq x n i m).comp (ShellField.measurable_shellCoordinate k)
    have hF : ∀ᶠ n in atTop, ∫⁻ ω, F n ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (4 * C * a ^ 2 * R ^ d) := by
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
        (show (1 : ℝ) < 3 by norm_num)).eventually_ge_atTop ρ] with n hn
      have hr : (0 : ℝ) < 3 ^ n := by positivity
      have hB := isDomain_oneShellBall x hr
      have hW : IsOpen (U ∪ euclideanBall x (3 ^ n)) ∧
          Bornology.IsBounded (U ∪ euclideanBall x (3 ^ n)) ∧
          (U ∪ euclideanBall x (3 ^ n)).Nonempty :=
        ⟨hU.1.union hB.1, hU.2.1.union hB.2.1, hU.2.2.mono Set.subset_union_left⟩
      have hsub : euclideanBall x ρ ⊆ euclideanBall x (3 ^ n) := oneShellBall_mono x hρ.le hn
      have h1 := (h M γ cstar hM k U _ hU hW Set.subset_union_left x hxU ρ hρ hball).2.1
      have h2 := (h M γ cstar hM k _ _ hB hW Set.subset_union_right x
        (center_mem_euclideanBall x hr) ρ hρ hsub).2.1
      let G (V : Set (Vec d)) (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
          (ω : ℤ → ShellField d) := ENNReal.ofReal (matrixOperatorNorm
        (oneShellMatrix hV (ω k) x - oneShellMatrix hW (ω k) x) ^ 2)
      have hGm : Measurable (G U hU) :=
        measurable_oneShellNormSq _ _ (hmeas U hU hxU) (hmeas _ hW (Or.inl hxU))
      have hpt (ω : ℤ → ShellField d) : F n ω ≤ 2 * G U hU ω + 2 * G _ hB ω := by
        have he : oneShellMatrix hU (ω k) x - oneShellBallSeq x (ω k) n =
            (oneShellMatrix hU (ω k) x - oneShellMatrix hW (ω k) x) -
              (oneShellMatrix hB (ω k) x - oneShellMatrix hW (ω k) x) :=
          (sub_sub_sub_cancel_right _ _ _).symm
        simp only [F, he]
        exact oneShellNormSq_sub_le _ _
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left (hGm.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      refine (add_le_add (mul_le_mul_right h1 2) (mul_le_mul_right h2 2)).trans_eq ?_
      have h0 : 0 ≤ C * a ^ 2 * R ^ d := by positivity
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (mul_nonneg zero_le_two h0) (mul_nonneg zero_le_two h0)]
      exact congrArg ENNReal.ofReal (by ring)
    have hlim : ∀ᵐ ω ∂M.P.toMeasure, liminf (fun n ↦ F n ω) atTop =
        ENNReal.ofReal (matrixOperatorNorm
          (oneShellMatrix hU (ω k) x - oneShellStationary x (ω k)) ^ 2) := by
      filter_upwards [ae_tendsto_oneShellStationary M γ cstar hM k x] with ω hω
      refine (ENNReal.tendsto_ofReal ?_).liminf_eq
      exact ((ShellField.continuous_matrixOperatorNorm.tendsto _).comp
        (hω.const_sub _)).pow 2
    rw [← lintegral_congr_ae hlim]
    exact (lintegral_liminf_le hFm).trans (liminf_le_of_frequently_le' hF.frequently)
  have hbig (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (ρ : ℝ)
      (hρ : 0 < ρ) (hball : euclideanBall x ρ ⊆ U) :
      ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal (matrixOperatorNorm
          (oneShellMatrix hU (ω k) x - oneShellStationary x (ω k)) ^ 2) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((16 * C₁ ^ 2 + 8 * C + 1) * a ^ 2 * ((3 : ℝ) ^ k / ρ) ^ d) := by
    refine (hcmp U hU ρ hρ hball).trans (ENNReal.ofReal_le_ofReal ?_)
    have hR : 0 ≤ (3 : ℝ) ^ k / ρ := div_nonneg (zpow_nonneg (by norm_num) _) hρ.le
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg a))
      (pow_nonneg hR d)
    have h0 := sq_nonneg C₁
    linarith only [h0, hC]
  refine ⟨fun ε hε ↦ ?_, ?_, hbig⟩
  · have hd : d ≠ 0 := NeZero.ne d
    have ht : Tendsto (fun ρ : ℝ ↦ (16 * C₁ ^ 2 + 8 * C + 1) * a ^ 2 * ((3 : ℝ) ^ k / ρ) ^ d)
        atTop (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := (3 : ℝ) ^ k)).div_atTop tendsto_id).pow d
      simpa only [id_eq, zero_pow hd, mul_zero] using
        h.const_mul ((16 * C₁ ^ 2 + 8 * C + 1) * a ^ 2)
    filter_upwards [ht.eventually (ge_mem_nhds hε)] with ρ hρε hρ
    exact (hbig _ (isDomain_oneShellBall x hρ) ρ hρ subset_rfl).trans
      (ENNReal.ofReal_le_ofReal hρε)
  · have hr : (0 : ℝ) < 3 ^ k := zpow_pos (by norm_num) _
    have hxQ : x ∈ cube x (k + 2) := by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
      intro i
      have h3 : (0 : ℝ) < 3 ^ (k + 2) := zpow_pos (by norm_num) _
      simp only [vadd_eq_add, neg_add_cancel, Pi.zero_apply]
      constructor <;> linarith only [h3]
    have hball : euclideanBall x ((3 : ℝ) ^ k) ⊆ cube x (k + 2) := fun y hy ↦ by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
      intro i
      have h1 : |y i - x i| < (3 : ℝ) ^ k := by
        have h := euclideanBall_subset_metricBall hr hy
        rw [Metric.mem_ball, dist_eq_norm] at h
        exact (norm_le_pi_norm (y - x) i).trans_lt h
      have h2 : (3 : ℝ) ^ (k + 2) = 9 * 3 ^ k := by
        rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num [mul_comm]
      have h3 := abs_lt.1 h1
      change -(1 / 2 : ℝ) * 3 ^ (k + 2) < -x i + y i ∧ -x i + y i < 1 / 2 * 3 ^ (k + 2)
      rw [h2]
      constructor <;> linarith only [h3.1, h3.2, hr]
    have hQ := cube_isDomain (d := d) x (k + 2)
    have h1 := hcmp _ hQ _ hr hball
    rw [div_self hr.ne', one_pow, mul_one] at h1
    have h2 : ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal
        (matrixOperatorNorm (oneShellMatrix hQ (ω k) x) ^ 2) ∂M.P.toMeasure ≤
        ENNReal.ofReal (8 * C₁ ^ 2 * a ^ 2) := by
      have hψ := hpt M γ cstar hM k (k + 2) x x hxQ
      rw [← hadef] at hψ
      have h := (eLpNorm'_le_psi2Norm (μ := M.P.toMeasure) (q := 2)
        (X := fun ω : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellMatrix hQ (ω k) x))
        one_le_two).trans (mul_le_mul_right hψ _)
      rw [eLpNorm'_eq_lintegral_enorm, ← ENNReal.ofReal_mul (by positivity), one_div,
        ENNReal.rpow_inv_le_iff two_pos, ENNReal.ofReal_rpow_of_nonneg (by positivity)
          (by norm_num)] at h
      refine (le_of_eq (lintegral_congr fun ω ↦ ?_)).trans
        (h.trans_eq (congrArg ENNReal.ofReal ?_))
      · rw [Real.enorm_of_nonneg (matrixOperatorNorm_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) (by norm_num),
          Real.rpow_two]
      · rw [Real.rpow_two, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
        ring
    have hm1 : Measurable fun ω : ℤ → ShellField d ↦ ENNReal.ofReal
        (matrixOperatorNorm (oneShellMatrix hQ (ω k) x) ^ 2) :=
      ((ShellField.continuous_matrixOperatorNorm.measurable.comp
        (Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦
          hmeas _ hQ hxQ i m)).pow_const 2).ennreal_ofReal
    have hpoint (ω : ℤ → ShellField d) :
        ENNReal.ofReal (matrixOperatorNorm (oneShellStationary x (ω k)) ^ 2) ≤
          2 * ENNReal.ofReal (matrixOperatorNorm (oneShellMatrix hQ (ω k) x) ^ 2) +
            2 * ENNReal.ofReal (matrixOperatorNorm
              (oneShellMatrix hQ (ω k) x - oneShellStationary x (ω k)) ^ 2) := by
      have h := oneShellNormSq_sub_le (oneShellMatrix hQ (ω k) x)
        (oneShellMatrix hQ (ω k) x - oneShellStationary x (ω k))
      rwa [sub_sub_cancel] at h
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine (add_le_add (mul_le_mul_right h2 2) (mul_le_mul_right h1 2)).trans ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := sq_nonneg a
    nlinarith only [h0]

/-- AZ Lemma 6.1(c): `tr Ψ_k(x) = 0` almost surely. -/
theorem ae_trace_oneShellStationary (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar)
    (k : ℤ) (x : Vec d) :
    ∀ᵐ ω ∂M.P.toMeasure, Matrix.trace (oneShellStationary x (ω k)) = 0 := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_sq_sub_trace_le d
  set a := (3 : ℝ) ^ (γ * (k : ℝ))
  let F (n : ℕ) (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (Matrix.trace (oneShellBallSeq x (ω k) n) ^ 2)
  have hFm (n : ℕ) : Measurable (F n) := by
    have h : Measurable fun ω : ℤ → ShellField d ↦
        Matrix.trace (oneShellBallSeq x (ω k) n) :=
      Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_oneShellBallSeq x n i i).comp (ShellField.measurable_shellCoordinate k)
    exact (h.pow_const 2).ennreal_ofReal
  have hF (n : ℕ) : ∫⁻ ω, F n ω ∂M.P.toMeasure ≤
      ENNReal.ofReal (C * a ^ 2 * ((3 : ℝ) ^ k / 3 ^ n) ^ d) := by
    have hr : (0 : ℝ) < 3 ^ n := by positivity
    have hxn := center_mem_euclideanBall x hr
    exact (h M γ cstar hM k _ _ (isDomain_oneShellBall x hr) (isDomain_oneShellBall x hr)
      subset_rfl x hxn _ hr subset_rfl).2.2
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * a ^ 2 * ((3 : ℝ) ^ k / 3 ^ n) ^ d))
      atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (3 : ℝ) ^ k)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num))).pow d
    rw [zero_pow (NeZero.ne d)] at h
    have h2 := ENNReal.tendsto_ofReal (h.const_mul (C * a ^ 2))
    rwa [mul_zero, ENNReal.ofReal_zero] at h2
  have hlim : ∀ᵐ ω ∂M.P.toMeasure, liminf (fun n ↦ F n ω) atTop =
      ENNReal.ofReal (Matrix.trace (oneShellStationary x (ω k)) ^ 2) := by
    filter_upwards [ae_tendsto_oneShellStationary M γ cstar hM k x] with ω hω
    refine (ENNReal.tendsto_ofReal ?_).liminf_eq
    exact (((continuous_id.matrix_trace).tendsto _).comp hω).pow 2
  have h0 : ∫⁻ ω : ℤ → ShellField d,
      ENNReal.ofReal (Matrix.trace (oneShellStationary x (ω k)) ^ 2) ∂M.P.toMeasure = 0 := by
    rw [← lintegral_congr_ae hlim]
    refine le_antisymm ((lintegral_liminf_le hFm).trans ?_) zero_le
    exact (liminf_le_liminf (.of_forall hF)).trans ht.liminf_eq.le
  have hm : Measurable fun ω : ℤ → ShellField d ↦
      Matrix.trace (oneShellStationary x (ω k)) :=
    Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_oneShellStationary_apply x i i).comp (ShellField.measurable_shellCoordinate k)
  filter_upwards [(lintegral_eq_zero_iff (hm.pow_const 2).ennreal_ofReal).1 h0] with ω hω
  have h : Matrix.trace (oneShellStationary x (ω k)) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

end AnomalousScaling.Fresh
