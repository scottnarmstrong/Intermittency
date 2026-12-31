module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.PathMoments.Oscillation.Moments
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import LagrangianIntermittency.PathMoments.Parameters.Threshold
import LagrangianIntermittency.PathMoments.Upper.Split
import LagrangianIntermittency.Peclet.Upper.Cover
import LagrangianIntermittency.Process.Martingale.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Proof.Recurrence.Observations

/-! # The upper bound of §12: `(e.mp.upper)`

`sections/09-path.tex:108-143`. For a unit slope `ξ`,
`3^{-np} S^{L,*}_p(m,n;ξ) ≤ (C √p)^p exp (A_d(p) H + (C/h) A_d(p) B_R(H))`: the path is decomposed
according to the smallest cube `y + □_l` which it has not left before `τ_n`
(`ljupB_pathMaxIncrement_le_sum`), the exit probabilities are those of Proposition 4.5
(`exit_estimate`, `(e.mp.exitsplit)`), the oscillations of `u` are bounded by `(e.mp.oscmoments)`
(`ljupA_oscMoments`), and the terms are summed by Minkowski's inequality. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- `P[ℬ_l]^{1/(2ph)} ≤ C_B e^{-c_ex T/p}`, `T = 9^{l-1-n}` (`sections/09-path.tex:137`). -/
private theorem ljupB_tail {Cex cex D h p T : ℝ} (hCex : 1 ≤ Cex) (hcex : 0 < cex) (hD : 0 < D)
    (hh : 1 ≤ h) (hp : 2 ≤ p) (hiv : 2 * cex * Cex * D * h ≤ 1) (hT : 0 ≤ T) {b : ℝ≥0∞}
    (hb1 : b ≤ 1) (hb : 3 ≤ T / Cex → b ≤ ENNReal.ofReal (2 * Real.exp (-(T / Cex / D)))) :
    b ^ (1 / (2 * p * h)) ≤ ENNReal.ofReal
      (max 2 (Real.exp (3 * cex * Cex / 2)) * Real.exp (-(cex * T / p))) := by
  have hp0 : 0 < p := by linarith
  have hh0 : 0 < h := by linarith
  have hCex0 : 0 < Cex := by linarith
  set s : ℝ := 1 / (2 * p * h) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]; nlinarith
  by_cases h3 : 3 ≤ T / Cex
  · refine (ENNReal.rpow_le_rpow (hb h3) hs0.le).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le,
      Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (le_trans zero_le_two (le_max_left _ _)))
    · refine le_trans ?_ (le_max_left _ _)
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hs1
    · rw [neg_mul, neg_le_neg_iff, hs, div_div, mul_one_div, div_div,
        div_le_div_iff₀ hp0 (by positivity)]
      calc cex * T * (Cex * D * (2 * p * h))
          = 2 * cex * Cex * D * h * (T * p) := by ring
        _ ≤ 1 * (T * p) := mul_le_mul_of_nonneg_right hiv (by positivity)
        _ = T * p := one_mul _
  · refine (ENNReal.rpow_le_one hb1 hs0.le).trans (ENNReal.one_le_ofReal.2 ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    rw [not_le, div_lt_iff₀ hCex0] at h3
    have : cex * T / p ≤ 3 * cex * Cex / 2 := by
      rw [div_le_div_iff₀ hp0 two_pos]
      nlinarith [mul_le_mul_of_nonneg_left h3.le hcex.le,
        mul_le_mul_of_nonneg_left hp (show 0 ≤ 3 * cex * Cex by positivity)]
    linarith

/-- The decomposition at a fixed sample and starting point: Minkowski under `𝖯^x`. -/
private theorem ljupB_path (μ : Measure (ContinuousPath (Vec d))) {U : Set (Vec d)}
    {u : Vec d → ℝ} {t : ℝ≥0} {p : ℝ} (hp : 1 ≤ p) (V : ℕ → Set (Vec d)) (hV : ∀ k, IsOpen (V k))
    (g e : ℕ → ℝ≥0∞) {N : ℕ} (hN : 1 ≤ N) (hVU : ∀ k, 1 ≤ k → k < N → V k ⊆ U)
    (hosc : ∀ k, 1 ≤ k → k < N → ∀ x ∈ V k, ∀ x' ∈ V k, ENNReal.ofReal |u x - u x'| ≤ g k)
    (htop : ∀ s w, ENNReal.ofReal |pathIncrement U u s w| ≤ g N)
    (he : ∀ k ∈ Finset.Icc 1 N,
      μ {w | k = 1 ∨ ContinuousPath.exitTime (V (k - 1)) w ≤ t} ^ (1 / p) ≤ e k) :
    ∫⁻ w, pathMaxIncrement U u t w ^ p ∂μ ≤ (∑ k ∈ Finset.Icc 1 N, g k * e k) ^ p := by
  have hp0 : 0 < p := by linarith
  set E : ℕ → Set (ContinuousPath (Vec d)) :=
    fun k ↦ {w | k = 1 ∨ ContinuousPath.exitTime (V (k - 1)) w ≤ t} with hEdef
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦
    (MeasurableSet.const (k = 1)).union
      (measurableSet_le (ContinuousPath.measurable_exitTime _ (hV _)) measurable_const)
  rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div]
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun w ↦ ENNReal.rpow_le_rpow
    (ljupB_pathMaxIncrement_le_sum V g hN hVU hosc (fun s ↦ htop s w)) hp0.le)
    (by positivity)).trans ?_
  refine (ljupB_Lp_sum_le μ hp _ (fun k ↦ (E k).indicator fun _ ↦ g k) fun k _ ↦
    (measurable_const.indicator (hE k)).aemeasurable).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hpow : (fun w ↦ (E k).indicator (fun _ ↦ g k) w ^ p) = (E k).indicator fun _ ↦ g k ^ p := by
    funext w
    by_cases hw : w ∈ E k <;> simp [hw, hp0]
  rw [hpow, lintegral_indicator_const (hE k),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  exact mul_le_mul_right (he k hk) _

/-- The `L^p` norm of one term `g (a + 1_B)` of the decomposition. -/
private theorem ljupB_term {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    {p s : ℝ} (hp : 1 ≤ p) {g : α → ℝ≥0∞} (hg : Measurable g) {K a b : ℝ≥0∞} {B : Set α}
    (hB : MeasurableSet B) (hmom : ∀ B : Set α, (∫⁻ q in B, g q ^ p ∂ρ) ^ (1 / p) ≤ K * ρ B ^ s)
    (hb : ρ B ^ s ≤ b) :
    (∫⁻ q, (g q * (a + B.indicator 1 q)) ^ p ∂ρ) ^ (1 / p) ≤ K * (a + b) := by
  have hp0 : 0 < p := by linarith
  have hsplit : (fun q ↦ g q * (a + B.indicator 1 q)) =
      (fun q ↦ a * g q) + B.indicator g := by
    funext q
    by_cases hq : q ∈ B <;> simp [hq, mul_add, mul_comm]
  have h1 : (∫⁻ q, (a * g q) ^ p ∂ρ) ^ (1 / p) ≤ K * a := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul _ (hg.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_comm K]
    refine mul_le_mul_right ?_ _
    simpa using hmom Set.univ
  have h2 : (∫⁻ q, B.indicator g q ^ p ∂ρ) ^ (1 / p) ≤ K * b := by
    have hpow : (fun q ↦ B.indicator g q ^ p) = B.indicator fun q ↦ g q ^ p := by
      funext q
      by_cases hq : q ∈ B <;> simp [hq, hp0]
    rw [hpow, lintegral_indicator hB]
    exact (hmom B).trans (mul_le_mul_right hb _)
  simp_rw [fun q ↦ congrFun hsplit q]
  rw [mul_add]
  exact (ENNReal.lintegral_Lp_add_le (hg.const_mul a).aemeasurable (hg.indicator hB).aemeasurable
    hp).trans (add_le_add h1 h2)

/-- `⨍_{□_k} 𝔼^x[G] dx` is at most the average of the bounds on the cells of scale `n`. -/
private theorem ljupB_startAverage_le [NeZero d] {n k : ℤ} (hk : n ≤ k)
    [Fintype (cellIndex d n k)] (L : Vec d → PathLaw d) (G : ContinuousPath (Vec d) → ℝ≥0∞)
    (c : cellIndex d n k → ℝ≥0∞)
    (h : ∀ y : cellIndex d n k, ∀ x ∈ cube (latticePt n y.1) n, ∫⁻ w, G w ∂(L x).toMeasure ≤ c y) :
    startAverage L (cube 0 k) G ≤ (Fintype.card (cellIndex d n k) : ℝ≥0∞)⁻¹ * ∑ y, c y := by
  unfold startAverage
  rw [lipeu_avg_cube_eq hk (0 : Vec d)]
  refine mul_le_mul_right (Finset.sum_le_sum fun y _ ↦ ?_) _
  have hy : (0 : Vec d) + (3 : ℝ) ^ n • (fun i ↦ (y.1 i : ℝ)) = latticePt n y.1 := zero_add _
  rw [hy]
  refine (mul_le_mul_right (setLIntegral_mono measurable_const (h y)) _).trans ?_
  rw [setLIntegral_const, ← mul_assoc, mul_comm _ (c y), mul_assoc]
  exact mul_le_of_le_one_right zero_le (ENNReal.inv_mul_le_one _)

/-- **`(e.mp.exitsplit)`** (`sections/09-path.tex:132-137`) from the two parts of Proposition 4.5:
off a measurable event `ℬ_k` with `P[ℬ_k]^{1/(2ph)} ≤ C_B a_k`, `a_k = e^{-c_ex 9^k/p}`, the path
started in the cell `y + □_n` leaves `y + □_{n+k}` before `τ_n` with `𝖯^x`-probability at most
`a_k^p`. -/
private theorem ljupB_exitSplit (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    {Cex cex Ct Creg CA ε p h : ℝ} (hCex : 1 ≤ Cex) (hcex : 0 < cex) (hCt : 1 ≤ Ct)
    (hp : 2 ≤ p) (hh : 1 ≤ h) (hiv : 2 * cex * Cex * Ct * γ * |Real.log γ| ^ 6 * h ≤ 1)
    (m n : ℤ)
    (htail : ∀ (i : ℤ) (z : Vec d) (s : ℝ), 3 ≤ s →
      M.P.toMeasure {ω | s < exitThreshold M Creg CA ε i z ω} ≤
        ENNReal.ofReal (2 * Real.exp (-(s / (Ct * γ * |Real.log γ| ^ 6)))))
    (hexit : ∀ i : ℤ, n ≤ i → ∀ z : Vec d, ∀ᵐ ω ∂M.P.toMeasure,
      ∀ ω' ∈ ({ω, ShellField.negateSequence ω} : Set (ℤ → ShellField d)),
      ∀ t : ℝ, 0 < t → t ≤ diffusiveTime M n →
        Cex * exitThreshold M Creg CA ε i z ω * t ≤ (3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n →
      ∀ x ∈ closure (cube z (i - 1)),
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
            {w | ContinuousPath.exitTime (cube z i) w ≤ ENNReal.ofReal t} ≤
          ENNReal.ofReal (Real.exp (-(cex * ((3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n / t))))) :
    ∃ T : ℕ → Set ((Fin d → ℤ) × (ℤ → ShellField d)), (∀ k, MeasurableSet (T k)) ∧
      (∀ k, ((uniformOn (cellIndex d n (m - 2))).prod M.P.toMeasure) (T k) ^ (1 / (2 * p * h)) ≤
        ENNReal.ofReal (max 2 (Real.exp (3 * cex * Cex / 2)) *
          Real.exp (-(cex * (9 : ℝ) ^ k / p)))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℕ, 2 ≤ k → ∀ y : Fin d → ℤ, ∀ x ∈ cube (latticePt n y) n,
        (y, ω) ∉ T k →
          (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
              {w | ContinuousPath.exitTime (cube (latticePt n y) (n + k)) w ≤
                ((diffusiveTime M n).toNNReal : ℝ≥0∞)} ^ (1 / p) ≤
            ENNReal.ofReal (Real.exp (-(cex * (9 : ℝ) ^ k / p))) := by
  have hp0 : 0 < p := by linarith
  set P := M.P.toMeasure with hP
  set ρ := (uniformOn (cellIndex d n (m - 2))).prod P with hρ
  have : IsProbabilityMeasure (uniformOn (cellIndex d n (m - 2))) :=
    isProbabilityMeasure_uniformOn (finite_cellIndex d n (m - 2))
      ⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩
  set S : ℕ → Set ((Fin d → ℤ) × (ℤ → ShellField d)) := fun k ↦
    {q | (9 : ℝ) ^ k < Cex * exitThreshold M Creg CA ε (n + k) (latticePt n q.1) q.2} with hS
  have hlog : Real.log γ ≠ 0 := (Real.log_neg hγ.1 (by linarith [hγ.2])).ne
  have hD0 : 0 < Ct * γ * |Real.log γ| ^ 6 :=
    mul_pos (mul_pos (by linarith) hγ.1) (pow_pos (abs_pos.2 hlog) _)
  refine ⟨fun k ↦ toMeasurable ρ (S k), fun k ↦ measurableSet_toMeasurable _ _, fun k ↦ ?_, ?_⟩
  · rw [measure_toMeasurable]
    refine ljupB_tail hCex hcex hD0 hh hp (le_of_eq_of_le (by ring) hiv) (by positivity)
      prob_le_one fun h3 ↦ ljupA_cellLaw_le n (m - 2) P (S k) fun z _ ↦ ?_
    have hset : {ω | (z, ω) ∈ S k} =
        {ω | (9 : ℝ) ^ k / Cex < exitThreshold M Creg CA ε (n + k) (latticePt n z) ω} := by
      ext ω
      exact (div_lt_iff₀' (show 0 < Cex by linarith)).symm
    rw [hset]
    exact htail (n + k) (latticePt n z) _ h3
  have h2 := ae_all_iff.2 fun k : ℕ ↦ ae_all_iff.2 fun z : Fin d → ℤ ↦
    hexit (n + k) (by omega) (latticePt n z)
  filter_upwards [h2] with ω h2 k hk y x hx hmem
  have hΞk : Cex * exitThreshold M Creg CA ε (n + k) (latticePt n y) ω ≤ (9 : ℝ) ^ k :=
    le_of_not_gt fun hlt ↦ hmem (subset_toMeasurable ρ (S k) hlt)
  have hτ : 0 < diffusiveTime M n :=
    div_pos (by positivity) (Annealed.sigmaBar M n).2
  have h9 : (3 : ℝ) ^ (2 * (n + (k : ℤ) - n)) = (9 : ℝ) ^ k := by
    rw [add_sub_cancel_left, zpow_mul, zpow_natCast]
    norm_num
  have hxk : x ∈ closure (cube (latticePt n y) (n + k - 1)) :=
    subset_closure (compare_cube_mono _ (by omega) hx)
  have hex := h2 k y ω (Set.mem_insert _ _) (diffusiveTime M n) hτ le_rfl
    (by rw [h9]; exact mul_le_mul_of_nonneg_right hΞk hτ.le) x hxk
  rw [h9, mul_div_cancel_right₀ _ hτ.ne'] at hex
  refine (ENNReal.rpow_le_rpow hex (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
  congr 2
  ring

/-- **The decomposition and Minkowski** (`sections/09-path.tex:128-141`). Let `g_k` (`k < N`) bound
the oscillation of `u_m[ξ]` on `y + □_{n+1+k}`, `g_N` bound `|𝖬|`, and let `K_k ρ(·)^s` bound the
`L^p` norms of `g_k` on events. If off `T_k` the path leaves `y + □_{n+k}` before `τ_n` with
probability at most `a_k^p`, and `ρ(T_k)^s ≤ b_k`, then
`S^{L,*}_p ≤ (K_1 + ∑_{2 ≤ k ≤ N} K_k (a_k + b_k))^p`. -/
private theorem ljupB_minkowski [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (ξ : Vec d) {m n : ℤ} {p s : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N)
    (hNm : n + N + 2 ≤ m)
    (g : ℕ → (Fin d → ℤ) × (ℤ → ShellField d) → ℝ≥0∞) (hgm : ∀ k ∈ Finset.Icc 1 N, Measurable (g k))
    (T : ℕ → Set ((Fin d → ℤ) × (ℤ → ShellField d))) (hT : ∀ k, MeasurableSet (T k))
    (K a b : ℕ → ℝ≥0∞)
    (hmom : ∀ k ∈ Finset.Icc 1 N, ∀ S : Set ((Fin d → ℤ) × (ℤ → ShellField d)),
      (∫⁻ q in S, g k q ^ p ∂((uniformOn (cellIndex d n (m - 2))).prod M.P.toMeasure)) ^ (1 / p) ≤
        K k * ((uniformOn (cellIndex d n (m - 2))).prod M.P.toMeasure) S ^ s)
    (hb : ∀ k, ((uniformOn (cellIndex d n (m - 2))).prod M.P.toMeasure) (T k) ^ s ≤ b k)
    (hosc : ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℕ, 1 ≤ k → k < N → ∀ y ∈ cellIndex d n (m - 2),
      ∀ x ∈ cube (latticePt n y) (n + 1 + k), ∀ x' ∈ cube (latticePt n y) (n + 1 + k),
        ENNReal.ofReal |continuousSolution M m ξ ω x - continuousSolution M m ξ ω x'| ≤ g k (y, ω))
    (htop : ∀ y ω t w, ENNReal.ofReal
      |pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w| ≤ g N (y, ω))
    (hexit : ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℕ, 2 ≤ k → ∀ y : Fin d → ℤ, ∀ x ∈ cube (latticePt n y) n,
      (y, ω) ∉ T k → (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
          {w | ContinuousPath.exitTime (cube (latticePt n y) (n + k)) w ≤
            ((diffusiveTime M n).toNNReal : ℝ≥0∞)} ^ (1 / p) ≤ a k) :
    lagMaxStructureFn M hd hγ p m n ξ ≤
      (K 1 + ∑ k ∈ Finset.Icc 2 N, K k * (a k + b k)) ^ p := by
  have hp0 : 0 < p := by linarith
  set P := M.P.toMeasure with hP
  set ρ := (uniformOn (cellIndex d n (m - 2))).prod P with hρ
  have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
  have : IsProbabilityMeasure (uniformOn (cellIndex d n (m - 2))) :=
    isProbabilityMeasure_uniformOn (finite_cellIndex d n (m - 2))
      ⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩
  set e : ℕ → (Fin d → ℤ) × (ℤ → ShellField d) → ℝ≥0∞ := fun k q ↦
    if k = 1 then 1 else a k + (T k).indicator 1 q with he
  set G : ℕ → (Fin d → ℤ) × (ℤ → ShellField d) → ℝ≥0∞ := fun k q ↦ g k q * e k q with hG
  have hGm : ∀ k ∈ Finset.Icc 1 N, Measurable (G k) := fun k hk ↦ by
    refine (hgm k hk).mul ?_
    simp only [he]
    split_ifs
    · exact measurable_const
    · exact measurable_const.add (measurable_const.indicator (hT k))
  have hae : ∀ᵐ ω ∂P, quenchedLagMaxStructureFn M hd hγ p m n ξ ω ≤
      (Fintype.card (cellIndex d n (m - 2)) : ℝ≥0∞)⁻¹ *
        ∑ y : cellIndex d n (m - 2), (∑ k ∈ Finset.Icc 1 N, G k (y.1, ω)) ^ p := by
    filter_upwards [hosc, hexit] with ω h1 h2
    refine ljupB_startAverage_le (show n ≤ m - 2 by omega) _ _ _ fun y x hx ↦ ?_
    refine ljupB_path _ hp (fun k ↦ cube (latticePt n y.1) (n + 1 + k))
      (fun k ↦ (cube_isDomain _ _).1) (fun k ↦ g k (y.1, ω)) (fun k ↦ e k (y.1, ω)) hN
      (fun k _ hkN ↦ liosc_cube_subset (by omega) y.2)
      (fun k hk1 hkN z hz z' hz' ↦ h1 k hk1 hkN y.1 y.2 z hz z' hz')
      (fun t w ↦ htop y.1 ω t w) fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.1 hk).1
    simp only [he]
    split_ifs with h
    · exact ENNReal.rpow_le_one prob_le_one (by positivity)
    by_cases hmem : (y.1, ω) ∈ T k
    · rw [Set.indicator_of_mem hmem]
      exact (ENNReal.rpow_le_one prob_le_one (by positivity)).trans le_add_self
    have hset : {w : ContinuousPath (Vec d) | k = 1 ∨
          ContinuousPath.exitTime (cube (latticePt n y.1) (n + 1 + ((k - 1 : ℕ) : ℤ))) w ≤
            ((diffusiveTime M n).toNNReal : ℝ≥0∞)} =
        {w | ContinuousPath.exitTime (cube (latticePt n y.1) (n + k)) w ≤
          ((diffusiveTime M n).toNNReal : ℝ≥0∞)} := by
      rw [show n + 1 + ((k - 1 : ℕ) : ℤ) = n + k by omega]
      simp only [h, false_or]
    rw [hset]
    exact (h2 k (by omega) y.1 x hx hmem).trans le_self_add
  have hint : lagMaxStructureFn M hd hγ p m n ξ ≤
      ∫⁻ q, (∑ k ∈ Finset.Icc 1 N, G k q) ^ p ∂ρ := by
    have hFm : Measurable fun q ↦ (∑ k ∈ Finset.Icc 1 N, G k q) ^ p :=
      (Finset.measurable_fun_sum _ hGm).pow_const p
    have hsec : ∀ y : cellIndex d n (m - 2),
        Measurable fun ω ↦ (∑ k ∈ Finset.Icc 1 N, G k (y.1, ω)) ^ p :=
      fun y ↦ hFm.comp measurable_prodMk_left
    refine (lintegral_mono_ae hae).trans (le_of_eq ?_)
    rw [hρ, ljupA_lintegral_cellLaw n (m - 2) P _ hFm,
      lintegral_const_mul _ (Finset.measurable_fun_sum _ fun y _ ↦ hsec y),
      lintegral_finsetSum _ fun y _ ↦ hsec y, Nat.card_eq_fintype_card,
      Finset.sum_subtype (finite_cellIndex d n (m - 2)).toFinset
        (fun z ↦ (finite_cellIndex d n (m - 2)).mem_toFinset)]
  refine hint.trans ?_
  rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div]
  refine (ljupB_Lp_sum_le ρ hp _ G fun k hk ↦ (hGm k hk).aemeasurable).trans ?_
  have h1N : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨le_rfl, hN⟩
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hN, Finset.sum_insert (by simp)]
  refine add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_)
  · have hG1 : G 1 = g 1 := by funext q; simp [hG, he]
    have := hmom 1 h1N Set.univ
    rw [setLIntegral_univ, measure_univ, ENNReal.one_rpow, mul_one] at this
    rwa [hG1]
  have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
  have hk' : k ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Icc.1 hk).2⟩
  have hGk : G k = fun q ↦ g k q * (a k + (T k).indicator 1 q) := by
    funext q; simp [hG, he, show k ≠ 1 by omega]
  rw [hGk]
  exact ljupB_term ρ hp (hgm k hk') (hT k) (hmom k hk') (hb k)

/-- **The summation** (`sections/09-path.tex:138-143`):
`K_1 + ∑_{2 ≤ k ≤ N} K_k (1 + C_B) a_k ≤ C 3^n U √p`. -/
private theorem ljupB_summation {cex p CO CB W U : ℝ} (hcex : 0 < cex) (hp : 2 ≤ p) (hCO : 0 ≤ CO)
    (hCB : 0 ≤ CB) (hW : 3 * CO ≤ W) (hU : 1 ≤ U) (n : ℤ) {N : ℕ} (K : ℕ → ℝ)
    (hK1 : K 1 ≤ 9 * CO * (3 : ℝ) ^ n * U)
    (hK : ∀ k ∈ Finset.Icc 2 N, K k ≤ (3 : ℝ) ^ n * U * (W * (3 : ℝ) ^ k)) :
    K 1 + ∑ k ∈ Finset.Icc 2 N, K k * (Real.exp (-(cex * (9 : ℝ) ^ k / p)) +
        CB * Real.exp (-(cex * (9 : ℝ) ^ k / p))) ≤
      (3 : ℝ) ^ n * ((9 * CO + (1 + CB) * W * (3 / 4 * Real.sqrt (Real.pi / cex))) *
        Real.sqrt p) * U := by
  have hp0 : 0 < p := by linarith
  have hsp : 1 ≤ Real.sqrt p := Real.one_le_sqrt.2 (by linarith)
  have hW0 : 0 ≤ W := by linarith
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hF : 0 ≤ (3 : ℝ) ^ n * U := mul_nonneg h3n.le (by linarith)
  have hs : ∑ k ∈ Finset.Icc 2 N, (3 : ℝ) ^ k * Real.exp (-(cex * (9 : ℝ) ^ k / p)) ≤
      3 / 4 * Real.sqrt (Real.pi / cex) * Real.sqrt p := by
    refine (ljupB_sum_three_pow_le hcex hp0 _).trans_eq ?_
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg Real.pi_pos.le hcex.le)]
    ring_nf
  have h2 : ∑ k ∈ Finset.Icc 2 N, K k * (Real.exp (-(cex * (9 : ℝ) ^ k / p)) +
        CB * Real.exp (-(cex * (9 : ℝ) ^ k / p))) ≤
      (3 : ℝ) ^ n * U * ((1 + CB) * W) *
        (3 / 4 * Real.sqrt (Real.pi / cex) * Real.sqrt p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs
      (mul_nonneg hF (mul_nonneg (by linarith) hW0)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    refine (mul_le_mul_of_nonneg_right (hK k hk)
      (add_nonneg (Real.exp_pos _).le (mul_nonneg hCB (Real.exp_pos _).le))).trans_eq ?_
    ring
  have h1 : K 1 ≤ (3 : ℝ) ^ n * U * (9 * CO) * Real.sqrt p := by
    refine hK1.trans (le_trans (le_of_eq (by ring)) (le_mul_of_one_le_right
      (mul_nonneg hF (by linarith)) hsp))
  refine (add_le_add h1 h2).trans_eq ?_
  ring

/-- **`(e.mp.upper)`** (`sections/09-path.tex:108-143`). For `d`, `c*`, `κ` there are `c♯ ∈ (0, ½]`
and `C ≥ 1` such that, for every ceiling `R`, there is `γ_R` with: for every `γ ≤ γ_R`, every law of
Definition 2.1, every unit `ξ`, `m ≥ n + 2` with `ϱ_{n+2} ≤ R` and `p ∈ [2, c♯ (γh)^{-1/2}]`,
`3^{-np} S^{L,*}_p(m,n;ξ) ≤ (C√p)^p e^{A_d(p)H + (C/h) A_d(p) B_R(H)}`. -/
theorem ljupB_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 / 2 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * lagMaxStructureFn M hd hγ p m n ξ ≤
        ENNReal.ofReal ((C * Real.sqrt p) ^ p *
          Real.exp (growthExponent d p * height M.nu γ cstar m n +
            C / blockLength κ γ * growthExponent d p *
              heightError R (height M.nu γ cstar m n))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨kb, -, hA⟩ := ljupA_oscMoments d hd
  obtain ⟨cx, γx, Cx, Hx, Creg, CO, hcx, -, hγx, -, hCx, -, hCreg, hCO, hosc⟩ :=
    hA cstar hcstar κ hκ
  obtain ⟨Cex, cex, hCex, hcex, -, hE⟩ := exit_estimate d hd
  obtain ⟨Ct, ε₀, γ₁, Creg', CA, hCt, -, -, hγ₁, -, hexitE⟩ := hE cstar hcstar
  obtain ⟨hc0, hc2, -, hccx⟩ := ljmpar_csharp_bounds (ccr := 1) one_pos hcx
  set csharp := ljmpar_csharp 1 cx
  set CB : ℝ := max 2 (Real.exp (3 * cex * Cex / 2)) with hCBdef
  set Wl : ℝ := 3 * CO + Real.sqrt d * (3 : ℝ) ^ (kb + 4) with hWl
  set D : ℝ := 9 * CO + (1 + CB) * Wl * (3 / 4 * Real.sqrt (Real.pi / cex)) with hDdef
  set C : ℝ := max (2 + 2 * Cx) (max D (Real.sqrt d * (3 : ℝ) ^ (kb + 6))) with hCdef
  have hCx' : 2 + 2 * Cx ≤ C := le_max_left _ _
  have hDC : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hSC : Real.sqrt d * (3 : ℝ) ^ (kb + 6) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC1 : 1 ≤ C := le_trans (by linarith) hCx'
  have hC0 : 0 < C := by linarith
  refine ⟨csharp, C, hc0, hc2, hC1, fun R ↦ ?_⟩
  obtain ⟨γR, hγR, hγR32, hthr⟩ := ljmpar_exists_threshold hκ.1 hc0 (lt_min hγx hγ₁)
    (show 0 < Creg by linarith) one_pos 0 0 Hx 0 Ct cex Cex R
  refine ⟨γR, hγR, hγR32, fun γ hγ hγle M hM hrot ξ hξ n m hnm hρR p hp hpc ↦ ?_⟩
  obtain ⟨hγt, -, h4, -, hHxh, -, -, -, -, -, -, hpC, hiv⟩ := hthr γ hγ.1 hγle
  set h : ℝ := (blockLength κ γ : ℝ) with hh
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hh0 : 0 < h := by linarith
  obtain ⟨-, hH0, -, -, hHB, -⟩ := ljmpar_height_consequences (cstar := cstar) (γ := γ)
    (ν := M.nu) (h := h) (Crow := 0) (R := R) hcstar ⟨hγ.1, by linarith [hγ.2]⟩ M.nu_pos.le hnm
    hρR hh0 le_rfl (by linarith)
  set H := height M.nu γ cstar m n with hHdef
  set B := heightError R H
  set A := growthExponent d p with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; unfold growthExponent; positivity
  have hB0 : 0 ≤ B := hH0.trans hHB
  set U : ℝ := Real.exp (A / p * (H + (2 + 2 * Cx) / h * B)) with hU
  have hU1 : 1 ≤ U := Real.one_le_exp (mul_nonneg (by positivity)
    (add_nonneg hH0 (mul_nonneg (div_nonneg (by linarith) hh0.le) hB0)))
  have hsp : 1 ≤ Real.sqrt p := Real.one_le_sqrt.2 hp1
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  suffices hS : lagMaxStructureFn M hd hγ p m n ξ ≤
      ENNReal.ofReal ((3 : ℝ) ^ n * (C * Real.sqrt p) * U) ^ p by
    refine (mul_le_mul_right hS _).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow h3n.le (by positivity), ← Real.rpow_intCast 3 n,
      ← Real.rpow_mul zero_le_three, ← mul_assoc, ← mul_assoc, ← Real.rpow_add three_pos,
      show -(n : ℝ) * p + n * p = 0 by ring, Real.rpow_zero, one_mul, hU, ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by positivity))
    have e : A / p * (H + (2 + 2 * Cx) / h * B) * p = A * H + (2 + 2 * Cx) / h * A * B := by
      field_simp
    rw [e]
    gcongr
  by_cases hsmall : m < n + kb + 6
  · -- few scales: `|𝖬| ≤ √d 3^m`
    have hMp : Real.sqrt d * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ n * (C * Real.sqrt p) * U := by
      have h1 : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ n * (3 : ℝ) ^ (kb + 6) := by
        rw [← zpow_natCast (3 : ℝ) (kb + 6), ← zpow_add₀ three_ne_zero]
        exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      calc Real.sqrt d * (3 : ℝ) ^ m ≤ Real.sqrt d * ((3 : ℝ) ^ n * (3 : ℝ) ^ (kb + 6)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = (3 : ℝ) ^ n * (Real.sqrt d * (3 : ℝ) ^ (kb + 6) * 1) * 1 := by ring
        _ ≤ (3 : ℝ) ^ n * (C * Real.sqrt p) * U := by gcongr
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal ((3 : ℝ) ^ n * (C * Real.sqrt p) * U) ^ p)
      fun ω ↦ ?_).trans (by simp)
    have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
    have : Nonempty (cellIndex d n (m - 2)) :=
      ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
    refine (ljupB_startAverage_le (show n ≤ m - 2 by omega) _ _
      (fun _ ↦ ENNReal.ofReal ((3 : ℝ) ^ n * (C * Real.sqrt p) * U) ^ p) fun y x _ ↦ ?_).trans ?_
    · refine (lintegral_mono fun w ↦ ENNReal.rpow_le_rpow (iSup₂_le fun s _ ↦
        ENNReal.ofReal_le_ofReal ((Process.ljmartA_abs_pathIncrement_le M m hξ ω s w).trans hMp))
        hp0.le).trans (by simp)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_of_le_one_left zero_le (ENNReal.inv_mul_le_one _)
  -- the decomposition over the scales `l = n + 1 + k`, `1 ≤ k ≤ N`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = m - kb - 4 - n :=
    ⟨(m - kb - 4 - n).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hN2 : 2 ≤ N := by omega
  have h4Z : 4 ≤ blockLength κ γ := by rw [hh] at h4; exact_mod_cast h4
  have hpcx : p ≤ cx / 2 * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right hccx (Real.rpow_nonneg (mul_nonneg hγ.1.le hh0.le) _))
  have hpC' : 2 * p * h * (4 * Creg * γ * Real.log 3) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpc zero_le_two) hh0.le) ?_) hpC
    have := hγ.1
    positivity
  have hρ0 : 0 ≤ molecularRatio M.nu γ cstar (n + 2) := by
    have := hcstar.1
    have := hγ.1
    have := M.nu_pos
    unfold molecularRatio
    positivity
  have hosck : ∀ k : ℕ, 1 ≤ k → k < N → ∃ O : (Fin d → ℤ) × (ℤ → ShellField d) → ℝ,
      Measurable O ∧ (∀ q, 0 ≤ O q) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ z ∈ cellIndex d n (m - 2),
        ∀ x ∈ cube (latticePt n z) (n + 1 + k), ∀ x' ∈ cube (latticePt n z) (n + 1 + k),
          |continuousSolution M m ξ ω x - continuousSolution M m ξ ω x'| ≤ O (z, ω)) ∧
      ∀ S : Set ((Fin d → ℤ) × (ℤ → ShellField d)),
        (∫⁻ q in S, ENNReal.ofReal (O q) ^ p
            ∂((uniformOn (cellIndex d n (m - 2))).prod M.P.toMeasure)) ^ (1 / p) ≤
          ENNReal.ofReal (CO * (3 : ℝ) ^ (n + 1 + (k : ℤ)) * U) *
            ((uniformOn (cellIndex d n (m - 2))).prod M.P.toMeasure) S ^ (1 / (2 * p * h)) := by
    intro k hk1 hkN
    obtain ⟨O, hOm, hO0, hOosc, hOmom⟩ := hosc R (hρ0.trans hρR) γ hγ.1
      (hγt.trans (min_le_left _ _)) h4Z hHxh M hM hrot ξ hξ n m (by omega) hρR (n + 1 + k)
      (by omega) (by omega)
    refine ⟨O, hOm, hO0, hOosc, fun S ↦ ?_⟩
    have := hOmom p hp hpcx hpC' S
    simpa only [ENNReal.ofReal_rpow_of_nonneg (hO0 _) hp0.le] using this
  choose! O hOm hO0 hOosc hOmom using hosck
  set g : ℕ → (Fin d → ℤ) × (ℤ → ShellField d) → ℝ≥0∞ := fun k q ↦
    if k < N then ENNReal.ofReal (O k q) else ENNReal.ofReal (Real.sqrt d * (3 : ℝ) ^ m) with hg
  set K : ℕ → ℝ := fun k ↦
    if k < N then CO * (3 : ℝ) ^ (n + 1 + (k : ℤ)) * U else Real.sqrt d * (3 : ℝ) ^ m with hKdef
  have hgm : ∀ k ∈ Finset.Icc 1 N, Measurable (g k) := fun k hk ↦ by
    by_cases hkN : k < N
    · simp only [hg, ite_eq_left hkN]
      exact (hOm k (Finset.mem_Icc.1 hk).1 hkN).ennreal_ofReal
    · simp only [hg, ite_eq_right hkN]
      exact measurable_const
  have : IsProbabilityMeasure (uniformOn (cellIndex d n (m - 2))) :=
    isProbabilityMeasure_uniformOn (finite_cellIndex d n (m - 2))
      ⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩
  have hgmom : ∀ k ∈ Finset.Icc 1 N, ∀ S : Set ((Fin d → ℤ) × (ℤ → ShellField d)),
      (∫⁻ q in S, g k q ^ p ∂((uniformOn (cellIndex d n (m - 2))).prod M.P.toMeasure)) ^ (1 / p) ≤
        ENNReal.ofReal (K k) *
          ((uniformOn (cellIndex d n (m - 2))).prod M.P.toMeasure) S ^ (1 / (2 * p * h)) := by
    intro k hk S
    by_cases hkN : k < N
    · simp only [hg, hKdef, ite_eq_left hkN]
      exact hOmom k (Finset.mem_Icc.1 hk).1 hkN S
    · simp only [hg, hKdef, ite_eq_right hkN]
      rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      refine mul_le_mul_right (ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one ?_) _
      exact one_div_le_one_div_of_le hp0 (by nlinarith)
  obtain ⟨htail, hexit⟩ := hexitE γ hγ (hγt.trans (min_le_right _ _)) M hM hrot
  obtain ⟨T, hT, hTb, hTexit⟩ := ljupB_exitSplit hd hγ M hCex hcex hCt hp (by linarith) hiv m n
    (fun i z s hs ↦ (htail i z).2.2.2.1 s hs) (fun i hi z ↦ hexit m n hnm i hi z)
  have hosc' : ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℕ, 1 ≤ k → k < N → ∀ y ∈ cellIndex d n (m - 2),
      ∀ x ∈ cube (latticePt n y) (n + 1 + k), ∀ x' ∈ cube (latticePt n y) (n + 1 + k),
        ENNReal.ofReal |continuousSolution M m ξ ω x - continuousSolution M m ξ ω x'| ≤
          g k (y, ω) := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : 1 ≤ k ∧ k < N
    · refine (hOosc k hk.1 hk.2).mono fun ω hω _ _ y hy x hx x' hx' ↦ ?_
      simp only [hg, ite_eq_left hk.2]
      exact ENNReal.ofReal_le_ofReal (hω y hy x hx x' hx')
    · exact ae_of_all _ fun ω h1 h2 ↦ absurd ⟨h1, h2⟩ hk
  refine (ljupB_minkowski hd hγ M ξ hp1 (show 1 ≤ N by omega) (by omega) g hgm T hT
    (fun k ↦ ENNReal.ofReal (K k)) _ _ hgmom hTb hosc' (fun y ω t w ↦ ?_) hTexit).trans
    (ENNReal.rpow_le_rpow ?_ hp0.le)
  · simp only [hg, ite_eq_right (lt_irrefl N)]
    exact ENNReal.ofReal_le_ofReal (Process.ljmartA_abs_pathIncrement_le M m hξ ω t w)
  have hK0 : ∀ k, 0 ≤ K k := fun k ↦ by
    simp only [hKdef]
    split_ifs
    · exact mul_nonneg (mul_nonneg hCO.le (by positivity)) (by linarith)
    · positivity
  have h3k : ∀ k : ℕ, (3 : ℝ) ^ (n + 1 + (k : ℤ)) = (3 : ℝ) ^ n * 3 * (3 : ℝ) ^ k := fun k ↦ by
    rw [zpow_add₀ three_ne_zero, zpow_add_one₀ three_ne_zero, zpow_natCast]
  have hK1 : K 1 ≤ 9 * CO * (3 : ℝ) ^ n * U := by
    simp only [hKdef, ite_eq_left (show 1 < N by omega), h3k]
    exact le_of_eq (by ring)
  have hKk : ∀ k ∈ Finset.Icc 2 N, K k ≤ (3 : ℝ) ^ n * U * (Wl * (3 : ℝ) ^ k) := by
    intro k hk
    have hkN := (Finset.mem_Icc.1 hk).2
    by_cases hkN' : k < N
    · simp only [hKdef, ite_eq_left hkN', h3k, hWl]
      have : 0 ≤ (3 : ℝ) ^ n * U * (Real.sqrt d * (3 : ℝ) ^ (kb + 4) * (3 : ℝ) ^ k) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      linear_combination this
    · have hm : (3 : ℝ) ^ m = (3 : ℝ) ^ n * (3 : ℝ) ^ (kb + 4) * (3 : ℝ) ^ k := by
        rw [← zpow_natCast (3 : ℝ) (kb + 4), ← zpow_natCast (3 : ℝ) k,
          ← zpow_add₀ three_ne_zero, ← zpow_add₀ three_ne_zero]
        congr 1
        push_cast
        omega
      simp only [hKdef, ite_eq_right hkN']
      calc Real.sqrt d * (3 : ℝ) ^ m
          = (3 : ℝ) ^ n * 1 * (Real.sqrt d * (3 : ℝ) ^ (kb + 4) * (3 : ℝ) ^ k) := by
            rw [hm]; ring
        _ ≤ (3 : ℝ) ^ n * U * (Wl * (3 : ℝ) ^ k) := by
            gcongr
            rw [hWl]; linarith
  have hCB0 : 0 ≤ CB := le_trans zero_le_two (le_max_left _ _)
  have ha : ∀ k : ℕ, 0 ≤ Real.exp (-(cex * (9 : ℝ) ^ k / p)) := fun k ↦ (Real.exp_pos _).le
  have hterm : ∀ k ∈ Finset.Icc 2 N, ENNReal.ofReal (K k) *
        (ENNReal.ofReal (Real.exp (-(cex * (9 : ℝ) ^ k / p))) +
          ENNReal.ofReal (CB * Real.exp (-(cex * (9 : ℝ) ^ k / p)))) =
      ENNReal.ofReal (K k * (Real.exp (-(cex * (9 : ℝ) ^ k / p)) +
        CB * Real.exp (-(cex * (9 : ℝ) ^ k / p)))) := fun k _ ↦ by
    rw [← ENNReal.ofReal_add (ha k) (mul_nonneg hCB0 (ha k)), ← ENNReal.ofReal_mul (hK0 k)]
  have hnn : ∀ k ∈ Finset.Icc 2 N, 0 ≤ K k * (Real.exp (-(cex * (9 : ℝ) ^ k / p)) +
      CB * Real.exp (-(cex * (9 : ℝ) ^ k / p))) := fun k _ ↦
    mul_nonneg (hK0 k) (add_nonneg (ha k) (mul_nonneg hCB0 (ha k)))
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hnn,
    ← ENNReal.ofReal_add (hK0 1) (Finset.sum_nonneg hnn)]
  refine ENNReal.ofReal_le_ofReal ((ljupB_summation hcex hp hCO.le hCB0
    (show 3 * CO ≤ Wl from le_add_of_nonneg_right (by positivity)) hU1 n K hK1 hKk).trans ?_)
  rw [← hDdef]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hDC (Real.sqrt_nonneg _)) h3n.le) (by linarith)

end LagrangianIntermittency.PathMoments
