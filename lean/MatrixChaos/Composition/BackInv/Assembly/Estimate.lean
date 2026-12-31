module

public import MatrixChaos.Composition.BackInv.Assembly.Bounds
import MatrixChaos.Common.CondRecursion.ReverseMart
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Backward.Partition
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.BackInv.Dep.Bridge
import Mathlib.Probability.Moments.Variance

/-! # `E ‖φ^N(ψ^N y) - y‖ ≤ C (1 + ‖y‖^q) ((t - s)/N)^{1/2}`

The telescoping identity splits `φ^N(ψ^N y) - y = ∑_j [Φ_{j+1}(Z_{j+1} + e_j) - Φ_{j+1}(Z_{j+1})]`
into the Taylor remainders `R_j`, the reverse-martingale differences `D_j (e_j - E[e_j | 𝒢_{j+1}])`
(orthogonal in `L²`, `E‖∑‖² = ∑ E‖·‖² ≲ N δ²`) and the drift terms `D_j E[e_j | 𝒢_{j+1}]`
(`E ≲ N δ^{3/2}`).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {s t : ℝ≥0}

omit [MeasurableSpace Ω] in
private theorem compEulerFlow_comp_back_self (N : ℕ) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
    compEulerFlow W g s s N ω (compEulerBack W g s s N ω y) = y := by
  have h1 : ∀ j k, eulerFwdFrom W g s s N j ω k = id := by
    intro j k
    induction k with
    | zero => rfl
    | succ k ih => ext1 z; simp [eulerFwdFrom, ih, eulerFwdStep]
  have h2 : ∀ j k, eulerBwdFrom W g s s N ω j k = id := by
    intro j k
    induction k generalizing j with
    | zero => rfl
    | succ k ih => ext1 z; simp [eulerBwdFrom, ih, eulerBwdStep]
  rw [compEulerFlow_eq_eulerFwdFrom, compEulerBack_eq_eulerBwdFrom, h1, h2]
  rfl

omit [MeasurableSpace Ω] in
/-- The summand of the telescoping sum splits into the remainder, the martingale difference and
the drift term. -/
private theorem telescope_split (N : ℕ) (ω : Ω) (y : EuclideanSpace ℝ (Fin d))
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    compEulerFlow W g s t N ω (compEulerBack W g s t N ω y) - y =
      ∑ j ∈ Finset.range N, (bkR W g s t N j y ω + bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω) +
        bkD W g s t N j y ω (m j ω)) := by
  rw [compEulerFlow_comp_compEulerBack_sub]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : eulerFwdStep W g s t N j ω (eulerBwdStep W g s t N j ω (bkZ W g s t N j y ω)) =
      bkZ W g s t N j y ω + bkE W g s t N j y ω := by
    simp only [bkE, backInvStep, add_sub_cancel]
  rw [e]
  simp only [bkR, map_sub]
  abel


/-- `ω ↦ φ^N(Z ω)` is measurable for a random point `Z`. -/
theorem measurable_compEulerFlow_apply (hW : IsCompNoise P W Q) (N : ℕ)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable Z) :
    Measurable fun ω => compEulerFlow W g s t N ω (Z ω) := by
  have e : ∀ ω x, compEulerFlow W g s t N ω x = flowEuler (fun u ω y => -W u ω y)
      (fun a _ => Real.sqrt (g a)) (eulerGridFrom s t N 0 N) ω x := fun ω x => by
    rw [compEulerFlow_eq_eulerFwdFrom, eulerFwdFrom_eq_flowEuler]
  simp only [e]
  exact (measurable_flowEuler (m := mΩ) (fun u ω => (hW.smooth u ω).continuous.neg)
    (fun p _ y => (hW.measurable p.2 y).neg.sub (hW.measurable p.1 y).neg)).comp
    (measurable_id.prodMk hZ)

/-- `ω ↦ ψ^N(y)` is measurable. -/
theorem measurable_compEulerBack_apply (hW : IsCompNoise P W Q) (hst : s ≤ t) {N : ℕ} (hN : 0 < N)
    (y : EuclideanSpace ℝ (Fin d)) : Measurable fun ω => compEulerBack W g s t N ω y :=
  Measurable.mono (backFlow_measurable_euler hW hst hN y).1 (backFlow_compSigma_le hW s t) le_rfl

/-- **The telescoping estimate.** For every `N ≥ 1` and every point `y`,
`E ‖φ^N(ψ^N y) - y‖ ≤ C (1 + ‖y‖^{4(d+3)}) ((t - s)/N)^{1/2}`, where `φ^N = compEulerFlow`,
`ψ^N = compEulerBack` on the `N`-grid of `[s, t]` and `C` does not depend on `N` or `y`. -/
theorem exists_integral_norm_comp_back_sub_le [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hg : Continuous g) (hst : s ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ y : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖compEulerFlow W g s t N ω (compEulerBack W g s t N ω y) - y‖) P ∧
      ∫ ω, ‖compEulerFlow W g s t N ω (compEulerBack W g s t N ω y) - y‖ ∂P ≤
        C * (1 + ‖y‖ ^ (4 * (d + 3))) * (((t - s : ℝ≥0) : ℝ) / N) ^ ((1 : ℝ) / 2) := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact ⟨0, le_rfl, fun N _ y => by simp [compEulerFlow_comp_back_self]⟩
  obtain ⟨c, hc0, hc⟩ := exists_step_bounds hd hQ hW hg hlt
  set T : ℝ := ((t - s : ℝ≥0) : ℝ) with hT
  have hTpos : 0 < T := by simpa [hT] using tsub_pos_of_lt hlt
  set ρ : ℝ := T ^ ((1 : ℝ) / 2) with hρ
  refine ⟨c * T * ρ + (c * T + 1) + c * T, by positivity, fun N hN y => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set δ : ℝ := T / N with hδ
  have hδpos : 0 < δ := div_pos hTpos hNpos
  have hNδ : (N : ℝ) * δ = T := by rw [hδ]; field_simp
  have hδT : δ ≤ T := div_le_self hTpos.le (by exact_mod_cast hN)
  set a : ℝ := 1 + ‖y‖ ^ (4 * (d + 3)) with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith [pow_nonneg (norm_nonneg y) (4 * (d + 3))]
  set r : ℝ := δ ^ ((1 : ℝ) / 2) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrr : r * r = δ := by rw [hr, ← Real.rpow_add hδpos]; norm_num
  have hδ32 : δ ^ ((3 : ℝ) / 2) = δ * r := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hδpos, Real.rpow_one]
  have hrρ : r ≤ ρ := Real.rpow_le_rpow hδpos.le hδT (by norm_num)
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢 : ℕ → MeasurableSpace Ω,
      ∀ k, 𝒢 k = compSigma P W (s + (k : ℝ≥0) * (t - s) / N) t := ⟨_, fun _ => rfl⟩
  have h𝒢succ : ∀ j : ℕ, 𝒢 (j + 1) = compSigma P W (s + ((j : ℝ≥0) + 1) * (t - s) / N) t :=
    fun j => by rw [h𝒢, Nat.cast_succ]
  have h𝒢anti : Antitone 𝒢 := fun j k hjk => by
    rw [h𝒢, h𝒢]
    exact compSigma_anti_left (by gcongr)
  have h𝒢le : ∀ j, 𝒢 j ≤ mΩ := fun j => by rw [h𝒢]; exact backFlow_compSigma_le hW _ _
  have hb : ∀ j, j < N → _ := fun j hj => hc N j y hN hj
  let m : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j =>
    P[bkE W g s t N j y | compSigma P W (s + ((j : ℝ≥0) + 1) * (t - s) / N) t]
  have hS : MemLp (fun ω => ∑ j ∈ Finset.range N,
      bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)) 2 P :=
    by simpa only [Finset.sum_fn] using
      memLp_finsetSum' _ fun j hj => (hb j (Finset.mem_range.1 hj)).2.2.2.2.2.2.1
  have hmart := integral_norm_sum_sq_of_reverseMart (P := P) (𝓖 := 𝒢) h𝒢anti h𝒢le N
    (a := fun j => bkD W g s t N j y) (ξ := fun j ω => bkE W g s t N j y ω - m j ω)
    (fun j hj => by rw [h𝒢succ]; exact (hb j hj).1)
    (fun j hj => by rw [h𝒢]; exact (hb j hj).2.1)
    (fun j hj => (hb j hj).2.2.1.sub integrable_condExp)
    (fun j hj => (hb j hj).2.2.2.2.2.2.1)
    (fun j hj => by rw [h𝒢succ]; exact (hb j hj).2.2.2.1)
  -- the three parts
  have hRi : Integrable (fun ω => ∑ j ∈ Finset.range N, ‖bkR W g s t N j y ω‖) P :=
    integrable_finsetSum _ fun j hj => (hb j (Finset.mem_range.1 hj)).2.2.2.2.1.1
  have hMi : Integrable (fun ω => ∑ j ∈ Finset.range N, ‖bkD W g s t N j y ω (m j ω)‖) P :=
    integrable_finsetSum _ fun j hj => (hb j (Finset.mem_range.1 hj)).2.2.2.2.2.1.1
  have hXi : Integrable (fun ω => ‖∑ j ∈ Finset.range N,
      bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖) P :=
    (hS.integrable (by norm_num)).norm
  have hXsq : Integrable (fun ω => ‖∑ j ∈ Finset.range N,
      bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hS.aestronglyMeasurable).1 hS
  have hRX : Integrable (fun ω => ∑ j ∈ Finset.range N, ‖bkR W g s t N j y ω‖ +
      ‖∑ j ∈ Finset.range N, bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖) P := hRi.add hXi
  have hmaj : Integrable (fun ω => (∑ j ∈ Finset.range N, ‖bkR W g s t N j y ω‖ +
      ‖∑ j ∈ Finset.range N, bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖) +
      ∑ j ∈ Finset.range N, ‖bkD W g s t N j y ω (m j ω)‖) P := hRX.add hMi
  have hpt : ∀ ω, ‖compEulerFlow W g s t N ω (compEulerBack W g s t N ω y) - y‖ ≤
      (∑ j ∈ Finset.range N, ‖bkR W g s t N j y ω‖ + ‖∑ j ∈ Finset.range N,
        bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖) +
      ∑ j ∈ Finset.range N, ‖bkD W g s t N j y ω (m j ω)‖ := fun ω => by
    rw [telescope_split N ω y m, Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine (norm_add₃_le).trans ?_
    gcongr <;> exact norm_sum_le _ _
  have hmeas : Measurable fun ω =>
      ‖compEulerFlow W g s t N ω (compEulerBack W g s t N ω y) - y‖ :=
    ((measurable_compEulerFlow_apply hW N (measurable_compEulerBack_apply hW hlt.le hN y)).sub
      measurable_const).norm
  refine ⟨hmaj.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _) hmaj
    (ae_of_all _ hpt)).trans ?_
  rw [integral_add hRX hMi, integral_add hRi hXi, integral_finsetSum _ fun j hj =>
    (hb j (Finset.mem_range.1 hj)).2.2.2.2.1.1, integral_finsetSum _ fun j hj =>
    (hb j (Finset.mem_range.1 hj)).2.2.2.2.2.1.1]
  have hR : ∑ j ∈ Finset.range N, ∫ ω, ‖bkR W g s t N j y ω‖ ∂P ≤ N * (c * a * δ ^ 2) :=
    (Finset.sum_le_sum fun j hj => (hb j (Finset.mem_range.1 hj)).2.2.2.2.1.2).trans (by simp [ha, hδ])
  have hM : ∑ j ∈ Finset.range N, ∫ ω, ‖bkD W g s t N j y ω (m j ω)‖ ∂P ≤
      N * (c * a * δ ^ ((3 : ℝ) / 2)) :=
    (Finset.sum_le_sum fun j hj => (hb j (Finset.mem_range.1 hj)).2.2.2.2.2.1.2).trans (by simp [ha, hδ])
  have hX2 : ∫ ω, ‖∑ j ∈ Finset.range N, bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖ ^ 2 ∂P ≤
      N * (c * a * δ ^ 2) := by
    rw [hmart]
    exact (Finset.sum_le_sum fun j hj => (hb j (Finset.mem_range.1 hj)).2.2.2.2.2.2.2).trans
      (by simp [ha, hδ])
  have hX1 : ∫ ω, ‖∑ j ∈ Finset.range N,
      bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖ ∂P ≤ (c * T + 1) * a * r := by
    have hv := ProbabilityTheory.variance_nonneg
      (fun ω => ‖∑ j ∈ Finset.range N, bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖) P
    rw [ProbabilityTheory.variance_eq_sub hS.norm] at hv
    simp only [Pi.pow_apply] at hv
    have h1 : N * (c * a * δ ^ 2) = c * a * T * (r * r) := by
      rw [hrr]; calc (N : ℝ) * (c * a * δ ^ 2) = c * a * (N * δ) * δ := by ring
        _ = _ := by rw [hNδ]
    have hI0 : 0 ≤ ∫ ω, ‖∑ j ∈ Finset.range N,
        bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖ ∂P := integral_nonneg fun _ => norm_nonneg _
    have hB : 0 ≤ (c * T + 1) * a * r := by positivity
    refine (pow_le_pow_iff_left₀ hI0 hB two_ne_zero).1 ?_
    have hu : c * T * a ≤ ((c * T + 1) * a) ^ 2 := by
      have hcT := mul_nonneg hc0 hTpos.le
      nlinarith [mul_nonneg hcT (sub_nonneg.2 ha1), mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha1)]
    calc _ ≤ ∫ ω, ‖∑ j ∈ Finset.range N,
          bkD W g s t N j y ω (bkE W g s t N j y ω - m j ω)‖ ^ 2 ∂P := by linarith
      _ ≤ c * a * T * (r * r) := hX2.trans h1.le
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hu (mul_nonneg hr0 hr0)
        nlinarith [this, mul_nonneg hc0 hr0]
  have h3 : N * (c * a * δ ^ ((3 : ℝ) / 2)) = c * a * T * r := by
    rw [hδ32]; calc (N : ℝ) * (c * a * (δ * r)) = c * a * (N * δ) * r := by ring
      _ = _ := by rw [hNδ]
  have h1 : N * (c * a * δ ^ 2) = c * a * T * (r * r) := by
    rw [hrr]; calc (N : ℝ) * (c * a * δ ^ 2) = c * a * (N * δ) * δ := by ring
      _ = _ := by rw [hNδ]
  rw [h1] at hR
  rw [h3] at hM
  have hcaT : 0 ≤ c * a * T * r := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hrρ hcaT]

end MatrixChaos
