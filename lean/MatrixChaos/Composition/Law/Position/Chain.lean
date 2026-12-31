module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Driver.Euler
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MatrixChaos.Common.RandomPoint.ConditionalLaw
import MatrixChaos.Common.RandomPoint.Freezing
import MatrixChaos.Composition.Driver.Measurable
import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Exact Gaussian laws of Euler compositions

If the increments `V_{u'}(y) - V_u(y)` of a flow driver have, at every fixed point, the Gaussian
law `𝒩(0, κ(u, u') Id)`, then the Euler composition over a grid is, at a fixed starting point,
the sum of independent Gaussian displacements (freezing at the adapted random point), so
`flowEuler V b π ω y - y` has the law `𝒩(0, Σ b² κ Id)` exactly.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {r Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}

/-- The positions of the Euler scheme along the times `τ 0, τ 1, …`, started at `y`. -/
@[expose] noncomputable def eulerPos (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 → ℝ≥0 → ℝ) (τ : ℕ → ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => y
  | k + 1 => eulerPos V b τ y ω k + b (τ k) (τ (k + 1)) • (V (τ (k + 1)) ω (eulerPos V b τ y ω k) -
      V (τ k) ω (eulerPos V b τ y ω k))

theorem flowEuler_map_range_apply (τ : ℕ → ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) (ω : Ω)
    (N : ℕ) : flowEuler V b ((List.range (N + 1)).map τ) ω y = eulerPos V b τ y ω N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hlast : ((List.range (N + 1)).map τ).getLast? = some (τ N) := by
      rw [List.getLast?_map, List.getLast?_range]
      rfl
    rw [List.range_succ (n := N + 1), List.map_append, List.map_singleton, flowEuler_concat hlast,
      Function.comp_apply, ih]
    rfl

variable {τ : ℕ → ℝ≥0} {y : EuclideanSpace ℝ (Fin d)}

/-- The positions are adapted: step `k` is measurable for the past `𝓕 (τ k)`. -/
theorem measurable_eulerPos (h : IsFlowDriver P 𝓕 r Λ V) (hτ : Monotone τ) (hr : r ≤ τ 0)
    (hΛ : ∀ k, τ k ≤ Λ) (k : ℕ) : Measurable[𝓕 (τ k)] fun ω => eulerPos V b τ y ω k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let _ : MeasurableSpace Ω := 𝓕 (τ (k + 1))
    have hk : r ≤ τ k := hr.trans (hτ (Nat.zero_le k))
    have hk' : τ k ≤ τ (k + 1) := hτ (Nat.le_succ k)
    have hΦ := measurable_flowEuler (V := V) (b := b) (π := [τ k, τ (k + 1)])
      (fun u ω => (h.smooth u ω).continuous) (fun p hp y => by
        obtain rfl : p = (τ k, τ (k + 1)) := by simpa using hp
        exact h.measurable_increment ⟨hk, hk'⟩ ⟨hk.trans hk', le_rfl⟩ (hΛ _) y)
    have hY : Measurable fun ω => eulerPos V b τ y ω k := ih.mono (h.mono _ _ hk hk') le_rfl
    exact hΦ.comp (measurable_id.prodMk hY)

private theorem charFun_map_smul_stdGaussian (c : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    charFun ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z => c • z) t =
      Complex.exp (((-(c ^ 2 * ‖t‖ ^ 2 / 2) : ℝ) : ℂ)) := by
  rw [charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs]
  congr 1
  have : ((|c| : ℝ) : ℂ) ^ 2 = (c : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
  push_cast
  rw [mul_pow, this]
  ring

/-- The Euler scheme along `τ`, started at `y`, has displacement `𝒩(0, Σ_k b_k² κ_k Id)`. -/
private theorem hasLaw_eulerPos_sub [IsProbabilityMeasure P] (h : IsFlowDriver P 𝓕 r Λ V)
    (hτ : Monotone τ) (hr : r ≤ τ 0) (hΛ : ∀ k, τ k ≤ Λ) {κ : ℝ≥0 → ℝ≥0 → ℝ}
    (hκ0 : ∀ k, 0 ≤ κ (τ k) (τ (k + 1)))
    (hκ : ∀ u u' z, r ≤ u → u ≤ u' → u' ≤ Λ → HasLaw (fun ω => V u' ω z - V u ω z)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun w => Real.sqrt (κ u u') • w) P) (N : ℕ) :
    HasLaw (fun ω => eulerPos V b τ y ω N - y)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun w => Real.sqrt
        (∑ k ∈ Finset.range N, b (τ k) (τ (k + 1)) ^ 2 * κ (τ k) (τ (k + 1))) • w) P := by
  classical
  have hk0 (k : ℕ) : r ≤ τ k := hr.trans (hτ (Nat.zero_le k))
  let 𝒢 : Filtration ℕ mΩ := ⟨fun k => 𝓕 (τ k), fun i j hij => h.mono _ _ (hk0 i) (hτ hij),
    fun k => h.le _⟩
  let ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω => b (τ k) (τ (k + 1)) •
    (V (τ (k + 1)) ω (eulerPos V b τ y ω k) - V (τ k) ω (eulerPos V b τ y ω k))
  have hstep (k : ℕ) (ω : Ω) : eulerPos V b τ y ω (k + 1) = eulerPos V b τ y ω k + ξ k ω := rfl
  have hY (k : ℕ) : Measurable[𝒢 k] fun ω => eulerPos V b τ y ω k :=
    measurable_eulerPos h hτ hr hΛ k
  have hξ (k : ℕ) : Measurable[𝒢 (k + 1)] (ξ k) := by
    have : ξ k = fun ω => eulerPos V b τ y ω (k + 1) - eulerPos V b τ y ω k := by
      funext ω
      rw [hstep, add_sub_cancel_left]
    rw [this]
    exact (hY (k + 1)).sub ((hY k).mono (𝒢.mono (Nat.le_succ k)) le_rfl)
  let μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k => (stdGaussian _).map fun w =>
    (b (τ k) (τ (k + 1)) * Real.sqrt (κ (τ k) (τ (k + 1)))) • w
  have hLaw (k : ℕ) (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (H : Ω → ℝ) (hH : Measurable[𝒢 k] H)
      (hC : ∃ C : ℝ, ∀ ω, ‖H ω‖ ≤ C) :
      ∫ ω, H ω * f (ξ k ω) ∂P = (∫ ω, H ω ∂P) * ∫ z, f z ∂μ k := by
    obtain ⟨C, hC⟩ := hC
    have hk' : τ k ≤ τ (k + 1) := hτ (Nat.le_succ k)
    have hcont (ω : Ω) : Continuous fun z => V (τ (k + 1)) ω z - V (τ k) ω z :=
      ((h.smooth _ ω).continuous).sub (h.smooth _ ω).continuous
    have hmeas (z : EuclideanSpace ℝ (Fin d)) :
        Measurable fun ω => V (τ (k + 1)) ω z - V (τ k) ω z :=
      (h.measurable _ z).sub (h.measurable _ z)
    have hmξ : Measurable (ξ k) := (hξ k).mono (𝒢.le _) le_rfl
    have hint : Integrable (fun ω => H ω * f (ξ k ω)) P := by
      refine Integrable.of_bound ((hH.mono (𝒢.le k) le_rfl).aestronglyMeasurable.mul
        (f.continuous.measurable.comp hmξ).aestronglyMeasurable) (C * ‖f‖) (.of_forall fun ω => ?_)
      rw [norm_mul]
      exact mul_le_mul (hC ω) (f.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hC ω))
    have key := integral_mul_comp_randomPoint (P := P) (𝒢 := 𝓕 (τ k)) (h.le _)
      (A := fun ω z => V (τ (k + 1)) ω z - V (τ k) ω z) hcont hmeas
      (h.indep (τ k) (τ (k + 1)) (hk0 k) hk' (hΛ _)) (hY k) hH
      (h := fun _ w => f (b (τ k) (τ (k + 1)) • w)) (by fun_prop) hint
    have hinner (z : EuclideanSpace ℝ (Fin d)) : ∫ ω', f (b (τ k) (τ (k + 1)) •
        (V (τ (k + 1)) ω' z - V (τ k) ω' z)) ∂P = ∫ w, f w ∂μ k := by
      have hl := hκ (τ k) (τ (k + 1)) z (hk0 k) hk' (hΛ _)
      have hfm : Measurable fun w : EuclideanSpace ℝ (Fin d) => f (b (τ k) (τ (k + 1)) • w) := by
        fun_prop
      rw [← integral_map hl.aemeasurable hfm.aestronglyMeasurable, hl.map_eq,
        integral_map (by fun_prop) hfm.aestronglyMeasurable, integral_map (by fun_prop)
          f.continuous.measurable.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [smul_smul]
    simp only [integral_mul_const, hinner] at key
    exact key
  obtain ⟨hind, hmap⟩ := iIndepFun_of_condLaw_eq (𝒢 := 𝒢) (ξ := ξ) (μ := μ) hξ hLaw N
  have hsum (n : ℕ) (ω : Ω) :
      eulerPos V b τ y ω n - y = ∑ k ∈ Finset.range n, ξ k ω := by
    induction n with
    | zero => simp [eulerPos]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, hstep]; abel
  have hfun : (fun ω => eulerPos V b τ y ω N - y) = fun ω => ∑ i : Fin N, ξ i ω := by
    funext ω
    rw [hsum, Finset.sum_range fun k => ξ k ω]
  have hm (k : ℕ) : Measurable (ξ k) := (hξ k).mono (𝒢.le _) le_rfl
  have hmY : Measurable fun ω => eulerPos V b τ y ω N - y :=
    ((hY N).mono (𝒢.le N) le_rfl).sub measurable_const
  refine ⟨hmY.aemeasurable, ?_⟩
  rw [hfun]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [iIndepFun.charFun_map_fun_sum_eq_prod (X := fun i : Fin N => ξ i) (P := P)
    (fun i => (hm i).aemeasurable) hind]
  simp only [hmap, μ, Finset.prod_apply, charFun_map_smul_stdGaussian]
  rw [← Complex.exp_sum, ← Complex.ofReal_sum]
  congr 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hκ0 k)),
    Finset.sum_range fun k => b (τ k) (τ (k + 1)) ^ 2 * κ (τ k) (τ (k + 1)), Finset.sum_mul,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, Real.sq_sqrt (hκ0 k)]

/-- The grid `a = τ 0 ≤ τ 1 ≤ ⋯ ≤ τ N = c` of `[a, c]` in `N` steps, constant afterwards. -/
@[expose] noncomputable def gridPt (a c : ℝ≥0) (N k : ℕ) : ℝ≥0 :=
  a + ((min k N : ℕ) : ℝ≥0) * (c - a) / N

theorem gridPt_zero (a c : ℝ≥0) (N : ℕ) : gridPt a c N 0 = a := by simp [gridPt]

theorem gridPt_self {a c : ℝ≥0} (hac : a ≤ c) {N : ℕ} (hN : 0 < N) : gridPt a c N N = c := by
  rw [gridPt, min_self, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN.ne'), add_tsub_cancel_of_le hac]

theorem monotone_gridPt (a c : ℝ≥0) (N : ℕ) : Monotone (gridPt a c N) := by
  intro i j hij
  unfold gridPt
  gcongr

theorem gridPt_le {a c : ℝ≥0} (hac : a ≤ c) {N : ℕ} (hN : 0 < N) (k : ℕ) : gridPt a c N k ≤ c := by
  have h1 : gridPt a c N (min k N) = gridPt a c N k := by
    simp only [gridPt, min_assoc, min_self]
  calc gridPt a c N k = gridPt a c N (min k N) := h1.symm
    _ ≤ gridPt a c N N := monotone_gridPt a c N (min_le_right _ _)
    _ = c := gridPt_self hac hN

theorem gridOn_eq_map_gridPt (a c : ℝ≥0) (N : ℕ) :
    gridOn a c N = (List.range (N + 1)).map (gridPt a c N) := by
  refine List.map_congr_left fun j hj => ?_
  rw [gridPt, min_eq_left (Nat.le_of_lt_succ (List.mem_range.1 hj))]

/-- Exact one-point law of the Euler composition of a flow driver on a uniform grid:
if `V_{u'}(z) - V_u(z)` is `𝒩(0, (F u' - F u) Id)` for every `z`, then the composition started at
`y` is displaced by `𝒩(0, β² (F c - F a) Id)`. -/
theorem IsFlowDriver.hasLaw_flowEuler_gridOn_sub [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 r Λ V) {β : ℝ} {F : ℝ≥0 → ℝ} (hF : MonotoneOn F (Icc r Λ))
    (hκ : ∀ u u' z, r ≤ u → u ≤ u' → u' ≤ Λ → HasLaw (fun ω => V u' ω z - V u ω z)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun w => Real.sqrt (F u' - F u) • w) P)
    {a c : ℝ≥0} (hra : r ≤ a) (hac : a ≤ c) (hcΛ : c ≤ Λ) {N : ℕ} (hN : 0 < N)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω => flowEuler V (fun _ _ => β) (gridOn a c N) ω y - y)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun w =>
        Real.sqrt (β ^ 2 * (F c - F a)) • w) P := by
  have hτ := monotone_gridPt a c N
  have hτc := gridPt_le hac hN
  have hτa (k : ℕ) : a ≤ gridPt a c N k := (gridPt_zero a c N).symm.le.trans (hτ (Nat.zero_le k))
  have hmem (k : ℕ) : gridPt a c N k ∈ Icc r Λ := ⟨hra.trans (hτa k), (hτc k).trans hcΛ⟩
  have hv := hasLaw_eulerPos_sub (b := fun _ _ => β) (y := y) h hτ (hra.trans (gridPt_zero a c N).ge)
    (fun k => (hmem k).2) (κ := fun u u' => F u' - F u)
    (fun k => sub_nonneg.2 (hF (hmem k) (hmem (k + 1)) (hτ (Nat.le_succ k)))) (fun u u' z => hκ u u' z) N
  have e : (fun ω => flowEuler V (fun _ _ => β) (gridOn a c N) ω y - y) =
      fun ω => eulerPos V (fun _ _ => β) (gridPt a c N) y ω N - y := by
    funext ω
    rw [gridOn_eq_map_gridPt, flowEuler_map_range_apply]
  rw [e]
  simpa only [← Finset.mul_sum, Finset.sum_range_sub (fun k => F (gridPt a c N k)),
    gridPt_self hac hN, gridPt_zero] using hv

end MatrixChaos
