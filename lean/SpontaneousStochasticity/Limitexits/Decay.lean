module

public import SpontaneousStochasticity.Limitexits.Exits
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Large-scale bounds for distant starts

The grid estimate controls the probability of reaching a fixed cube from a
distant annulus. Its right-hand side becomes uniformly small for bounded times.
-/

public section

namespace SpontaneousStochasticity.Limitexits

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
  (triadicGridPoint triadicGridPoint_mem_triadicLattice norm_sub_triadicGridPoint_lt
    norm_triadicGridPoint_le)
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight
open scoped ENNReal NNReal Topology

private theorem distantGridCube {d : ℕ} (m : ℤ) (hm : 0 ≤ m) (x : Vec d)
    (hx₁ : (3 : ℝ) ^ (m + 1) / 2 ≤ ‖x‖) (hx₂ : ‖x‖ < (3 : ℝ) ^ (m + 2) / 2) :
    ∃ z ∈ limitExitGrid d m 3, x ∈ closure (openCube z ((3 : ℝ) ^ (m - 1))) ∧
      Disjoint (openCube 0 ((3 : ℝ) ^ m)) (closure (openCube z ((3 : ℝ) ^ m))) := by
  let s : ℝ := (3 : ℝ) ^ (m - 2)
  let z := triadicGridPoint s x
  have hs : 0 < s := by dsimp [s]; positivity
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hprev : (3 : ℝ) ^ (m - 1) = s * 3 := by
    change _ = (3 : ℝ) ^ (m - 2) * 3
    rw [← zpow_add_one₀ h3, show m - 2 + 1 = m - 1 by omega]
  have hscale : (3 : ℝ) ^ m = s * 9 := by
    change _ = (3 : ℝ) ^ (m - 2) * 9
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ h3,
      show m - 2 + 2 = m by omega]
  have hlarge : (3 : ℝ) ^ (m + 1) = s * 27 := by
    rw [zpow_add_one₀ h3, hscale]
    ring
  have hdist : dist x z < s := by
    rw [dist_eq_norm]
    exact norm_sub_triadicGridPoint_lt hs x
  refine ⟨z, ⟨triadicGridPoint_mem_triadicLattice s x, ?_⟩, ?_, ?_⟩
  · rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right]
    have hm' : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
    have hpow : (3 : ℝ) ^ (m + 2) ≤ (3 : ℝ) ^ ((3 : ℤ) + m.natAbs) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (norm_triadicGridPoint_le hs x).trans_lt
      (hx₂.trans_le (div_le_div_of_nonneg_right hpow (by norm_num)))
  · apply subset_closure
    rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, hprev]
    linarith only [hdist, hs]
  · rw [Set.disjoint_left]
    intro w hw hw'
    rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball] at hw
    rw [Classical.closure_openCube_eq_supClosedBall _ (by positivity),
      Metric.mem_closedBall] at hw'
    have htriangle := dist_triangle4 x z w (0 : Vec d)
    rw [dist_zero_right, dist_comm z w] at htriangle
    rw [hscale] at hw hw'
    rw [hlarge] at hx₁
    linarith only [htriangle, hw, hw', hdist, hx₁, hs]

/-- At each sufficiently large positive grid scale, the closed-cube departure
bound controls arrival in any fixed smaller cube, uniformly over the annulus. -/
theorem measure_arrival_le_of_grid_exit
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaEx k A) (neg : Bool)
    (L : Vec d → PathLaw d)
    (hL : isSelectedPathLaw hd hg
      (if neg then Gauge.negateOmegaReg j else j) L) :
    ∃ m₃ : ℕ+, ∀ (m : {m : ℤ // m ≠ 0}), (m₃.val : ℤ) ≤ m.1 →
      ∀ M : ℤ, M ≤ m.1 → ∀ x : Vec d,
        (3 : ℝ) ^ (m.1 + 1) / 2 ≤ ‖x‖ → ‖x‖ < (3 : ℝ) ^ (m.1 + 2) / 2 →
        ∀ T t : ℝ≥0, 0 < t → t ≤ T →
          (L x).toMeasure {w : ContinuousPath (Vec d) | w t ∈ openCube 0 ((3 : ℝ) ^ M)} ≤
            ENNReal.ofReal (Real.exp (tightnessDiscount gamma
              (limitGridInnerScale m.1 (k m)) * (T : ℝ) - c * (3 : ℝ) ^ (k m))) := by
  obtain ⟨m₃, hm₃⟩ := limitExits hd hg P c hc hc1 A hA k hk j hj neg L hL 3
  refine ⟨m₃, ?_⟩
  intro m hm M hM x hx₁ hx₂ T t ht htT
  have hm₀ : 0 ≤ m.1 := (Int.natCast_nonneg m₃.val).trans hm
  obtain ⟨z, hz, hx, hdisj⟩ := distantGridCube m.1 hm₀ x hx₁ hx₂
  have hnat : m₃.val ≤ m.1.natAbs := by
    exact_mod_cast (Int.natAbs_of_nonneg hm₀).symm ▸ hm
  have hsub : openCube (0 : Vec d) ((3 : ℝ) ^ M) ⊆ openCube 0 ((3 : ℝ) ^ m.1) := by
    rw [Classical.openCube_eq_supBall _ (by positivity),
      Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hM) (by norm_num))
  calc
    _ ≤ (L x).toMeasure {w : ContinuousPath (Vec d) |
        ∃ u : ℝ≥0, u ≤ t ∧ w u ∉ closure (openCube z ((3 : ℝ) ^ m.1))} :=
      measure_mono fun w hw => ⟨t, le_rfl, fun hw' => Set.disjoint_left.mp hdisj (hsub hw) hw'⟩
    _ ≤ _ := (hm₃ m hnat z hz x hx t ht).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT)
        (Real.rpow_nonneg (by norm_num) _)) _)))

/-- The bound tends to zero on the positive scales from
the two bounds on the selected gap. -/
theorem eventually_limitExitBound_lt {d : ℕ} (hd : 2 ≤ d)
    {gamma c C : ℝ} (hg : gamma ≤ (1 : ℝ) / 32) (hc : 0 < c)
    (T : ℝ≥0) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ,
      (8 * d * m : ℝ) / c ≤ (3 : ℝ) ^ k → (3 : ℝ) ^ k ≤ C * m →
      Real.exp (tightnessDiscount gamma (limitGridInnerScale m k) * (T : ℝ) -
        c * (3 : ℝ) ^ k) < eps := by
  have hgrowth : Tendsto (fun m : ℕ => C * ((m : ℝ) / (3 : ℝ) ^ m)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)).const_mul C
  have hd' : (0 : ℝ) < 8 * d := mul_pos (by norm_num) (by exact_mod_cast (show 0 < d by omega))
  have hdecay : Tendsto (fun m : ℕ => Real.exp ((T : ℝ) - (8 * d : ℝ) * m)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop.const_mul_atTop hd'))
      ((T : ℝ) - b)] with m hm
    exact sub_le_comm.mp hm
  filter_upwards [hgrowth.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)),
    hdecay.eventually (eventually_lt_nhds heps)] with m hsmall hdec k hlo hhi
  have hpow : (3 : ℝ) ^ k < (3 : ℝ) ^ m := by
    apply hhi.trans_lt
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hsmall
    exact hsmall
  have hkm : k < m := lt_of_not_ge fun h => (not_lt_of_ge
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h)) hpow
  have hrate : tightnessDiscount gamma (limitGridInnerScale m k) ≤ 1 := by
    unfold tightnessDiscount limitGridInnerScale
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have hmk : (1 : ℝ) ≤ ((m : ℤ) - (k : ℤ) : ℤ) := by
      exact_mod_cast (show (1 : ℤ) ≤ (m : ℤ) - (k : ℤ) by omega)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hg]) (sub_nonneg.mpr hmk)
  have hlo' := (div_le_iff₀ hc).mp hlo
  apply lt_of_le_of_lt (Real.exp_le_exp.mpr _) hdec
  have hT := mul_le_mul_of_nonneg_right hrate T.coe_nonneg
  rw [one_mul] at hT
  linarith only [hT, hlo']

/-- The probability of reaching a fixed cube at any positive time bounded
by `T` vanishes uniformly at distant starts. The hypothesis is `e.limit.km`. -/
theorem measure_arrival_small_at_distant_starts_cond (h_km : limitKmStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaEx k A) (neg : Bool)
    (L : Vec d → PathLaw d)
    (hL : isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L)
    (M : ℤ) (T : ℝ≥0) (eps : ℝ) (heps : 0 < eps) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Vec d, r ≤ ‖x‖ → ∀ t : ℝ≥0, 0 < t → t ≤ T →
      (L x).toMeasure {w : ContinuousPath (Vec d) | w t ∈ openCube 0 ((3 : ℝ) ^ M)} <
        ENNReal.ofReal eps := by
  obtain ⟨C, _, hC⟩ := h_km d hd c hc hc1
  have hprob (m n : ℤ) (hmn : (d : ℤ) + 3 ≤ m - n)
      (z : Vec d) (hz : z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2))) :=
    And.intro (hA m n hmn z hz).1 (hA m n hmn z hz).2.1
  obtain ⟨m₃, harrival⟩ := measure_arrival_le_of_grid_exit hd hg P c hc hc1 A hA k hk j hj neg L hL
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_limitExitBound_lt (C := C) hd hg.2 hc T heps)
  let m₀ : ℤ := max (max (m₃.val : ℤ) N) M
  have hm₃ : (m₃.val : ℤ) ≤ m₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hN₀ : (N : ℤ) ≤ m₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hM : M ≤ m₀ := le_max_right _ _
  refine ⟨(3 : ℝ) ^ (m₀ + 1) / 2, by positivity, ?_⟩
  intro x hx t ht htT
  have hxpos : 0 < ‖x‖ * 2 := by
    have hr : 0 < (3 : ℝ) ^ (m₀ + 1) / 2 := by positivity
    linarith only [hx, hr]
  obtain ⟨n, hn₁, hn₂⟩ := exists_mem_Ico_zpow hxpos (by norm_num : (1 : ℝ) < 3)
  have hmn : m₀ + 1 ≤ n := by
    by_contra! h
    have hpow : (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ (m₀ + 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge ((div_le_iff₀ (by norm_num)).mp hx)) (hn₂.trans_le hpow)
  have hm : 0 < n - 1 := by
    have hpos : (0 : ℤ) < m₃.val := by exact_mod_cast m₃.pos
    omega
  let m : {m : ℤ // m ≠ 0} := ⟨n - 1, hm.ne'⟩
  have hb₁ : (3 : ℝ) ^ (m.1 + 1) / 2 ≤ ‖x‖ := by
    rw [show m.1 + 1 = n by dsimp [m]; omega]
    exact (div_le_iff₀ (by norm_num)).mpr hn₁
  have hb₂ : ‖x‖ < (3 : ℝ) ^ (m.1 + 2) / 2 := by
    rw [show m.1 + 2 = n + 1 by dsimp [m]; omega]
    exact (lt_div_iff₀ (by norm_num)).mpr hn₂
  have hm₀' : m₀ ≤ m.1 := by change m₀ ≤ n - 1; omega
  have hmnat : (m.1.natAbs : ℤ) = m.1 := Int.natAbs_of_nonneg hm.le
  have hNN : N ≤ m.1.natAbs := by exact_mod_cast hmnat.symm ▸ hN₀.trans hm₀'
  obtain ⟨hlo, hhi, _⟩ := hC P A hprob m.1 m.2 (k m) (hk m)
  have hsmall := hN _ hNN (k m) hlo hhi
  rw [hmnat] at hsmall
  exact (harrival m (hm₃.trans hm₀') M (hM.trans hm₀') x hb₁ hb₂ T t ht htT).trans_lt
    (ENNReal.ofReal_lt_ofReal_iff heps |>.2 hsmall)

end SpontaneousStochasticity.Limitexits
