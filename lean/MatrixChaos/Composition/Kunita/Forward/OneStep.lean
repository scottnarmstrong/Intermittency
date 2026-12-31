module

public import MatrixChaos.Composition.Kunita.Forward.Partition
public import MatrixChaos.Composition.Instance.Driver
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Forward.Limit
import MatrixChaos.Composition.L2.Refinement
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The one-step error of the Euler scheme along the flow

For an `IsCompFlow` `φ` and a step `[u, u']` of length `δ` inside `[0, T]`, the flow differs from the
Euler step at the left coefficient `√g u` by
`E ‖φ_{u,u'}(y) - y + √g(u) (W_{u'}(y) - W_u(y))‖² ≤ C (δ + η²) δ`, uniformly in `y`, where `η` bounds
the oscillation of `√g` at scale `δ`. This is the block error of the refinement recursion
(`flowDriver_exists_block_le`: coarse step against the fine steps of the Euler scheme on `[u, u']`),
passed to the limit of the fine partitions (`sections/07-pf-composition.tex:3`; third clause of Proposition
3.3(i)).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- The second moment as the square of the `L²` norm. -/
theorem lintegral_enorm_sq_eq_eLpNorm_sq {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = eLpNorm f 2 P ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num


/-- The Euler positions along the `N`-step grid of `[u, u']`, as a sequence indexed by `ℕ` (stopped at
the last grid point). -/
theorem exists_kunita_stoppedEuler {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 → ℝ≥0 → ℝ} {u u' : ℝ≥0} (huu' : u ≤ u') {N : ℕ} (hN : 0 < N)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃ (τ : ℕ → ℝ≥0) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)), Monotone τ ∧ τ 0 = u ∧ τ N = u' ∧
      (∀ n, τ n ≤ u') ∧ (∀ i ≤ N, τ i = kunitaGrid u u' N i) ∧ (∀ ω, Y 0 ω = y) ∧
      (∀ ω, Y N ω = flowEuler V b (kunitaPartition u u' N N) ω y) ∧
      ∀ n ω, Y (n + 1) ω = flowStep V b (τ n) (τ (n + 1)) ω (Y n ω) := by
  refine ⟨fun n => kunitaGrid u u' N (min n N),
    fun n ω => flowEuler V b (kunitaPartition u u' N (min n N)) ω y,
    fun i j hij => kunitaGrid_mono (min_le_min_right _ hij), by simp [kunitaGrid], ?_,
    fun n => kunitaGrid_le huu' (min_le_right _ _), fun i hi => by simp [Nat.min_eq_left hi],
    fun ω => by simp [flowEuler_kunitaPartition_zero], fun ω => by simp, fun n ω => ?_⟩
  · simp only [min_self, kunitaGrid]
    have hN' : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [mul_div_cancel_left₀ _ hN', add_tsub_cancel_of_le huu']
  · rcases lt_or_ge n N with hn | hn
    · simp only [Nat.min_eq_left hn.le, Nat.min_eq_left (Nat.succ_le_of_lt hn)]
      exact congrFun (flowEuler_kunitaPartition_succ ω) y
    · have h1 : min (n + 1) N = N := Nat.min_eq_right (by omega)
      have h2 : min n N = N := Nat.min_eq_right hn
      simp [flowStep, h1, h2]

/-- The block error of the Euler scheme on `[u, u']`, in `L²`. -/
private theorem kunita_block_bound (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) {T : ℝ≥0} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u u' : ℝ≥0}, u ≤ u' → u' ≤ T → ∀ {η : ℝ},
      (∀ a ≤ T, ∀ b ≤ T, dist a b ≤ ((u' - u : ℝ≥0) : ℝ) → |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η) →
      ∀ (N : ℕ) (y : EuclideanSpace ℝ (Fin d)), 0 < N →
      eLpNorm (fun ω => flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
          (kunitaPartition u u' N N) ω y - y +
        Real.sqrt (g u) • (W u' ω y - W u ω y)) 2 P ≤
        ENNReal.ofReal (Real.sqrt (C * (((u' - u : ℝ≥0) : ℝ) + η ^ 2) * ((u' - u : ℝ≥0) : ℝ))) := by
  have h := hW.isFlowDriver_forward hd hQ 0 T
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  obtain ⟨C, hC0, hC⟩ := flowDriver_exists_block_le h (b := fun u _ => Real.sqrt (g u)) hB0
    (fun a a' _ ha' => by simpa using hB a ⟨zero_le, ha'.trans' (by assumption)⟩) (q := 2) le_rfl
  refine ⟨C, hC0, fun {u u'} huu' hu' {η} hη N y hN => ?_⟩
  obtain ⟨τ, Y, hτm, hτ0, hτN, hτle, hτg, hY0, hYN, hrec⟩ := exists_kunita_stoppedEuler
    (V := fun u ω y => -W u ω y) (b := fun u _ => Real.sqrt (g u)) huu' hN y
  have hosc : ∀ i, 0 ≤ i → i < N → |(fun u (_ : ℝ≥0) => Real.sqrt (g u)) (τ i) (τ (i + 1)) -
      (fun u (_ : ℝ≥0) => Real.sqrt (g u)) (τ 0) (τ N)| ≤ η := fun i _ hi => by
    have hi' : i ≤ N := hi.le
    simp only [hτg i hi', hτ0]
    refine hη _ ((kunitaGrid_le huu' hi').trans hu') u (huu'.trans hu') ?_
    have := kunitaGrid_le huu' hi'
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (le_kunitaGrid i)))]
    rw [NNReal.coe_sub huu']
    exact sub_le_sub_right (NNReal.coe_le_coe.2 this) _
  obtain ⟨hmem, -, hR⟩ := hC τ Y hτm (hτ0 ▸ zero_le) (fun n => (hτle n).trans hu')
    (by rw [show Y 0 = fun _ => y from funext hY0]; exact measurable_const) hrec 0 N (Nat.zero_le _) η
    (le_trans (abs_nonneg _) (hη 0 zero_le 0 zero_le (by simp))) hosc
  set δ : ℝ := ((u' - u : ℝ≥0) : ℝ) with hδ
  have hΔ : (τ N : ℝ) - τ 0 = δ := by
    rw [hτN, hτ0, hδ, NNReal.coe_sub huu']
  have he : (fun ω => flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
      (kunitaPartition u u' N N) ω y - y + Real.sqrt (g u) • (W u' ω y - W u ω y)) = fun ω =>
      Y N ω - Y 0 ω - Real.sqrt (g (τ 0)) • (-W (τ N) ω (Y 0 ω) - -W (τ 0) ω (Y 0 ω)) := by
    funext ω
    rw [hYN ω, hY0 ω, hτN, hτ0]
    module
  rw [he]
  simp only [hΔ, Nat.cast_ofNat, div_self (two_ne_zero' ℝ), Real.rpow_one] at hR hmem
  have hsq := lintegral_enorm_sq_eq_eLpNorm_sq hmem.aestronglyMeasurable
  have hint := hmem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hle : eLpNorm (fun ω => Y N ω - Y 0 ω - Real.sqrt (g (τ 0)) •
        (-W (τ N) ω (Y 0 ω) - -W (τ 0) ω (Y 0 ω))) 2 P ^ 2 ≤ ENNReal.ofReal (C * (δ + η ^ 2) * δ) := by
    rw [← hsq]
    have e : ∀ ω, ENNReal.ofReal (‖(Y N ω - Y 0 ω - Real.sqrt (g (τ 0)) •
        (-W (τ N) ω (Y 0 ω) - -W (τ 0) ω (Y 0 ω)))‖ ^ 2) = ‖Y N ω - Y 0 ω - Real.sqrt (g (τ 0)) •
        (-W (τ N) ω (Y 0 ω) - -W (τ 0) ω (Y 0 ω))‖ₑ ^ 2 := fun ω => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [← e]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by positivity)]
    exact ENNReal.ofReal_le_ofReal hR
  have hM : 0 ≤ C * (δ + η ^ 2) * δ := by positivity
  refine (ENNReal.pow_le_pow_left_iff (two_ne_zero)).1 (hle.trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hM]

/-- **The one-step error of the Euler scheme along the flow.** -/
theorem compFlow_exists_step_sq_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u u' : ℝ≥0}, u ≤ u' → u' ≤ T → ∀ {η : ℝ},
      (∀ a ≤ T, ∀ b ≤ T, dist a b ≤ ((u' - u : ℝ≥0) : ℝ) → |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η) →
      ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖φ u u' ω y - y + Real.sqrt (g u) • (W u' ω y - W u ω y)‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (C * (((u' - u : ℝ≥0) : ℝ) + η ^ 2) * ((u' - u : ℝ≥0) : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := kunita_block_bound hd hQ hW hg (T := T)
  refine ⟨C, hC0, fun {u u'} huu' hu' {η} hη y => ?_⟩
  set δ : ℝ := ((u' - u : ℝ≥0) : ℝ) with hδ
  set ρ : Ω → EuclideanSpace ℝ (Fin d) := fun ω =>
    φ u u' ω y - y + Real.sqrt (g u) • (W u' ω y - W u ω y) with hρ
  have hmeasρ : Measurable ρ :=
    ((hφ.measurable u u' y).sub_const y).add
      (((hW.measurable u' y).fun_sub (hW.measurable u y)).fun_const_smul _)
  have hlim := tendsto_flowEuler_forward_of_dyadic hd hQ hW hg huu' y
    (hφ.tendsto_euler u u' huu' y).2 atTop (fun n => gridOn u u' (n + 1))
    (.of_forall fun n => isFlowPartition_gridOn huu' n.succ_pos)
    (tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) u u')
  have hbd : eLpNorm ρ 2 P ≤ ENNReal.ofReal (Real.sqrt (C * (δ + η ^ 2) * δ)) := by
    have hlim' := (tendsto_const_nhds
      (x := ENNReal.ofReal (Real.sqrt (C * (δ + η ^ 2) * δ)))).add hlim
    rw [add_zero] at hlim'
    refine ge_of_tendsto' hlim' fun n => ?_
    have hR := hC huu' hu' hη (n + 1) y n.succ_pos
    have e : ρ = (fun ω => flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
          (gridOn u u' (n + 1)) ω y - y + Real.sqrt (g u) • (W u' ω y - W u ω y)) +
        fun ω => φ u u' ω y - flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
          (gridOn u u' (n + 1)) ω y := by
      funext ω
      simp only [hρ, Pi.add_apply]
      abel
    rw [e]
    refine (eLpNorm_add_le (by norm_num)).trans
      (add_le_add hR (le_of_eq ?_))
    exact eLpNorm_sub_comm _ _ _ _
  have hsq := lintegral_enorm_sq_eq_eLpNorm_sq (P := P) hmeasρ.aestronglyMeasurable
  have hM : 0 ≤ C * (δ + η ^ 2) * δ := by
    have hδ0 : 0 ≤ δ := NNReal.coe_nonneg _
    exact mul_nonneg (mul_nonneg hC0 (add_nonneg hδ0 (sq_nonneg η))) hδ0
  calc ∫⁻ ω, ‖ρ ω‖ₑ ^ 2 ∂P = eLpNorm ρ 2 P ^ 2 := hsq
    _ ≤ ENNReal.ofReal (Real.sqrt (C * (δ + η ^ 2) * δ)) ^ 2 := by gcongr
    _ = ENNReal.ofReal (C * (δ + η ^ 2) * δ) := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hM]

end MatrixChaos
