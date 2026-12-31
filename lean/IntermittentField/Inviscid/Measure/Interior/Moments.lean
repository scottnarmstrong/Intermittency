module

public import IntermittentField.Inviscid.Measure.Total
public import IntermittentField.Inviscid.Measure.Interior.Main
public import IntermittentField.Inviscid.Measure.Interior.Quad
import IntermittentField.Inviscid.Balance.LpLim.Main
import IntermittentField.Inviscid.PreA.EnergyMoments
import IntermittentField.Inviscid.Uniqueness.Variation
import IntermittentField.Inviscid.Uniqueness.Viscous
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Moments of the limit measure (Step 4 of Theorem 3.1(d), (e.inv.limit.moments), 07:274-279)

Every open `W ⊆ D` is the pointwise limit of test functions `0 ≤ χ_k ≤ 1` in `C_c^∞(W)` (`ivmeasC_exhaust`), and
`tr ∫ χ dMg^ν ≤ τ^ν(W)` for `0 ≤ χ ≤ 1_W` (`ivmeasC_trace_le`). `ivmeasA_moments`: if `‖τ^{ν_n}(U)‖_{L^p(ℙ)} ≤ ε`
for all `n` then `‖tr Mg(U ∩ D)‖_{L^p(ℙ)} ≤ ε`: test against `χ_k → 1_{U ∩ D}`, Fatou in `n` (`ivmeasA_interior`),
then Fatou in `k`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Metric Set Filter Topology Function Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

section

variable {d : ℕ} [NeZero d]

theorem ivmeasC_exhaust {W : Set (Vec d)} (hW : IsOpen W) (hWb : W ⊆ ball (0 : Vec d) (1 / 2)) :
    ∃ χ : ℕ → Vec d → ℝ, (∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k) ∧ HasCompactSupport (χ k) ∧ tsupport (χ k) ⊆ W ∧
      ∀ x, 0 ≤ χ k x ∧ χ k x ≤ 1) ∧ ∀ x, Tendsto (fun k ↦ χ k x) atTop (𝓝 (W.indicator 1 x)) := by
  have hne : (Wᶜ).Nonempty := by
    refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1, fun hz ↦ ?_⟩
    have := hWb hz
    rw [mem_ball, dist_zero_right, Pi.norm_single] at this
    norm_num at this
  have hc : IsClosed Wᶜ := hW.isClosed_compl
  have key : ∀ k : ℕ, ∃ f : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ range f ⊆ Icc 0 1 ∧
      support f = {x | 1 / (2 * ((k : ℝ) + 1)) < infDist x Wᶜ} ∧
      ∀ x, x ∈ {x | 1 / ((k : ℝ) + 1) ≤ infDist x Wᶜ} ↔ f x = 1 := fun k ↦ by
    refine exists_contDiff_support_eq_eq_one_iff (isOpen_lt continuous_const (continuous_infDist_pt _))
      (isClosed_le continuous_const (continuous_infDist_pt _)) fun x hx ↦ ?_
    have h1 : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    have h2 : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact h2.trans_le hx
  choose f hf hrange hsupp hone using key
  have htsupp (k : ℕ) : tsupport (f k) ⊆ W := by
    refine (closure_minimal (s := support (f k)) (fun x hx ↦ ?_) (isClosed_le continuous_const
      (continuous_infDist_pt _) : IsClosed {x : Vec d | 1 / (2 * ((k : ℝ) + 1)) ≤ infDist x Wᶜ})).trans ?_
    · rw [hsupp k] at hx; exact hx.le
    · intro x hx
      by_contra hxW
      have := infDist_zero_of_mem (show x ∈ Wᶜ from hxW)
      have h1 : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
      simp only [mem_ofPred_eq] at hx
      linarith
  refine ⟨f, fun k ↦ ⟨hf k, ?_, htsupp k, fun x ↦ hrange k ⟨x, rfl⟩⟩, fun x ↦ ?_⟩
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Vec d) (1 / 2)) (isClosed_tsupport _)
      ((htsupp k).trans (hWb.trans ball_subset_closedBall))
  · by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
      have hpos : 0 < infDist x Wᶜ := (hc.notMem_iff_infDist_pos hne).1 (fun h ↦ h hx)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hpos)] with k hk
      exact ((hone k x).1 hk).symm
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      by_contra hne'
      have hx1 : x ∈ support (f k) := fun h ↦ hne' h.symm
      rw [hsupp k] at hx1
      have := infDist_zero_of_mem (show x ∈ Wᶜ from hx)
      simp only [mem_ofPred_eq] at hx1
      have h1 : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
      linarith

end

section

variable {d : ℕ} [NeZero d]

theorem ivmeasC_trace_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) {χ : Vec d → ℝ}
    (hχ : Continuous χ) {W : Set (Vec d)} (hW : MeasurableSet W)
    (h1 : ∀ x, χ x ≤ W.indicator 1 x) :
    ENNReal.ofReal (Matrix.trace (ivmeasC_A M ν ω χ)) ≤ ivmeasA_tau M ν ω W := by
  have hdiag (a : Fin d) : ivmeasC_A M ν ω χ a a =
      ∫ x in ball (0 : Vec d) (1 / 2), ivmeasB_f M ν ω (Pi.single a 1) x * χ x := by
    rw [← ivmeasB_integral_q, ← ivmeasC_quad M ν ω hχ]
    simp [vecDot, matVecMul, Pi.single_apply]
  have hI (a : Fin d) : Integrable (fun x ↦ W.indicator (ivmeasB_f M ν ω (Pi.single a 1)) x)
      (volume.restrict (ball (0 : Vec d) (1 / 2))) := (ivmeasB_integrableOn M ν ω _).indicator hW
  have hle (a : Fin d) : ivmeasC_A M ν ω χ a a ≤
      ∫ x in W ∩ ball (0 : Vec d) (1 / 2), ivmeasB_f M ν ω (Pi.single a 1) x := by
    rw [hdiag, ← Measure.restrict_restrict hW, ← integral_indicator hW]
    refine integral_mono (ivmeasB_integrable_q M ν ω _ hχ) (hI a) fun x ↦ ?_
    have := mul_le_mul_of_nonneg_left (h1 x) (ivmeasB_f_nonneg M ν ω (Pi.single a 1) x)
    by_cases hx : x ∈ W <;> simp_all
  have hint (a : Fin d) : IntegrableOn (ivmeasB_f M ν ω (Pi.single a 1)) (W ∩ ball (0 : Vec d) (1 / 2)) :=
    (ivmeasB_integrableOn M ν ω _).mono_set Set.inter_subset_right
  calc ENNReal.ofReal (Matrix.trace (ivmeasC_A M ν ω χ)) ≤ ENNReal.ofReal (∑ a, ∫ x in W ∩ ball (0 : Vec d) (1 / 2),
        ivmeasB_f M ν ω (Pi.single a 1) x) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun a _ ↦ hle a)
    _ = ∑ a, ∫⁻ x in W ∩ ball (0 : Vec d) (1 / 2), ENNReal.ofReal (ivmeasB_f M ν ω (Pi.single a 1) x) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ integral_nonneg fun x ↦ ivmeasB_f_nonneg M ν ω _ x]
        exact Finset.sum_congr rfl fun a _ ↦ ofReal_integral_eq_lintegral_ofReal (hint a)
          (Eventually.of_forall fun x ↦ ivmeasB_f_nonneg M ν ω _ x)
    _ = ivmeasA_tau M ν ω W := by
        unfold ivmeasA_tau ivmeasA_dens
        rw [ivmeasA_cube_zero, lintegral_finsetSum']
        · rfl
        · exact fun a _ ↦ (hint a).aemeasurable.ennreal_ofReal

end

/-- Fatou along a sequence converging a.e.: `∫⁻ g ≤ ε` if `∫⁻ f_n ≤ ε`. -/
theorem ivmeasC_fatou {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    {ε : ℝ≥0∞} (h : ∀ n, ∫⁻ ω, f n ω ∂P ≤ ε) : AEMeasurable g P ∧ ∫⁻ ω, g ω ∂P ≤ ε := by
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hf hlim, ?_⟩
  calc ∫⁻ ω, g ω ∂P = ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P :=
        lintegral_congr_ae (hlim.mono fun ω hω ↦ hω.liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' hf
    _ ≤ ε := liminf_le_of_frequently_le' (Frequently.of_forall h)

/-- **Step 4 of Theorem 3.1(d), (e.inv.limit.moments)**: for the limit `Mg` of `ivmeasA_interior` and an open `U`,
`∫⁻ (tr Mg(U ∩ D))^p ≤ ε` as soon as `∫⁻ τ^{ν_n}(U)^p ≤ ε` for all `n`. -/
theorem ivmeasA_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (σ₀ : {v : ℝ // 0 < v}) (Mg : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
        (G : Set (ℤ → ShellField d)) (i : ℕ → (ℤ → ShellField d) → ℕ),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) → MeasurableSet G → M.P.toMeasure G = 1 →
        (∀ ω ∈ G, (∀ k, k ≤ i k ω) ∧ ∀ g : Vec d → ℝ, Continuous g → ∀ a b : Fin d,
          Tendsto (fun k ↦ ivmeasC_A M (ivbalNu σ₀ (i k ω)) ω g a b) atTop
            (𝓝 ((∫ᵛ x, g x ∂•Mg ω) a b))) →
        ∀ p : ℝ, 0 < p → ∀ U : Set (Vec d), IsOpen U → ∀ ε : ℝ≥0∞,
          (∀ n, ∫⁻ ω, ivmeasA_tau M (ivbalNu σ₀ n) ω U ^ p ∂M.P.toMeasure ≤ ε) →
          ∫⁻ ω, ENNReal.ofReal (Matrix.trace (Mg ω (U ∩ ball (0 : Vec d) (1 / 2)))) ^ p ∂M.P.toMeasure ≤ ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hint⟩ := ivmeasA_interior d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot σ₀ Mg G i hσ hGm hG1 hconv p hp U hU ε hε ↦ ?_⟩
  obtain ⟨h1, -⟩ := hint γ hγ hle M hM hrot σ₀ Mg G i hσ hGm hG1 hconv
  have hGae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ G := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hGm).2 hG1
  set W := U ∩ ball (0 : Vec d) (1 / 2) with hWdef
  obtain ⟨χ, hχ, hχlim⟩ := ivmeasC_exhaust (hU.inter isOpen_ball) (Set.inter_subset_right (s := U))
  have hFk : ∀ k, AEMeasurable (fun ω ↦ ENNReal.ofReal (Matrix.trace (∫ᵛ x, χ k x ∂•Mg ω)) ^ p)
      M.P.toMeasure ∧ ∫⁻ ω, ENNReal.ofReal (Matrix.trace (∫ᵛ x, χ k x ∂•Mg ω)) ^ p ∂M.P.toMeasure ≤ ε := by
    intro k
    obtain ⟨hk1, hk2, hk3, hk4⟩ := hχ k
    have hsupp : tsupport (χ k) ⊆ cube (0 : Vec d) 0 := by
      rw [ivmeasA_cube_zero]; exact hk3.trans Set.inter_subset_right
    refine ivmeasC_fatou (f := fun n ω ↦ ENNReal.ofReal (Matrix.trace
      (ivmeasC_A M (ivbalNu σ₀ n) ω (χ k))) ^ p) (fun n ↦ ?_) ?_ fun n ↦ ?_
    · refine (ENNReal.measurable_ofReal.comp ?_).pow_const p |>.aemeasurable
      simp only [Matrix.trace, Matrix.diag, ivmeasC_A_apply]
      exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul
        (ivuniq_measurable_energyIntegral (ivbalNu σ₀ n).2 0 hk1.continuous a a)
    · filter_upwards [h1, hGae] with ω hω hωG
      have := (hω hωG (χ k) hk1 hk2 hsupp).1
      have ht : Tendsto (fun n ↦ Matrix.trace (ivmeasC_A M (ivbalNu σ₀ n) ω (χ k))) atTop
          (𝓝 (Matrix.trace (∫ᵛ x, χ k x ∂•Mg ω))) := by
        simp only [Matrix.trace, Matrix.diag]
        exact tendsto_finsetSum _ fun a _ ↦ this a a
      exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp ht)
    · have hind : ∀ x, χ k x ≤ W.indicator 1 x := fun x ↦ by
        by_cases hx : x ∈ W
        · simpa [hx] using (hk4 x).2
        · simp [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hk3 h))]
      refine le_trans (lintegral_mono fun ω ↦ ?_) (hε n)
      exact ENNReal.rpow_le_rpow ((ivmeasC_trace_le M _ ω hk1.continuous (W := W)
        (hU.inter isOpen_ball).measurableSet hind).trans
        (lintegral_mono_set fun x hx ↦ ⟨hx.1.1, hx.2⟩)) hp.le
  have hdct (ω : ℤ → ShellField d) :
      Tendsto (fun k ↦ ∫ᵛ x, χ k x ∂•Mg ω) atTop (𝓝 (Mg ω W)) := by
    have := ivuniq_isFiniteMeasure_variation (Mg ω)
    have h : Tendsto (fun k ↦ ∫ᵛ x, χ k x ∂•Mg ω) atTop (𝓝 (∫ᵛ x, W.indicator (1 : Vec d → ℝ) x ∂•Mg ω)) :=
      VectorMeasure.tendsto_integral_of_dominated_convergence (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := Mg ω) (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hχ k).1.continuous.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg ((hχ k).2.2.2 x).1]; exact ((hχ k).2.2.2 x).2) (ae_of_all _ hχlim)
    have e : ∫ᵛ x, W.indicator (1 : Vec d → ℝ) x ∂•Mg ω = Mg ω W := by
      have := VectorMeasure.integral_indicator_const (B := ContinuousLinearMap.lsmul ℝ ℝ) (μ := Mg ω)
        (1 : ℝ) (s := W) (hU.inter isOpen_ball).measurableSet
      rw [show (1 : Vec d → ℝ) = fun _ ↦ 1 from rfl]
      simp only [ContinuousLinearMap.lsmul_apply, one_smul] at this
      exact this
    rwa [e] at h
  refine (ivmeasC_fatou (f := fun k ω ↦ ENNReal.ofReal (Matrix.trace (∫ᵛ x, χ k x ∂•Mg ω)) ^ p)
    (fun k ↦ (hFk k).1) (ae_of_all _ fun ω ↦ ?_) fun k ↦ (hFk k).2).2
  have ht : Tendsto (fun k ↦ Matrix.trace (∫ᵛ x, χ k x ∂•Mg ω)) atTop (𝓝 (Matrix.trace (Mg ω W))) := by
    simp only [Matrix.trace, Matrix.diag]
    exact tendsto_finsetSum _ fun a _ ↦ (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hdct ω) a)) a
  exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp ht)

/-- **The total mass in `L^p`** (first bound of (e.inv.limit.moments)): `‖tr Mg(D)‖_{L^p(ℙ)}^p ≤ d^p K_p`, with `K_p`
the `2p`-th moment of `R_ν` (`ivpre_R_moments`, uniform in `ν`, `M`). -/
theorem ivmeasA_moments_total (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p : ℝ, 0 < p → ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (σ₀ : {v : ℝ // 0 < v}) (Mg : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
        (G : Set (ℤ → ShellField d)) (i : ℕ → (ℤ → ShellField d) → ℕ),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) → MeasurableSet G → M.P.toMeasure G = 1 →
        (∀ ω ∈ G, (∀ k, k ≤ i k ω) ∧ ∀ g : Vec d → ℝ, Continuous g → ∀ a b : Fin d,
          Tendsto (fun k ↦ ivmeasC_A M (ivbalNu σ₀ (i k ω)) ω g a b) atTop
            (𝓝 ((∫ᵛ x, g x ∂•Mg ω) a b))) →
        ∫⁻ ω, ENNReal.ofReal (Matrix.trace (Mg ω (ball (0 : Vec d) (1 / 2)))) ^ p ∂M.P.toMeasure ≤ K := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hmom⟩ := ivmeasA_moments d hd cstar hcstar
  obtain ⟨γ₂, h₂, hR⟩ := ivpre_R_moments d cstar hcstar.1
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle p hp ↦ ?_⟩
  obtain ⟨K, hKt, hK⟩ := hR γ hγ (hle.trans (min_le_right _ _)) (2 * p)
  refine ⟨ENNReal.ofReal d ^ p * K, ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le
    ENNReal.ofReal_ne_top) hKt, fun M hM hrot σ₀ Mg G i hσ hGm hG1 hconv ↦ ?_⟩
  have := hmom γ hγ (hle.trans (min_le_left _ _)) M hM hrot σ₀ Mg G i hσ hGm hG1 hconv p hp Set.univ isOpen_univ
    (ENNReal.ofReal d ^ p * K) fun n ↦ ?_
  · simpa using this
  refine le_trans (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
    ((ivmeasA_tau_le M (ivbalNu σ₀ n) ω _).trans_eq ?_) hp.le) (ivbal_g_moment M (ivbalNu σ₀ n) d hp.le (hK M hM hrot _))
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (zero_le_one.trans (ivpre_one_le_R M _ ω))]

end IntermittentField
