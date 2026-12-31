module

public import IntermittentField.Signed.NinthId.Theta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import IntermittentField.Signed.Rep.Pairing
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product cutoffs `ζ_n ↑ 𝟙_{A_*}` with bounded total variation

`sections/07-inviscid.tex:297-299`: for the open cube `(-r, r)^d`, the functions `ζ(x) = ∏_k θ(x_k)`
(`cnid_theta r δ`) are smooth with compact support in the cube, take values in `[0, 1]`, converge to `1` on
the cube, and `∫ |∂_i ζ_n| ≤ 2 (2r)^{d-1}` for all `n` and `i`.
-/

public section

open MeasureTheory Filter Topology Set

namespace IntermittentField

variable {d : ℕ}

/-- The product cutoff `ζ(x) = ∏_k θ(x_k)` for the cube `(-r, r)^d`, `θ = cnid_theta r δ`. -/
noncomputable def cnid_zeta (r δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k, cnid_theta r δ (WithLp.ofLp x k)

/-- `cnid_zeta` is smooth. -/
theorem cnid_zeta_contDiff (r δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cnid_zeta (d := d) r δ) :=
  contDiff_prod fun k _ ↦ (cnid_theta_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

/-- `cnid_zeta` has values in `[0, 1]`. -/
theorem cnid_zeta_mem (r δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cnid_zeta r δ x ∧ cnid_zeta r δ x ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ ↦ (cnid_theta_mem _ _ _).1,
    Finset.prod_le_one₀ (fun _ _ ↦ (cnid_theta_mem _ _ _).1) fun _ _ ↦ (cnid_theta_mem _ _ _).2⟩

/-- Off the open cube `cnid_zeta` vanishes. -/
theorem cnid_zeta_eq_zero {r δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∃ k, r ≤ |WithLp.ofLp x k|) : cnid_zeta r δ x = 0 := by
  obtain ⟨k, hk⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ k) (cnid_theta_eq_zero hδ hk)

/-- `cnid_zeta` has compact support. -/
theorem cnid_zeta_hasCompactSupport (r δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (cnid_zeta (d := d) r δ) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  refine HasCompactSupport.intro (K := e ⁻¹' Set.pi univ fun _ ↦ Icc (-r) r)
    (e.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ isCompact_Icc)) fun x hx ↦ ?_
  by_contra h
  refine hx fun k _ ↦ ?_
  by_contra hk
  refine h (cnid_zeta_eq_zero hδ ⟨k, ?_⟩)
  by_contra hlt
  push Not at hlt
  exact hk ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩

/-- On the plateau `|x_k| + δ ≤ r`, `ζ = 1`. -/
theorem cnid_zeta_eq_one {r δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, |WithLp.ofLp x k| + δ ≤ r) : cnid_zeta r δ x = 1 :=
  Finset.prod_eq_one fun k _ ↦ cnid_theta_eq_one hδ (hx k)

/-- The partial derivative of `ζ_n`: `∂_i ζ_n(x) = θ'(x_i) ∏_{k ≠ i} θ(x_k)`. -/
theorem cnid_zeta_fderiv (r δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (cnid_zeta r δ) x (EuclideanSpace.single i 1) =
      deriv (cnid_theta r δ) (WithLp.ofLp x i) *
        ∏ k ∈ Finset.univ.erase i, cnid_theta r δ (WithLp.ofLp x k) := by
  set θ := cnid_theta r δ with hθ
  have hθd : Differentiable ℝ θ := (cnid_theta_contDiff _ _).differentiable (by simp)
  have hz : DifferentiableAt ℝ (cnid_zeta r δ) x := ((cnid_zeta_contDiff (d := d) r δ).differentiable (by simp)) x
  have h1 := hz.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i 1)
  have e1 : (fun t : ℝ ↦ cnid_zeta r δ (x + t • EuclideanSpace.single i 1)) =
      fun t ↦ θ (WithLp.ofLp x i + t) * ∏ k ∈ Finset.univ.erase i, θ (WithLp.ofLp x k) := by
    funext t
    unfold cnid_zeta
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [hθ]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [hθ, Finset.ne_of_mem_erase hk]
  have h2 : HasDerivAt (fun t : ℝ ↦ θ (WithLp.ofLp x i + t) *
      ∏ k ∈ Finset.univ.erase i, θ (WithLp.ofLp x k)) (deriv θ (WithLp.ofLp x i) *
      ∏ k ∈ Finset.univ.erase i, θ (WithLp.ofLp x k)) 0 := by
    have : HasDerivAt (fun t : ℝ ↦ θ (WithLp.ofLp x i + t)) (deriv θ (WithLp.ofLp x i)) 0 := by
      have h0 : HasDerivAt θ (deriv θ (WithLp.ofLp x i)) (WithLp.ofLp x i + 0) := by
        rw [add_zero]; exact (hθd _).hasDerivAt
      exact h0.comp_const_add (WithLp.ofLp x i) 0
    exact this.mul_const _
  have h3 : HasDerivAt (fun t : ℝ ↦ cnid_zeta r δ (x + t • EuclideanSpace.single i 1))
      (fderiv ℝ (cnid_zeta r δ) x (EuclideanSpace.single i 1)) 0 := h1
  rw [e1] at h3
  exact h3.unique h2

/-- **Uniform bound on the total variation**: `∫ |∂_i ζ| ≤ 2 (2r)^{d-1}`. -/
theorem cnid_zeta_integral_le {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), |fderiv ℝ (cnid_zeta r δ) x (EuclideanSpace.single i 1)| ≤
      2 * (2 * r) ^ (d - 1) := by
  set θ := cnid_theta r δ with hθ
  have hθc : Continuous (deriv θ) := (cnid_theta_contDiff r δ).continuous_deriv (by simp)
  have hθ0 : ∀ t, r < |t| → deriv θ t = 0 := fun t ht ↦ by
    have hn : ∀ᶠ s in 𝓝 t, r < |s| := (isOpen_lt continuous_const continuous_abs).mem_nhds ht
    have : θ =ᶠ[𝓝 t] fun _ ↦ 0 := hn.mono fun s hs ↦ cnid_theta_eq_zero hδ0 hs.le
    rw [this.deriv_eq]; simp
  let g : Fin d → ℝ → ℝ := fun k ↦ if k = i then (Icc (-r) r).indicator (fun t ↦ |deriv θ t|)
    else (Icc (-r) r).indicator (fun _ ↦ 1)
  have hgi : ∀ k, Integrable (g k) := fun k ↦ by
    by_cases hk : k = i
    · simp only [g, hk, ite_true]
      exact (integrable_indicator_iff measurableSet_Icc).2 (hθc.abs.continuousOn.integrableOn_Icc)
    · simp only [g, hk, ite_false]
      exact (integrable_indicator_iff measurableSet_Icc).2 (continuous_const.continuousOn.integrableOn_Icc)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (cnid_zeta r δ) x (EuclideanSpace.single i 1)| ≤ ∏ k, g k (WithLp.ofLp x k) := fun x ↦ by
    rw [cnid_zeta_fderiv, abs_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) ?_
    · simp only [g, ite_true]
      by_cases hx : WithLp.ofLp x i ∈ Icc (-r) r
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hθ0]
        · simp
        · by_contra h
          exact hx (abs_le.1 (not_lt.1 h))
    · refine (Finset.abs_prod _ _).le.trans (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ ?_)
      simp only [g, Finset.ne_of_mem_erase hk, ite_false]
      by_cases hx : WithLp.ofLp x k ∈ Icc (-r) r
      · rw [indicator_of_mem hx, abs_of_nonneg (cnid_theta_mem _ _ _).1]
        exact (cnid_theta_mem _ _ _).2
      · rw [indicator_of_notMem hx, cnid_theta_eq_zero hδ0]
        · simp
        · by_contra h
          exact hx (abs_le.1 (not_le.1 h).le)
    · simp only [g, ite_true]
      exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  have hGi : Integrable (fun y : Fin d → ℝ ↦ ∏ k, g k (y k)) := Integrable.fintype_prod hgi
  have hGE : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k, g k (WithLp.ofLp x k)) :=
    (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.2 hGi
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      |fderiv ℝ (cnid_zeta r δ) x (EuclideanSpace.single i 1)| :=
    (((cnid_zeta_contDiff (d := d) r δ).continuous_fderiv (by simp)).clm_apply continuous_const).abs
  have hcs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin d) ↦
      |fderiv ℝ (cnid_zeta r δ) x (EuclideanSpace.single i 1)| :=
    ((cnid_zeta_hasCompactSupport (d := d) r δ hδ0).fderiv_apply ℝ _).abs
  have hint : ∫ x : EuclideanSpace ℝ (Fin d), |fderiv ℝ (cnid_zeta r δ) x (EuclideanSpace.single i 1)| ≤
      ∫ x : EuclideanSpace ℝ (Fin d), ∏ k, g k (WithLp.ofLp x k) :=
    integral_mono (hcont.integrable_of_hasCompactSupport hcs) hGE hpt
  refine hint.trans ?_
  rw [sgrep_integral_ofLp (fun y ↦ ∏ k, g k (y k)), integral_fintype_prod_volume_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1 : ∫ t, g i t ≤ 2 := by
    simp only [g, ite_true]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    exact cnid_theta_integral_deriv_le hr hδ0
  have h2 : ∀ k ∈ Finset.univ.erase i, ∫ t, g k t = 2 * r := fun k hk ↦ by
    simp only [g, Finset.ne_of_mem_erase hk, ite_false]
    rw [integral_indicator measurableSet_Icc]
    simp
    rw [max_eq_left (by positivity : (0 : ℝ) ≤ r + r)]
    ring
  rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The cutoff of step `n`: radius `r (1 - 1/(n+2))`, transition width `r/(2(n+2))`. -/
noncomputable def cnid_cut (r : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  cnid_zeta (r - r / (n + 2)) (r / (2 * (n + 2)))

/-- The cutoffs `ζ_n` of the cube `(-r, r)^d`: smooth, `0 ≤ ζ_n ≤ 1`, compactly supported in the cube,
`ζ_n → 1` on the cube, `∫ |∂_i ζ_n| ≤ 2 (2r)^{d-1}`. -/
theorem cnid_cut_spec {r : ℝ} (hr : 0 < r) :
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (cnid_cut (d := d) r n)) ∧
    (∀ n x, 0 ≤ cnid_cut (d := d) r n x ∧ cnid_cut (d := d) r n x ≤ 1) ∧
    (∀ n, HasCompactSupport (cnid_cut (d := d) r n)) ∧
    (∀ n, tsupport (cnid_cut (d := d) r n) ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ k, |WithLp.ofLp x k| < r}) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), (∀ k, |WithLp.ofLp x k| < r) →
      Tendsto (fun n ↦ cnid_cut r n x) atTop (𝓝 1)) ∧
    (∀ n (i : Fin d), ∫ x : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (cnid_cut r n) x (EuclideanSpace.single i 1)| ≤ 2 * (2 * r) ^ (d - 1)) := by
  have hρ : ∀ n : ℕ, 0 < r - r / (n + 2) := fun n ↦ by
    have : r / (n + 2) < r := div_lt_self hr (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    linarith
  have hδ : ∀ n : ℕ, 0 < r / (2 * (n + 2)) := fun n ↦ by positivity
  refine ⟨fun n ↦ cnid_zeta_contDiff _ _, fun n x ↦ cnid_zeta_mem _ _ x,
    fun n ↦ cnid_zeta_hasCompactSupport _ _ (hδ n), fun n ↦ ?_, fun x hx ↦ ?_, fun n i ↦ ?_⟩
  · have hS : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ k, |WithLp.ofLp x k| ≤ r - r / (n + 2)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_le (by fun_prop) continuous_const
    have hsub : Function.support (cnid_cut (d := d) r n) ⊆
        {x : EuclideanSpace ℝ (Fin d) | ∀ k, |WithLp.ofLp x k| ≤ r - r / (n + 2)} := by
      intro x hx k
      by_contra h
      exact hx (cnid_zeta_eq_zero (hδ n) ⟨k, (not_le.1 h).le⟩)
    intro x hx k
    have := closure_minimal hsub hS hx k
    have : r / (n + 2) > 0 := by positivity
    linarith
  · have h : ∀ k, ∀ᶠ n : ℕ in atTop, |WithLp.ofLp x k| + r / (2 * (n + 2)) ≤ r - r / (n + 2) := fun k ↦ by
      have hp : 0 < r - |WithLp.ofLp x k| := sub_pos.2 (hx k)
      obtain ⟨N, hN⟩ := exists_nat_gt (3 * r / (2 * (r - |WithLp.ofLp x k|)))
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : 3 * r < N * (2 * (r - |WithLp.ofLp x k|)) := (div_lt_iff₀ (by positivity)).1 hN
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : 3 * r / (2 * (n + 2)) ≤ r - |WithLp.ofLp x k| := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h4 : r / (n + 2) + r / (2 * (n + 2)) = 3 * r / (2 * (n + 2)) := by
        field_simp; ring
      linarith
    have : ∀ᶠ n : ℕ in atTop, cnid_cut r n x = 1 := by
      filter_upwards [eventually_all.2 h] with n hn
      exact cnid_zeta_eq_one (hδ n) hn
    exact tendsto_const_nhds.congr' (this.mono fun n hn ↦ hn.symm)
  · refine (cnid_zeta_integral_le (hρ n) (hδ n) i).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hρ n]) ?_ _) (by norm_num)
    have : r / (n + 2) ≥ 0 := by positivity
    linarith

end IntermittentField
