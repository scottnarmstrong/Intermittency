module

public import LagrangianIntermittency.Floor.Face.Test

/-! # The weak identity against a box test function (`sections/06-floor.tex:29-31`)

For `u` with weak derivative `g` in the direction `eᵢ` on `V`, and `h = 2r + δ`, the identity
`∫_V g φ = -∫_V u ∂ᵢφ` with `φ = lifaceTest y r δ` and `∂ᵢφ = W - W'` (`W(x) = ρ_A(xᵢ) χ(x)`,
`W'(x) = ρ_B(xᵢ) χ(x) = W(x - h eᵢ)`) gives `|∫_V g φ| ≤ K(δ) (2r + 2δ)^{d-1}` whenever
`|u(x) - u(x + h eᵢ)| ≤ K(δ)` for a.e. `x` where `W x ≠ 0`. -/

public section

open MeasureTheory Set Metric Homogenization

namespace LagrangianIntermittency

variable {d : ℕ} {y : Vec d} {r δ : ℝ} {i : Fin d}

/-- The factor of the test function in the directions other than `eᵢ`. -/
@[expose] noncomputable def lifaceChi (y : Vec d) (r δ : ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  ∏ k ∈ Finset.univ.erase i, lifaceBump (y k - r) (y k + r) δ (x k)

theorem liface_chi_nonneg (hr : 0 ≤ r) (hδ : 0 < δ) (x : Vec d) :
    0 ≤ lifaceChi y r δ i x :=
  Finset.prod_nonneg fun k _ ↦ lifaceBump_nonneg hδ (by linarith) _

theorem liface_chi_cont : Continuous (lifaceChi y r δ i) :=
  continuous_finsetProd _ fun k _ ↦ (lifaceBump_contDiff.continuous).comp (continuous_apply k)

/-- `W x = ρ_A(xᵢ) χ(x)`, with `ρ_A` the density of the rising step of the `i`-th bump. -/
@[expose] noncomputable def lifaceW (y : Vec d) (r δ : ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  lifaceDens (y i - r - δ) δ (x i) * lifaceChi y r δ i x

/-- `W' x = ρ_B(xᵢ) χ(x)`, with `ρ_B` the density of the falling step of the `i`-th bump. -/
@[expose] noncomputable def lifaceW' (y : Vec d) (r δ : ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  lifaceDens (y i + r) δ (x i) * lifaceChi y r δ i x

theorem liface_W_cont : Continuous (lifaceW y r δ i) :=
  ((continuous_lifaceDens).comp (continuous_apply i)).mul liface_chi_cont

theorem liface_W'_cont : Continuous (lifaceW' y r δ i) :=
  ((continuous_lifaceDens).comp (continuous_apply i)).mul liface_chi_cont

theorem liface_W_nonneg (hr : 0 ≤ r) (hδ : 0 < δ) (x : Vec d) : 0 ≤ lifaceW y r δ i x :=
  mul_nonneg (lifaceDens_nonneg hδ _) (liface_chi_nonneg hr hδ _)

theorem liface_mem_ball_of_ne {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Vec d}
    (h : ∀ k, y k - ρ ≤ x k ∧ x k ≤ y k + ρ) : x ∈ closedBall y ρ := by
  rw [mem_closedBall, dist_pi_le_iff hρ]
  intro k
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [(h k).1, (h k).2]

/-- Off `closedBall y (r + δ)`, both `W` and `W'` vanish; where `W ≠ 0`, `xᵢ ≤ yᵢ - r`. -/
theorem liface_W_support (hr : 0 ≤ r) (hδ : 0 < δ) {x : Vec d}
    (hx : lifaceW y r δ i x ≠ 0 ∨ lifaceW' y r δ i x ≠ 0) : x ∈ closedBall y (r + δ) := by
  have hρ : 0 ≤ r + δ := by linarith
  refine liface_mem_ball_of_ne hρ fun k ↦ ?_
  by_cases hk : k = i
  · subst hk
    rcases hx with hx | hx
    · have : x k ∈ Icc (y k - r - δ) (y k - r - δ + δ) := by
        by_contra h
        exact hx (by rw [lifaceW, lifaceDens_of_notMem hδ h, zero_mul])
      constructor <;> linarith [this.1, this.2]
    · have : x k ∈ Icc (y k + r) (y k + r + δ) := by
        by_contra h
        exact hx (by rw [lifaceW', lifaceDens_of_notMem hδ h, zero_mul])
      constructor <;> linarith [this.1, this.2]
  · have : x k ∈ Icc (y k - r - δ) (y k + r + δ) := by
      by_contra h
      have h0 : lifaceBump (y k - r) (y k + r) δ (x k) = 0 :=
        lifaceBump_of_notMem hδ (by linarith) (by simpa [sub_sub] using h)
      have hχ : lifaceChi y r δ i x = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) h0
      rcases hx with hx | hx
      · exact hx (by rw [lifaceW, hχ, mul_zero])
      · exact hx (by rw [lifaceW', hχ, mul_zero])
    constructor <;> linarith [this.1, this.2]

theorem liface_W_mem_Icc (hδ : 0 < δ) {x : Vec d} (hx : lifaceW y r δ i x ≠ 0) :
    x i ∈ Icc (y i - r - δ) (y i - r) := by
  have : x i ∈ Icc (y i - r - δ) (y i - r - δ + δ) := by
    by_contra h
    exact hx (by rw [lifaceW, lifaceDens_of_notMem hδ h, zero_mul])
  exact ⟨this.1, by linarith [this.2]⟩

theorem liface_W'_shift (x : Vec d) :
    lifaceW' y r δ i (x + (2 * r + δ) • basisVec i) = lifaceW y r δ i x := by
  have hχ : lifaceChi y r δ i (x + (2 * r + δ) • basisVec i) = lifaceChi y r δ i x := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp [basisVec, Finset.ne_of_mem_erase hk]
  have hρ : lifaceDens (y i + r) δ ((x + (2 * r + δ) • basisVec i) i) =
      lifaceDens (y i - r - δ) δ (x i) := by
    have : ((x + (2 * r + δ) • basisVec i) i - (y i + r)) / δ = (x i - (y i - r - δ)) / δ := by
      simp only [basisVec, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      ring_nf
    simp only [lifaceDens, this]
  rw [lifaceW', lifaceW, hχ, hρ]

theorem liface_integral_W (hr : 0 ≤ r) (hδ : 0 < δ) :
    ∫ x, lifaceW y r δ i x ≤ (2 * r + 2 * δ) ^ (d - 1) := by
  let F : Fin d → ℝ → ℝ := fun k ↦ if k = i then lifaceDens (y i - r - δ) δ else
    lifaceBump (y k - r) (y k + r) δ
  have hW : ∀ x, lifaceW y r δ i x = ∏ k, F k (x k) := fun x ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), lifaceW, lifaceChi]
    simp only [F, ite_true]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  simp only [hW]
  rw [show (volume : Measure (Vec d)) = Measure.pi fun _ ↦ volume from rfl,
    integral_fintype_prod_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [F, ite_true, integral_lifaceDens hδ, one_mul]
  calc ∏ k ∈ Finset.univ.erase i, ∫ s, (if k = i then lifaceDens (y i - r - δ) δ else
        lifaceBump (y k - r) (y k + r) δ) s ≤ ∏ k ∈ Finset.univ.erase i, (2 * r + 2 * δ) :=
        Finset.prod_le_prod₀ (fun k _ ↦ integral_nonneg fun s ↦ by
          split_ifs
          · exact lifaceDens_nonneg hδ s
          · exact lifaceBump_nonneg hδ (by linarith) s) fun k hk ↦ by
          simp only [Finset.ne_of_mem_erase hk, ite_false]
          have := integral_lifaceBump_le (a := y k - r) (b := y k + r) hδ (by linarith)
          simpa [sub_sub, add_sub_assoc, add_comm, add_left_comm, add_assoc] using
            (this.trans_eq (by ring) : _ ≤ 2 * r + 2 * δ)
    _ = (2 * r + 2 * δ) ^ (d - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp

theorem liface_W_zero (hr : 0 ≤ r) (hδ : 0 < δ) {x : Vec d} (hx : x ∉ closedBall y (r + δ)) :
    lifaceW y r δ i x = 0 ∧ lifaceW' y r δ i x = 0 := by
  by_contra h
  rw [not_and_or] at h
  exact hx (liface_W_support hr hδ (by simpa [not_not] using (h.imp id id).imp id id))

theorem liface_W_integrable (hr : 0 ≤ r) (hδ : 0 < δ) :
    Integrable (lifaceW y r δ i) :=
  liface_W_cont.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall y (r + δ)) fun _ hx ↦ (liface_W_zero hr hδ hx).1)

theorem liface_uW_integrable {V : Set (Vec d)} {u : Vec d → ℝ} (hu : IntegrableOn u V)
    (hV : closedBall y (r + δ) ⊆ V) {W : Vec d → ℝ}
    (hc : Continuous W) (hz : ∀ x, x ∉ closedBall y (r + δ) → W x = 0) :
    Integrable (fun x ↦ u x * W x) :=
  ((hu.mono_set hV).mul_continuousOn hc.continuousOn (isCompact_closedBall y (r + δ))
    ).integrable_of_forall_notMem_eq_zero fun x hx ↦ by rw [hz x hx, mul_zero]

/-- `(u(x + (2r + δ) eᵢ) - u(x)) W(x)` is integrable. -/
theorem liface_DW_integrable {V : Set (Vec d)} {u : Vec d → ℝ} (hu : IntegrableOn u V)
    (hr : 0 ≤ r) (hδ : 0 < δ) (hV : closedBall y (r + δ) ⊆ V) :
    Integrable fun x ↦ (u (x + (2 * r + δ) • basisVec i) - u x) * lifaceW y r δ i x := by
  have hUW := liface_uW_integrable hu hV (liface_W_cont (i := i)) fun x hx ↦
    (liface_W_zero hr hδ hx).1
  have hUW' := liface_uW_integrable hu hV (liface_W'_cont (i := i)) fun x hx ↦
    (liface_W_zero hr hδ hx).2
  have := (hUW'.comp_add_right ((2 * r + δ) • basisVec i)).sub hUW
  refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [liface_W'_shift, sub_mul, Pi.sub_apply]

/-- **The weak identity against the box test function.** For `g` the weak `i`-th derivative of `u`
on `V`: `∫_V g φ_δ = ∫ (u(x + (2r + δ) eᵢ) - u(x)) W(x) dx`. -/
theorem liface_weak_identity {V : Set (Vec d)} {u g : Vec d → ℝ}
    (hw : HasWeakPartialDerivOn V i u g) (hu : IntegrableOn u V) (hr : 0 ≤ r) (hδ : 0 < δ)
    (hV : closedBall y (r + δ) ⊆ V) :
    ∫ x in V, g x * lifaceTest y r δ x =
      ∫ x, (u (x + (2 * r + δ) • basisVec i) - u x) * lifaceW y r δ i x := by
  have hweak := hw (lifaceTest y r δ) lifaceTest_contDiff (lifaceTest_hasCompactSupport hr hδ)
    ((lifaceTest_tsupport_subset hr hδ).trans hV)
  have hz := fun x (hx : x ∉ V) ↦ liface_W_zero (i := i) hr hδ fun h ↦ hx (hV h)
  have hUW := liface_uW_integrable hu hV (liface_W_cont (i := i)) fun x hx ↦
    (liface_W_zero hr hδ hx).1
  have hUW' := liface_uW_integrable hu hV (liface_W'_cont (i := i)) fun x hx ↦
    (liface_W_zero hr hδ hx).2
  set c : Vec d := (2 * r + δ) • basisVec i
  have hsub : ∫ x in V, u x * fderiv ℝ (lifaceTest y r δ) x (basisVec i) =
      ∫ x, (u x - u (x + c)) * lifaceW y r δ i x := by
    have h1 : ∀ x, u x * fderiv ℝ (lifaceTest y r δ) x (basisVec i) =
        u x * lifaceW y r δ i x - u x * lifaceW' y r δ i x := fun x ↦ by
      simp only [lifaceTest_fderiv, lifaceW, lifaceW', lifaceChi]
      ring
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [h1, (hz x hx).1, (hz x hx).2, mul_zero, sub_zero]), integral_congr_ae (Filter.Eventually.of_forall h1),
      integral_sub hUW hUW']
    have h2 : ∫ x, u x * lifaceW' y r δ i x = ∫ x, u (x + c) * lifaceW y r δ i x := by
      rw [← integral_add_right_eq_self (fun x ↦ u x * lifaceW' y r δ i x) c]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only [c, liface_W'_shift])
    rw [h2, ← integral_sub hUW]
    · simp only [sub_mul]
    · simpa only [c, liface_W'_shift] using hUW'.comp_add_right c
  rw [show ∫ x in V, g x * lifaceTest y r δ x =
      -∫ x in V, u x * fderiv ℝ (lifaceTest y r δ) x (basisVec i) by rw [hweak, neg_neg], hsub,
    ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- **The weak bound against the box test function.** If `|u(x) - u(x + (2r + δ) eᵢ)| ≤ K` for
a.e. `x` in the lower slab `{x ∈ closedBall y (r+δ) : xᵢ ≤ yᵢ - r}`, then
`|∫_V g φ_δ| ≤ K (2r + 2δ)^{d-1}`, for `g` the weak `i`-th derivative of `u` on `V`. -/
theorem liface_weak_bound {V : Set (Vec d)} {u g : Vec d → ℝ}
    (hw : HasWeakPartialDerivOn V i u g) (hu : IntegrableOn u V) (hr : 0 ≤ r) (hδ : 0 < δ)
    (hV : closedBall y (r + δ) ⊆ V) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ᵐ x ∂volume, x ∈ closedBall y (r + δ) → x i ≤ y i - r →
      |u x - u (x + (2 * r + δ) • basisVec i)| ≤ K) :
    |∫ x in V, g x * lifaceTest y r δ x| ≤ K * (2 * r + 2 * δ) ^ (d - 1) := by
  set c : Vec d := (2 * r + δ) • basisVec i
  have hint : Integrable (fun x ↦ K * lifaceW y r δ i x) := (liface_W_integrable hr hδ).const_mul K
  calc |∫ x in V, g x * lifaceTest y r δ x|
      = ‖∫ x, (u (x + c) - u x) * lifaceW y r δ i x‖ := by
        rw [liface_weak_identity hw hu hr hδ hV, Real.norm_eq_abs]
    _ ≤ ∫ x, K * lifaceW y r δ i x := by
        refine norm_integral_le_of_norm_le hint ?_
        filter_upwards [hb] with x hx
        by_cases h0 : lifaceW y r δ i x = 0
        · simp [h0]
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (liface_W_nonneg hr hδ x),
            abs_sub_comm]
          exact mul_le_mul_of_nonneg_right
            (hx (liface_W_support hr hδ (Or.inl h0)) (liface_W_mem_Icc hδ h0).2) (liface_W_nonneg hr hδ x)
    _ ≤ K * (2 * r + 2 * δ) ^ (d - 1) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (liface_integral_W hr hδ) hK

end LagrangianIntermittency
