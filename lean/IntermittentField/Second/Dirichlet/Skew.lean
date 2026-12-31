module

public import IntermittentField.Second.Dirichlet.Proj

/-! # The skew identity (e.second.skew)

`sections/10-second.tex:9-10`: for antisymmetric `T ∈ C²` and `z ∈ H¹₀(D)`, `∇·(T∇z) = (∇·T)·∇z = ∇·((∇·T) z)` in
`H^{-1}(D)`. Proof: for smooth compactly supported `z` and `v`, integration by parts and `T_{la} = −T_{al}`,
`∂_l∂_a v = ∂_a∂_l v` give `Σ ∫ T_{la} ∂_a z ∂_l v = ∫ z (∇·T)·∇v`; both sides are continuous in `z` and `v` for the
`H¹₀` topology (`sodir_tendsto_integral_mul`: `L²` duality), so the identity passes to `z, v ∈ H¹₀(D)` by the
approximating sequences of `H10Function`. Hence `T∇z` and `z ∇·T` have the same pairings with `∇H¹₀(D)` and the same
Dirichlet response (`sodir_eq_of_pairing`).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling
open scoped RealInnerProductSpace Matrix Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The partial derivative `∂_e f`. -/
abbrev sodirPd (f : Vec d → ℝ) (e : Fin d) (x : Vec d) : ℝ := fderiv ℝ f x (Pi.single e 1)

/-- `∂_e f` is continuous for `f ∈ C¹`. -/
theorem sodir_continuous_pd {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (e : Fin d) :
    Continuous (sodirPd f e) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- `∂_e f` is `Cⁿ` for `f ∈ Cⁿ⁺¹`. -/
theorem sodir_contDiff_pd {f : Vec d → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) (e : Fin d) :
    ContDiff ℝ n (sodirPd f e) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

/-- Integration by parts for one pair `(l, a)`. -/
theorem sodir_ibp {c ψ φ : Vec d → ℝ} (hc : ContDiff ℝ 1 c) (hψ : ContDiff ℝ 2 ψ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (l a : Fin d) :
    ∫ x, c x * sodirPd ψ l x * sodirPd φ a x =
      -∫ x, φ x * (sodirPd c a x * sodirPd ψ l x + c x * sodirPd (sodirPd ψ l) a x) := by
  have hpψ : ContDiff ℝ 1 (sodirPd ψ l) := sodir_contDiff_pd (n := 1) hψ l
  have hf : ContDiff ℝ 1 (fun x ↦ c x * sodirPd ψ l x) := hc.mul hpψ
  have hfd : ∀ x, fderiv ℝ (fun x ↦ c x * sodirPd ψ l x) x (Pi.single a 1) =
      sodirPd c a x * sodirPd ψ l x + c x * sodirPd (sodirPd ψ l) a x := by
    intro x
    rw [fderiv_fun_mul (hc.differentiable one_ne_zero x) (hpψ.differentiable one_ne_zero x)]
    simp only [sodirPd, add_apply, smul_apply, smul_eq_mul]
    ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x ↦ c x * sodirPd ψ l x) (g := φ) (v := Pi.single a 1) ?_ ?_ ?_
    (fun x _ ↦ hf.differentiable one_ne_zero x) (fun x _ ↦ hφ.differentiable one_ne_zero x)
  · simp only [hfd] at key
    simpa only [mul_comm (φ _)] using key
  · exact Continuous.integrable_of_hasCompactSupport
      (sodir_continuous_pd hf a |>.mul hφ.continuous) hφc.mul_left
  · exact Continuous.integrable_of_hasCompactSupport
      (hf.continuous.mul (sodir_continuous_pd hφ a)) (hφc.fderiv_apply ℝ _).mul_left
  · exact Continuous.integrable_of_hasCompactSupport (hf.continuous.mul hφ.continuous) hφc.mul_left

/-- The entries of a `Cⁿ` matrix field are `Cⁿ`. -/
theorem sodir_entry_contDiff {n : ℕ∞} {T : Vec d → Mat d} (hT : ContDiff ℝ n T) (l a : Fin d) :
    ContDiff ℝ n (fun y ↦ T y l a) :=
  (contDiff_pi.1 ((contDiff_pi.1 hT) l)) a

/-- `∂_a ∂_l ψ` as the second Fréchet derivative applied to `(e_a, e_l)`. -/
theorem sodir_pd_pd {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 2 ψ) (l a : Fin d) (x : Vec d) :
    sodirPd (sodirPd ψ l) a x = fderiv ℝ (fderiv ℝ ψ) x (Pi.single a 1) (Pi.single l 1) := by
  have h : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  simp only [sodirPd]
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

/-- Symmetry of second partial derivatives of a `C²` function. -/
theorem sodir_pd_pd_symm {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 2 ψ) (l a : Fin d) (x : Vec d) :
    sodirPd (sodirPd ψ l) a x = sodirPd (sodirPd ψ a) l x := by
  rw [sodir_pd_pd hψ, sodir_pd_pd hψ]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- The smooth identity: for antisymmetric `C²` `T`, `φ ∈ C¹_c`, `ψ ∈ C²`,
`Σ_{l,a} ∫ T_{la} ∂_lψ ∂_aφ = Σ_a ∫ φ (∂·T)_a ∂_aψ`. -/
private theorem sodir_smooth {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T)
    (hskew : ∀ x, (T x).transpose = -T x) {φ ψ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ 2 ψ) :
    ∑ l, ∑ a, ∫ x, T x l a * sodirPd ψ l x * sodirPd φ a x =
      ∫ x, φ x * ∑ a, (∑ l, sodirPd (fun y ↦ T y l a) l x) * sodirPd ψ a x := by
  have hTe (l a : Fin d) : ContDiff ℝ 2 (fun y ↦ T y l a) := sodir_entry_contDiff hT l a
  have hsk (l a : Fin d) : (fun y ↦ T y a l) = fun y ↦ -T y l a := by
    funext y
    have := congrFun (congrFun (hskew y) l) a
    simpa using this
  have hpsk (l a e : Fin d) (x : Vec d) :
      sodirPd (fun y ↦ T y a l) e x = -sodirPd (fun y ↦ T y l a) e x := by
    rw [hsk l a]
    simp only [sodirPd, fderiv_fun_neg, neg_apply]
  have hcont (l a : Fin d) (e : Fin d) : Continuous (sodirPd (fun y ↦ T y l a) e) :=
    sodir_continuous_pd ((hTe l a).of_le (by norm_num)) e
  have hpψ (l : Fin d) : ContDiff ℝ 1 (sodirPd ψ l) := sodir_contDiff_pd (n := 1) hψ l
  have hH (l a : Fin d) : Continuous (sodirPd (sodirPd ψ l) a) := sodir_continuous_pd (hpψ l) a
  have e1 (l a : Fin d) : ∫ x, T x l a * sodirPd ψ l x * sodirPd φ a x =
      -∫ x, φ x * (sodirPd (fun y ↦ T y l a) a x * sodirPd ψ l x +
        T x l a * sodirPd (sodirPd ψ l) a x) :=
    sodir_ibp ((hTe l a).of_le (by norm_num)) hψ hφ hφc l a
  have hint (l a : Fin d) : Integrable (fun x ↦ φ x * (sodirPd (fun y ↦ T y l a) a x *
      sodirPd ψ l x + T x l a * sodirPd (sodirPd ψ l) a x)) :=
    Continuous.integrable_of_hasCompactSupport
      (hφ.continuous.mul ((hcont l a a).mul (sodir_continuous_pd (hψ.of_le (by norm_num)) l) |>.add
        ((hTe l a).continuous.mul (hH l a)))) hφc.mul_right
  simp only [e1, Finset.sum_neg_distrib]
  have hsum : ∀ l, ∑ a, ∫ x, φ x * (sodirPd (fun y ↦ T y l a) a x * sodirPd ψ l x +
        T x l a * sodirPd (sodirPd ψ l) a x) = ∫ x, ∑ a, φ x * (sodirPd (fun y ↦ T y l a) a x *
        sodirPd ψ l x + T x l a * sodirPd (sodirPd ψ l) a x) := fun l ↦
    (integral_finsetSum _ fun a _ ↦ hint l a).symm
  simp only [hsum]
  rw [← integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun a _ ↦ hint l a, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only
  have hB : ∑ l, ∑ a, T x l a * sodirPd (sodirPd ψ l) a x = 0 := by
    have h : ∑ l, ∑ a, T x l a * sodirPd (sodirPd ψ l) a x =
        -∑ l, ∑ a, T x l a * sodirPd (sodirPd ψ l) a x := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : T x j i = -T x i j := by
        have := congrFun (congrFun (hskew x) i) j
        simpa using this
      rw [h1, sodir_pd_pd_symm hψ j i x]
      ring
    linarith
  have hA : ∑ l, ∑ a, sodirPd (fun y ↦ T y l a) a x * sodirPd ψ l x =
      -∑ a, (∑ l, sodirPd (fun y ↦ T y l a) l x) * sodirPd ψ a x := by
    simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpsk j i j x]
    ring
  simp only [← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [hA, hB]
  ring

/-- `L²` duality: `p_n → q` in `L²(μ)` implies `∫ h p_n → ∫ h q` for `h ∈ L²(μ)`. -/
theorem sodir_tendsto_integral_mul {μ : Measure (Vec d)} {h q : Vec d → ℝ}
    {p : ℕ → Vec d → ℝ} (hh : MemLp h 2 μ) (hp : ∀ n, MemLp (p n) 2 μ) (hq : MemLp q 2 μ)
    (hlim : Filter.Tendsto (fun n ↦ eLpNorm (fun x ↦ p n x - q x) 2 μ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∫ x, h x * p n x ∂μ) Filter.atTop (nhds (∫ x, h x * q x ∂μ)) := by
  have key (n : ℕ) : |(∫ x, h x * p n x ∂μ) - ∫ x, h x * q x ∂μ| ≤
      (eLpNorm h 2 μ).toReal * (eLpNorm (fun x ↦ p n x - q x) 2 μ).toReal := by
    have hE : MemLp (fun x ↦ p n x - q x) 2 μ := (hp n).sub hq
    have h1 : (∫ x, h x * p n x ∂μ) - ∫ x, h x * q x ∂μ = ⟪hh.toLp h, hE.toLp _⟫ := by
      have i1 : Integrable (fun x ↦ h x * p n x) μ := hh.integrable_mul (hp n)
      have i2 : Integrable (fun x ↦ h x * q x) μ := hh.integrable_mul hq
      rw [L2.inner_def, ← integral_sub i1 i2]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp, hE.coeFn_toLp] with x h2 h3
      simp [h2, h3, mul_sub, mul_comm]
    rw [h1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    simp only [Lp.norm_toLp]
    exact le_rfl
  have h0 : Filter.Tendsto (fun n ↦ (eLpNorm h 2 μ).toReal *
      (eLpNorm (fun x ↦ p n x - q x) 2 μ).toReal) Filter.atTop (nhds 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simpa using this.const_mul (eLpNorm h 2 μ).toReal
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h0)
  exact key n

private theorem sodir_memLp_top {F : Vec d → ℝ} (hF : Continuous F) :
    MemLp F ⊤ (volume.restrict (cube (0 : Vec d) 0)) := by
  obtain ⟨C, hC⟩ := (((cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure).image hF).isBounded.exists_norm_le
  exact memLp_top_of_bound hF.aestronglyMeasurable C
    ((ae_restrict_iff' (cube_isDomain (0 : Vec d) 0).1.measurableSet).2
      (Filter.Eventually.of_forall fun x hx ↦ hC _ ⟨x, subset_closure hx, rfl⟩))

/-- Pairing of an `L²(D)` function with the `approx` sequence of an `H10Function` converges to the pairing with its value. -/
theorem sodir_lim_val (w : H10Function (cube (0 : Vec d) 0)) {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict (cube (0 : Vec d) 0))) :
    Filter.Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, h x * w.approx n x) Filter.atTop
      (nhds (∫ x in cube (0 : Vec d) 0, h x * w.toFun x)) :=
  sodir_tendsto_integral_mul hh (fun n ↦ sodir_memLp_of_continuous (w.approx_smooth n).continuous)
    w.memL2 w.tendsto_approx

/-- Pairing of an `L²(D)` function with the gradients of the `approx` sequence of an `H10Function` converges to the pairing with its gradient. -/
theorem sodir_lim_grad (w : H10Function (cube (0 : Vec d) 0)) (i : Fin d) {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict (cube (0 : Vec d) 0))) :
    Filter.Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, h x * sodirPd (w.approx n) i x)
      Filter.atTop (nhds (∫ x in cube (0 : Vec d) 0, h x * w.grad x i)) :=
  sodir_tendsto_integral_mul hh (fun n ↦ sodir_memLp_of_continuous
    (sodir_continuous_pd ((w.approx_smooth n).of_le (by exact_mod_cast le_top)) i))
    (w.gradMemL2 i) (w.tendsto_approx_grad i)

/-- Stage 1 (pass `φ_n → z`): for `ψ ∈ C²`, `Σ_{l,a} ∫_D T_{la} ∂_lψ ∂_a z = ∫_D z Σ_a (∂·T)_a ∂_aψ`. -/
private theorem sodir_stage1 {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T)
    (hskew : ∀ x, (T x).transpose = -T x) (z : H10Function (cube (0 : Vec d) 0)) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ 2 ψ) :
    ∑ l, ∑ a, ∫ x in cube (0 : Vec d) 0, (T x l a * sodirPd ψ l x) * z.grad x a =
      ∫ x in cube (0 : Vec d) 0,
        (∑ a, (∑ l, sodirPd (fun y ↦ T y l a) l x) * sodirPd ψ a x) * z.toFun x := by
  have hTe (l a : Fin d) : ContDiff ℝ 2 (fun y ↦ T y l a) := sodir_entry_contDiff hT l a
  have hcont (l a e : Fin d) : Continuous (sodirPd (fun y ↦ T y l a) e) :=
    sodir_continuous_pd ((hTe l a).of_le (by norm_num)) e
  have hpψ (l : Fin d) : Continuous (sodirPd ψ l) :=
    sodir_continuous_pd (hψ.of_le (by norm_num)) l
  have hmain (n : ℕ) : ∑ l, ∑ a, ∫ x in cube (0 : Vec d) 0,
      (T x l a * sodirPd ψ l x) * sodirPd (z.approx n) a x =
      ∫ x in cube (0 : Vec d) 0, (∑ a, (∑ l, sodirPd (fun y ↦ T y l a) l x) * sodirPd ψ a x) *
        z.approx n x := by
    have h := sodir_smooth hT hskew ((z.approx_smooth n).of_le (by exact_mod_cast le_top))
      (z.approx_hasCompactSupport n) hψ
    have h0 (x : Vec d) (hx : x ∉ cube (0 : Vec d) 0) :
        z.approx n x = 0 ∧ ∀ a, sodirPd (z.approx n) a x = 0 := by
      have hx' : x ∉ tsupport (z.approx n) := fun h ↦ hx (z.approx_support_subset n h)
      exact ⟨image_eq_zero_of_notMem_tsupport hx', fun a ↦ by
        simp [sodirPd, fderiv_of_notMem_tsupport ℝ hx']⟩
    have eL (l a : Fin d) : ∫ x in cube (0 : Vec d) 0,
        T x l a * sodirPd ψ l x * sodirPd (z.approx n) a x =
        ∫ x, T x l a * sodirPd ψ l x * sodirPd (z.approx n) a x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [(h0 x hx).2 a]
    have eR : ∫ x in cube (0 : Vec d) 0, (∑ a, (∑ l, sodirPd (fun y ↦ T y l a) l x) *
        sodirPd ψ a x) * z.approx n x = ∫ x, z.approx n x * ∑ a, (∑ l,
          sodirPd (fun y ↦ T y l a) l x) * sodirPd ψ a x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [(h0 x hx).1]]
      simp_rw [mul_comm]
    rw [eR]
    simpa only [eL] using h
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun l _ ↦ tendsto_finsetSum _ fun a _ ↦
    sodir_lim_grad z a (sodir_memLp_of_continuous ((hTe l a).continuous.mul (hpψ l)))) ?_
  simp only [hmain]
  exact sodir_lim_val z (sodir_memLp_of_continuous (continuous_finsetSum _ fun a _ ↦
    (continuous_finsetSum _ fun l _ ↦ hcont l a l).mul (hpψ a)))

private theorem sodir_memLp_L {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T)
    (z : H10Function (cube (0 : Vec d) 0)) (l a : Fin d) :
    MemLp (fun x ↦ T x l a * z.grad x a) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
  (sodir_memLp_top (sodir_entry_contDiff hT l a).continuous).mul (z.gradMemL2 a)

private theorem sodir_memLp_R {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T)
    (z : H10Function (cube (0 : Vec d) 0)) (a : Fin d) :
    MemLp (fun x ↦ (∑ l, sodirPd (fun y ↦ T y l a) l x) * z.toFun x) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
  (sodir_memLp_top (continuous_finsetSum _ fun l _ ↦
    sodir_continuous_pd (((sodir_entry_contDiff hT l a)).of_le (by norm_num)) l)).mul z.memL2

/-- Stage 2 (pass `ψ_m → w`): the pairing identity for `z, w ∈ H¹₀(D)`, coordinatewise. -/
private theorem sodir_stage2 {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T)
    (hskew : ∀ x, (T x).transpose = -T x) (z w : H10Function (cube (0 : Vec d) 0)) :
    ∑ l, ∑ a, ∫ x in cube (0 : Vec d) 0, (T x l a * z.grad x a) * w.grad x l =
      ∑ a, ∫ x in cube (0 : Vec d) 0,
        ((∑ l, sodirPd (fun y ↦ T y l a) l x) * z.toFun x) * w.grad x a := by
  have hTe (l a : Fin d) : ContDiff ℝ 2 (fun y ↦ T y l a) := sodir_entry_contDiff hT l a
  have hL := sodir_memLp_L hT z
  have hR := sodir_memLp_R hT z
  have hm (m : ℕ) : ∑ l, ∑ a, ∫ x in cube (0 : Vec d) 0,
      (T x l a * z.grad x a) * sodirPd (w.approx m) l x =
      ∑ a, ∫ x in cube (0 : Vec d) 0,
        ((∑ l, sodirPd (fun y ↦ T y l a) l x) * z.toFun x) * sodirPd (w.approx m) a x := by
    have h := sodir_stage1 hT hskew z ((w.approx_smooth m).of_le (by simp))
    have hc (a : Fin d) : Continuous (sodirPd (w.approx m) a) :=
      sodir_continuous_pd ((w.approx_smooth m).of_le (by exact_mod_cast le_top)) a
    have hi (a : Fin d) : Integrable (fun x ↦ ((∑ l, sodirPd (fun y ↦ T y l a) l x) * z.toFun x) *
        sodirPd (w.approx m) a x) (volume.restrict (cube (0 : Vec d) 0)) :=
      (hR a).integrable_mul (sodir_memLp_of_continuous (hc a))
    calc _ = ∑ l, ∑ a, ∫ x in cube (0 : Vec d) 0,
          (T x l a * sodirPd (w.approx m) l x) * z.grad x a := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun a _ ↦
            integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only
          ring
      _ = _ := h
      _ = _ := by
          rw [← integral_finsetSum _ fun a _ ↦ hi a]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          show (∑ a, (∑ l, sodirPd (fun y ↦ T y l a) l x) * sodirPd (w.approx m) a x) * z.toFun x = _
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun l _ ↦ tendsto_finsetSum _ fun a _ ↦
    sodir_lim_grad w l (hL l a)) ?_
  simp only [hm]
  exact tendsto_finsetSum _ fun a _ ↦ sodir_lim_grad w a (hR a)

/-- The skew identity (e.second.skew), paired with `∇H¹₀(D)`: for antisymmetric `T ∈ C²`,
`∫_D (T∇z)·∇w = ∫_D z (∇·T)·∇w` for `z, w ∈ H¹₀(D)`, where `(∇·T)_a = Σ_l ∂_l T_{la}`. -/
theorem sodir_skew_pairing {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T)
    (hskew : ∀ x, (T x).transpose = -T x) (z w : H10Function (cube (0 : Vec d) 0)) :
    ∫ x in cube (0 : Vec d) 0, vecDot (T x *ᵥ z.toH1Function.grad x) (w.toH1Function.grad x) =
      ∫ x in cube (0 : Vec d) 0, vecDot (z.toH1Function.toFun x •
        fun a ↦ ∑ l, fderiv ℝ (fun y ↦ T y l a) x (Pi.single l 1)) (w.toH1Function.grad x) := by
  have e1 (x : Vec d) : vecDot (T x *ᵥ z.grad x) (w.grad x) =
      ∑ l, ∑ a, (T x l a * z.grad x a) * w.grad x l := by
    simp only [vecDot, Matrix.mulVec, dotProduct, Finset.sum_mul]
  have e2 (x : Vec d) : vecDot (z.toFun x • fun a ↦ ∑ l, fderiv ℝ (fun y ↦ T y l a) x (Pi.single l 1))
      (w.grad x) = ∑ a, ((∑ l, sodirPd (fun y ↦ T y l a) l x) * z.toFun x) * w.grad x a := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, sodirPd]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp only [e1, e2]
  have iL (l a : Fin d) : Integrable (fun x ↦ T x l a * z.grad x a * w.grad x l)
      (volume.restrict (cube (0 : Vec d) 0)) :=
    (sodir_memLp_L hT z l a).integrable_mul (w.gradMemL2 l)
  have iR (a : Fin d) : Integrable (fun x ↦ (∑ l, sodirPd (fun y ↦ T y l a) l x) * z.toFun x *
      w.grad x a) (volume.restrict (cube (0 : Vec d) 0)) :=
    (sodir_memLp_R hT z a).integrable_mul (w.gradMemL2 a)
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun a _ ↦ iL l a,
    integral_finsetSum _ fun a _ ↦ iR a]
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ integral_finsetSum _ fun a _ ↦ iL l a) ?_
  exact sodir_stage2 hT hskew z w

/-- (e.second.skew) through the Dirichlet operator: for antisymmetric `T ∈ C²` and `z ∈ H¹₀(D)`,
`∇𝓡(T∇z) = ∇𝓡(z ∇·T)`, i.e. `∇·(T∇z) = ∇·((∇·T) z)` in `H^{-1}(D)`. -/
theorem sodir_skew [NeZero d] (T : Vec d → Mat d) (hT : ContDiff ℝ 2 T)
    (hskew : ∀ x, (T x).transpose = -T x) (z : H10Function (cube (0 : Vec d) 0)) :
    shellResponseGrad (fun x ↦ T x *ᵥ z.toH1Function.grad x) =
      shellResponseGrad (fun x ↦ z.toH1Function.toFun x •
        fun a ↦ ∑ l, fderiv ℝ (fun y ↦ T y l a) x (Pi.single l 1)) := by
  refine sodir_eq_of_pairing ?_ ?_ fun w ↦ sodir_skew_pairing hT hskew z w
  · refine memLp_pi_iff.2 fun l ↦ ?_
    simpa [Matrix.mulVec, dotProduct] using
      memLp_finsetSum (Finset.univ : Finset (Fin d)) fun a _ ↦ sodir_memLp_L hT z l a
  · refine memLp_pi_iff.2 fun a ↦ ?_
    simpa [sodirPd, mul_comm] using sodir_memLp_R hT z a

end

end IntermittentField
