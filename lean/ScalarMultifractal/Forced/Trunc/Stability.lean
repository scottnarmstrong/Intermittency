module

public import SpontaneousStochasticity.Interfaces.Energyform
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.Bounds
import SpontaneousStochasticity.Energyform.Uniqueness
import SpontaneousStochasticity.Energyform.WeakCompactness
import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.Viscous.Data.Series

/-!
# Stability of the viscous resolvent under locally uniform convergence of the stream

`sections/14-forced.tex:9-19`. If the streams of regular samples `j_i` converge locally uniformly to
the stream of `j`, then for fixed `ν > 0`, `λ > 0` and `f ∈ L²(ℝ^d)` the viscous resolvents converge
in `H¹(ℝ^d)`: the functions and their gradients converge in `L²(ℝ^d)`. The energy bound does not
depend on the stream, so there are weak limits; they solve the limit equation, whose solution is
unique; and the energy identity gives strong convergence.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped Distributions

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The flux of an `L²` gradient tested with a smooth function of compact support is integrable. -/
private theorem integrable_flux_test {a : Vec d → Mat d} (ha : Continuous a)
    (v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (φ : 𝓓((⊤ : Opens (Vec d)), ℝ))
      :
    Integrable fun x ↦ vecDot (matVecMul (a x) (WithLp.ofLp (v x))) fun i ↦
      fderiv ℝ φ x (basisVec i) := by
  simp only [vecDot, matVecMul, Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
  have hv : MemLp (fun x ↦ v x k) 2 (volume : Measure (Vec d)) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' (Lp.memLp v)
  have hg : MemLp (fun x ↦ a x i k * fderiv ℝ φ x (basisVec i)) 2 (volume : Measure (Vec d)) :=
    ((ha.matrix_elem i k).mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const)).memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ
        (basisVec i)).mul_left
  exact (hv.integrable_mul hg).congr (.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)

/-- `|v · Aᵀ g| ≤ ε d (|v|² + |g|²)` if the entries of `A` are at most `ε`. -/
private theorem abs_flux_le {A : Mat d} {ε : ℝ} (hA : ∀ i k, |A i k| ≤ ε) (v g : Vec d) :
    |vecDot (matVecMul A v) g| ≤ ε * (d * (∑ k, v k ^ 2 + ∑ i, g i ^ 2)) := by
  simp only [vecDot, matVecMul, Finset.sum_mul]
  have h (i k : Fin d) : |A i k * v k * g i| ≤ ε * (v k ^ 2 + g i ^ 2) := by
    rw [mul_assoc, abs_mul]
    refine mul_le_mul (hA i k) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    rw [abs_mul, ← sq_abs (v k), ← sq_abs (g i)]
    linarith only [sq_nonneg (|v k| - |g i|), sq_nonneg |v k|, sq_nonneg |g i|]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ h i k)).trans_eq ?_)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,
    nsmul_eq_mul]
  ring

open scoped Matrix.Norms.Elementwise in
/-- For gradients bounded in `L²`, the tested fluxes of two fields differ by `o(1)` if the fields
converge locally uniformly. -/
private theorem tendsto_flux_sub {ι : Type*} {l : Filter ι} {a : ι → Vec d → Mat d}
    {b : Vec d → Mat d}
    (ha : ∀ i, Continuous (a i)) (hb : Continuous b) (hab : TendstoLocallyUniformly a b l)
    (c : Mat d)
    (v : ι → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) {M : ℝ}
    (hv : ∀ i, ‖v i‖ ^ 2 ≤ M)
    (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    Tendsto (fun i ↦ (∫ x, vecDot (matVecMul (c + a i x) (WithLp.ofLp (v i x))) fun k ↦
      fderiv ℝ φ x (basisVec k)) -
      ∫ x, vecDot (matVecMul (c + b x) (WithLp.ofLp (v i x))) fun k ↦ fderiv ℝ φ x (basisVec k)) l
        (𝓝 0) := by
  let g (x : Vec d) : Vec d := fun k ↦ fderiv ℝ φ x (basisVec k)
  have hg : Integrable fun x ↦ ∑ k, g x k ^ 2 := integrable_finsetSum _ fun k _ ↦
    (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply ℝ (basisVec k))).integrable_sq
  have hvi (i : ι) : Integrable (fun x ↦ ∑ k, v i x k ^ 2) ∧ ∫ x, ∑ k, v i x k ^ 2 = ‖v i‖ ^ 2 := by
    have he (x : Vec d) : ∑ k, v i x k ^ 2 = ‖v i x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
    simp only [he]
    refine ⟨(Lp.memLp (v i)).integrable_norm_pow two_ne_zero, ?_⟩
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
  set C := d * (M + ∫ x, ∑ k, g x k ^ 2) with hC
  have hCb (i : ι) : d * (‖v i‖ ^ 2 + ∫ x, ∑ k, g x k ^ 2) ≤ C := by
    rw [hC]; gcongr; exact hv i
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (|C| + 1) := by positivity
  have hK := tendstoLocallyUniformly_iff_forall_isCompact.1 hab _ φ.hasCompactSupport.isCompact
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hK _ hδ] with i hi
  rw [dist_zero_right,
    ← integral_sub (integrable_flux_test (a := fun x ↦ c + a i x) (continuous_const.add (ha i)) _ φ)
    (integrable_flux_test (a := fun x ↦ c + b x) (continuous_const.add hb) _ φ)]
  have hle :=
    norm_integral_le_of_norm_le (((hvi i).1.add hg).const_mul (d : ℝ) |>.const_mul (ε / (|C| + 1)))
    (.of_forall fun x ↦ (?_ : ‖vecDot (matVecMul (c + a i x) (WithLp.ofLp (v i x))) (g x) -
      vecDot (matVecMul (c + b x) (WithLp.ofLp (v i x))) (g x)‖ ≤ _))
  · refine hle.trans_lt ?_
    rw [integral_const_mul, integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (hvi i).1 hg, (hvi i).2, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (((hCb i).trans (le_abs_self C)).trans_lt (lt_add_one _)) hε
  · have hsub : vecDot (matVecMul (c + a i x) (WithLp.ofLp (v i x))) (g x) -
        vecDot (matVecMul (c + b x) (WithLp.ofLp (v i x))) (g x) =
        vecDot (matVecMul (a i x - b x) (WithLp.ofLp (v i x))) (g x) := by
      rw [← add_sub_add_left_eq_sub (a i x) (b x) c]
      simp only [vecDot, matVecMul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport φ
    · refine abs_flux_le (fun p q ↦ ?_) _ _
      rw [← Real.norm_eq_abs]
      refine (Matrix.norm_entry_le_entrywise_sup_norm _).trans ?_
      rw [← dist_eq_norm, dist_comm]
      exact (hi x hx).le
    · have hgx : g x = 0 := funext fun k ↦ by
        change fderiv ℝ φ x (basisVec k) = 0
        rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, zero_apply]
      rw [hgx, vecDot_zero_right, abs_zero]
      simp only [Pi.add_apply]
      positivity

/-- The classes of `L²` in the graph of the gradient of a viscous resolvent. -/
private theorem exists_toScalarL2_viscousResolvent {γ : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32}
    {j : OmegaReg d γ}
    {ν : {v : ℝ // 0 < v}} {lam : ℝ} {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) :
    ∃ W : H1Function (Set.univ : Set (Vec d)), W.toScalarL2 = u.1 ∧
      W.gradToHilbertVectorL2 = Energyform.wholeGradientIso.symm u.2 := by
  obtain ⟨W, hW, hWg⟩ := exists_h1Function_viscousResolvent hu
  refine ⟨W, Lp.ext (W.coeFn_toScalarL2.trans (.of_eq hW)),
    Lp.ext (W.coeFn_gradToHilbertVectorL2.trans ?_)⟩
  have h := Energyform.wholeGradientIso_ae (Energyform.wholeGradientIso.symm u.2)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [hWg]
  exact ae_restrict_of_ae h

/-- **Stability of the viscous resolvent.** If the streams of the samples `j_i` converge locally
uniformly to the stream of `j`, the viscous resolvents of `f` and their gradients converge in
`L²(ℝ^d)`. -/
theorem tendsto_viscousResolvent_of_stream (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {j : ι → OmegaReg d γ} {j₀ : OmegaReg d γ}
    (hj : TendstoLocallyUniformly (fun i ↦ anchoredStream hγ (j i)) (anchoredStream hγ j₀) l)
    (ν : {v : ℝ // 0 < v}) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    {w : ι → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hw : ∀ i, isWholeSpaceWeakResolvent hγ (j i) ν lam f (w i))
    (hu : isWholeSpaceWeakResolvent hγ j₀ ν lam f u) :
    Tendsto w l (𝓝 u) := by
  have hν := ν.2
  -- the bounds of the energy identity, which do not depend on the stream
  obtain ⟨D, hD⟩ : ∃ D, ∀ i, ‖(w i).2‖ ^ 2 ≤ D := ⟨ν.1⁻¹ * ((4 * lam)⁻¹ * ‖f‖ ^ 2), fun i ↦
    (le_inv_mul_iff₀ hν).2 (viscousResolvent_bounds hd hγ (j i) ν hlam f (w i) (hw i)).2.1⟩
  have henergy {j : OmegaReg d γ} {v : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
      (hv : isWholeSpaceWeakResolvent hγ j ν lam f v) :
      lam * ‖v.1‖ ^ 2 + ν.1 * ‖v.2‖ ^ 2 = inner ℝ f v.1 :=
    (viscousResolvent_bounds hd hγ j ν hlam f v hv).1.trans
      (setIntegral_univ.symm.trans (scalarInner_eq_integral _ _).symm)
  refine tendsto_of_subseq_tendsto fun s hs ↦ ?_
  -- a weak limit along a subsequence
  choose W hW₁ hW₂ using fun n ↦ exists_toScalarL2_viscousResolvent (hw (s n))
  obtain ⟨V, σ, hσ, hV⟩ := Energyform.exists_energyform_h1_weakSubsequence W (lam⁻¹ * ‖f‖) (√D)
    (fun n ↦ (congrArg norm (hW₁ n)).trans_le (viscousResolvent_norm_le hd hlam (hw (s n))))
    (fun n ↦ by
      rw [hW₂ n, LinearIsometryEquiv.norm_map]
      exact Real.le_sqrt_of_sq_le (hD _))
  -- the pairs are used only through the equations for their components
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ScalarL2 (Set.univ : Set (Vec d)) × HilbertVectorL2 Set.univ,
      ∀ n, Z n = ((W n).toScalarL2, (W n).gradToHilbertVectorL2) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ScalarL2 (Set.univ : Set (Vec d)) × HilbertVectorL2 Set.univ,
      z = (V.toScalarL2, V.gradToHilbertVectorL2) := ⟨_, rfl⟩
  have hZ₁ (n) : (Z n).1 = (w (s n)).1 := (congrArg Prod.fst (hZ n)).trans (hW₁ n)
  have hZ₂ (n) : (Z n).2 = Energyform.wholeGradientIso.symm (w (s n)).2 :=
    (congrArg Prod.snd (hZ n)).trans (hW₂ n)
  have hZ₂' (n) : Energyform.wholeGradientIso (Z n).2 = (w (s n)).2 :=
    (congrArg Energyform.wholeGradientIso (hZ₂ n)).trans
      (Energyform.wholeGradientIso.apply_symm_apply _)
  simp only [← hZ, ← hz] at hV
  have hsσ : Tendsto (fun n ↦ s (σ n)) atTop l := hs.comp hσ.tendsto_atTop
  -- the weak limit solves the limit equation, so it is `u`
  have hzu : (z.1, Energyform.wholeGradientIso z.2) = u := by
    refine Energyform.dissResolvent_unique hd hlam
      ((Energyform.wholeWeakResolvent_iff_tests hγ j₀ ν lam f z).2
        ⟨hz ▸ h1_pair_mem_h1GraphClosedSubmodule V, fun φ ↦ ?_⟩) hu
    refine tendsto_nhds_unique (hV (Energyform.energyform_testCLM hγ j₀ ν lam φ)) ?_
    have hlim := tendsto_flux_sub (fun n ↦ Viscous.anchoredStream_continuous hγ (j (s (σ n))))
      (Viscous.anchoredStream_continuous hγ j₀)
      (fun U hU x ↦ let ⟨t, ht, h⟩ := hj U hU x; ⟨t, ht, hsσ.eventually h⟩) (ν.1 • 1)
      (fun n ↦ (w (s (σ n))).2) (fun n ↦ hD _) φ
    rw [← sub_zero (inner ℝ f _)]
    refine (tendsto_const_nhds.sub hlim).congr fun n ↦ ?_
    have h := (hw (s (σ n))).2 φ
    rw [Energyform.energyform_testCLM_apply, Energyform.energyform_testL2_pairing, ← h, hZ₁, hZ₂']
    ring
  obtain ⟨hz₁, hz₂⟩ := Prod.mk.inj (hzu.trans (Prod.mk.eta (p := u)).symm)
  have hz₂' : z.2 = Energyform.wholeGradientIso.symm u.2 :=
    (Energyform.wholeGradientIso.symm_apply_apply z.2).symm.trans
      (congrArg Energyform.wholeGradientIso.symm hz₂)
  have h₁ (y : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
      Tendsto (fun n ↦ inner ℝ y (w (s (σ n))).1) atTop (𝓝 (inner ℝ y u.1)) := by
    simp only [← hZ₁, ← hz₁]
    exact hV ((innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ _ _))
  have h₂ : Tendsto (fun n ↦ inner ℝ u.2 (w (s (σ n))).2) atTop (𝓝 (inner ℝ u.2 u.2)) := by
    have hin (x y : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :=
      Energyform.wholeGradientIso.symm.inner_map_map x y
    simp only [← hin u.2, ← hZ₂, ← hz₂']
    exact hV ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ _ _))
  -- the energy of the difference tends to zero
  have hE : Tendsto (fun n ↦ lam * ‖(w (s (σ n))).1 - u.1‖ ^ 2 + ν.1 * ‖(w (s (σ n))).2 -
    u.2‖ ^ 2) atTop (𝓝 0) := by
    have h := (((h₁ f).add_const (inner ℝ f u.1)).sub ((h₁ u.1).const_mul (2 * lam))).sub
      (h₂.const_mul (2 * ν.1))
    have h0 : inner ℝ f u.1 + inner ℝ f u.1 - 2 * lam * inner ℝ u.1 u.1 - 2 * ν.1 *
      inner ℝ u.2 u.2 = 0 := by
      rw [← henergy hu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    rw [h0] at h
    refine h.congr fun n ↦ ?_
    rw [← henergy (hw (s (σ n))), ← henergy hu, norm_sub_sq_real, norm_sub_sq_real,
      real_inner_comm u.1,
      real_inner_comm u.2]
    ring
  have hsq {E : Type} [NormedAddCommGroup E] {y : ℕ → E} {z : E} {c : ℝ} (hc : 0 < c)
      (hy : ∀ n, c * ‖y n - z‖ ^ 2 ≤
        lam * ‖(w (s (σ n))).1 - u.1‖ ^ 2 + ν.1 * ‖(w (s (σ n))).2 - u.2‖ ^ 2) : Tendsto y atTop
          (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ (le_inv_mul_iff₀ hc).2 (hy n))
      (by simpa only [mul_zero] using hE.const_mul c⁻¹)).sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  have hw₁ : Tendsto (fun n ↦ (w (s (σ n))).1) atTop (𝓝 u.1) :=
    hsq hlam fun n ↦ le_add_of_nonneg_right (by positivity)
  have hw₂ : Tendsto (fun n ↦ (w (s (σ n))).2) atTop (𝓝 u.2) :=
    hsq hν fun n ↦ le_add_of_nonneg_left (by positivity)
  exact ⟨σ, hw₁.prodMk_nhds hw₂⟩

end ScalarMultifractal.Forced
