module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Shell
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import AnomalousScaling.Root.Near.Family

/-!
# The radius `r_V(K)`

AZ `sections/07-root.tex:42-47, 268-275`: the neighbourhoods `N_a(V)` are open, convex and of
diameter at most `(2a+1)√d 3^c`; the size `‖K‖_(c)` on `N_{ρ_c+3}(V)` is controlled by the radius;
the radius of a constant field vanishes; and the radius of a finite sum of shells of scales above
`c` is at most `2 Σ_k 3^{-(1-γ)(k-c)} M_k(N_{ρ_c+3}(V))`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise Topology

namespace AnomalousScaling.Root

variable {d : ℕ}

/-! ### The neighbourhoods -/

private theorem rootNear_vecNorm_add_le (x y : Vec d) :
    vecNorm (x + y) ≤ vecNorm x + vecNorm y := by
  unfold vecNorm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

private theorem rootNear_vecNorm_smul (t : ℝ) (x : Vec d) : vecNorm (t • x) = |t| * vecNorm x := by
  unfold vecNorm
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem rootNear_continuous_vecNorm : Continuous (vecNorm : Vec d → ℝ) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)

theorem rootNear_isOpen_nbhd (V : Window d) (a : ℝ) : IsOpen (V.nbhd a) := by
  have : V.nbhd a = ⋃ w ∈ V.carrier,
      {x | vecNorm (x - w) < a * Real.sqrt d * (3 : ℝ) ^ V.scale} := by
    ext x
    simp [Window.nbhd]
  rw [this]
  exact isOpen_biUnion fun w _ ↦ isOpen_lt
    (rootNear_continuous_vecNorm.comp (continuous_id.sub continuous_const)) continuous_const

theorem rootNear_convex_nbhd (V : Window d) (a : ℝ) : Convex ℝ (V.nbhd a) := by
  have hcube : Convex ℝ (cube V.centre V.scale) := by
    intro p hp q hq s t hs ht hst
    refine rootNear_mem_cube_iff.2 fun i ↦ ?_
    have h := convex_ball (0 : ℝ) ((3 : ℝ) ^ V.scale / 2)
      (x := p i - V.centre i) (by simpa using rootNear_mem_cube_iff.1 hp i)
      (y := q i - V.centre i) (by simpa using rootNear_mem_cube_iff.1 hq i) hs ht hst
    have he : (s • p + t • q) i - V.centre i =
        s • (p i - V.centre i) + t • (q i - V.centre i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (V.centre i) * hst
    rw [he]
    simpa using h
  have hcar : Convex ℝ V.carrier :=
    hcube.linear_image (Matrix.mulVecLin (V.rot : Mat d))
  rintro x ⟨w, hw, hx⟩ y ⟨z, hz, hy⟩ s t hs ht hst
  refine ⟨_, hcar hw hz hs ht hst, ?_⟩
  have he : s • x + t • y - (s • w + t • z) = s • (x - w) + t • (y - z) := by module
  rw [he]
  refine (rootNear_vecNorm_add_le _ _).trans_lt ?_
  rw [rootNear_vecNorm_smul, rootNear_vecNorm_smul, abs_of_nonneg hs, abs_of_nonneg ht]
  have h := convex_Iio (𝕜 := ℝ) (a * Real.sqrt d * (3 : ℝ) ^ V.scale) hx hy hs ht hst
  simpa only [smul_eq_mul, Set.mem_Iio] using h

/-- The diameter of `N_a(V)` is at most `(2a+1)√d 3^c` (`07:268`). -/
theorem rootNear_vecNorm_sub_le_of_mem_nbhd (V : Window d) {a : ℝ} {x y : Vec d}
    (hx : x ∈ V.nbhd a) (hy : y ∈ V.nbhd a) :
    vecNorm (x - y) ≤ (2 * a + 1) * Real.sqrt d * (3 : ℝ) ^ V.scale := by
  obtain ⟨_, ⟨w, hw, rfl⟩, hxw⟩ := hx
  obtain ⟨_, ⟨z, hz, rfl⟩, hyz⟩ := hy
  have hwz : vecNorm (matVecMul (V.rot : Mat d) w - matVecMul (V.rot : Mat d) z) ≤
      Real.sqrt d * (3 : ℝ) ^ V.scale := by
    rw [show matVecMul (V.rot : Mat d) w - matVecMul (V.rot : Mat d) z =
      matVecMul (V.rot : Mat d) (w - z) from (Matrix.mulVec_sub _ _ _).symm,
      vecNorm_matVecMul_orthogonal V.rot.2]
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ V.scale := zpow_nonneg zero_le_three _
    refine (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).1 ?_
    rw [vecNorm_sq_eq_vecNormSq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    change ∑ i, (w - z) i * (w - z) i ≤ _
    refine le_trans (Finset.sum_le_sum (g := fun _ : Fin d ↦ ((3 : ℝ) ^ V.scale) ^ 2)
      fun i _ ↦ ?_) (by simp)
    have h1 := abs_lt.1 (rootNear_mem_cube_iff.1 hw i)
    have h2 := abs_lt.1 (rootNear_mem_cube_iff.1 hz i)
    rw [← pow_two]
    refine sq_le_sq' ?_ ?_ <;> simp only [Pi.sub_apply] <;>
      linarith only [h1.1, h1.2, h2.1, h2.2]
  have e : x - y = (x - matVecMul (V.rot : Mat d) w) +
      ((matVecMul (V.rot : Mat d) w - matVecMul (V.rot : Mat d) z) +
        -(y - matVecMul (V.rot : Mat d) z)) := by abel
  have hneg : ∀ v : Vec d, vecNorm (-v) = vecNorm v := fun v ↦ by
    rw [← neg_one_smul ℝ v, rootNear_vecNorm_smul, abs_neg, abs_one, one_mul]
  rw [e]
  refine (rootNear_vecNorm_add_le _ _).trans ((add_le_add le_rfl
    (rootNear_vecNorm_add_le _ _)).trans ?_)
  rw [hneg]
  linarith only [hxw, hyz, hwz]

theorem rootNear_isBounded_nbhd (V : Window d) (a : ℝ) : Bornology.IsBounded (V.nbhd a) := by
  rcases (V.nbhd a).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h]
    exact Bornology.isBounded_empty
  refine (Metric.isBounded_iff_subset_closedBall y).2
    ⟨(2 * a + 1) * Real.sqrt d * (3 : ℝ) ^ V.scale, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_vec_le_vecNorm _).trans (rootNear_vecNorm_sub_le_of_mem_nbhd V hx hy)

/-! ### The derivative norms -/

private theorem rootNear_norm24_le (D : Vec d →L[ℝ] Mat d) :
    Algsuperdiff.Frozen.Section24.matrixDerivativeNorm D ≤ matrixDerivativeNorm D := by
  refine csSup_le
    (Lipschitz.matrixDerivativeNorm_range_nonempty D) ?_
  rintro _ ⟨v, rfl⟩
  change Homogenization.Book.Ch02.matrixNorm (D v.1) ≤ _
  rw [Homogenization.Book.Ch02.matrixNorm_eq_matrixOperatorNorm]
  exact matrixOperatorNorm_apply_le_matrixDerivativeNorm D v.1 v.2

/-- The second derivative is bounded by the difference quotients of the first one. -/
private theorem rootNear_ofReal_secondDerivativeNorm_le {U : Set (Vec d)} (hU : IsOpen U)
    (K : Vec d → Mat d) {x : Vec d} (hx : x ∈ U) :
    ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
        (fderiv ℝ (fderiv ℝ K) x)) ≤
      ⨆ y ∈ U, ⨆ z ∈ U,
        ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K y - fderiv ℝ K z) / vecNorm (y - z)) := by
  set S := ⨆ y ∈ U, ⨆ z ∈ U,
    ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K y - fderiv ℝ K z) / vecNorm (y - z)) with hS
  by_cases hfin : S = ∞
  · rw [hfin]
    exact le_top
  refine ENNReal.ofReal_le_of_le_toReal (csSup_le
    (Lipschitz.matrixSecondDerivativeNorm_range_nonempty _) ?_)
  rintro _ ⟨u, rfl⟩
  refine (rootNear_norm24_le _).trans ?_
  have hzero : matrixDerivativeNorm (0 : Vec d →L[ℝ] Mat d) ≤ S.toReal :=
    (matrixDerivativeNorm_zero_le).trans ENNReal.toReal_nonneg
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ K) x
  swap
  · erw [fderiv_zero_of_not_differentiableAt hd]
    exact hzero
  by_cases hu : (u : Vec d) = 0
  · rw [hu, map_zero]
    exact hzero
  set H := fderiv ℝ (fderiv ℝ K) x with hH
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (u : Vec d)) (u : Vec d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u : Vec d)).const_add x
  have hH' : HasFDerivAt (fderiv ℝ K) H (x + (0 : ℝ) • (u : Vec d)) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have hslope := (hH'.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero_right
  have hlim := (matrixDerivativeNorm_continuous.tendsto _).comp hslope
  refine le_of_tendsto hlim ?_
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • (u : Vec d) ∈ U := by
    refine nhdsWithin_le_nhds ?_
    have hc : Continuous fun t : ℝ ↦ x + t • (u : Vec d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hU.preimage hc).mem_nhds (by simpa using hx)
  filter_upwards [hnear, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero]
  erw [matrixDerivativeNorm_smul_of_nonneg (inv_nonneg.2 ht0'.le)]
  rw [inv_mul_le_iff₀ ht0']
  have hupos : 0 < vecNorm (u : Vec d) :=
    (norm_pos_iff.2 hu).trans_le (norm_vec_le_vecNorm _)
  have hq : ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K (x + t • (u : Vec d)) - fderiv ℝ K x) /
      vecNorm (x + t • (u : Vec d) - x)) ≤ S :=
    le_iSup₂_of_le (x + t • (u : Vec d)) ht (le_iSup₂_of_le x hx le_rfl)
  rw [add_sub_cancel_left, rootNear_vecNorm_smul, abs_of_pos ht0'] at hq
  have h := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hq
  rw [div_le_iff₀ (mul_pos ht0' hupos)] at h
  refine h.trans ?_
  have hle := mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg ht0'.le) u.2
    (a := S.toReal * t)
  linarith only [hle]

/-- `‖K‖_(c) ≤ σ^{-1} 3^{γc} r_V(K)` on `N_{ρ_c+3}(V)` (`07:269`). -/
theorem rootNear_skewSize_le (V : Window d) (γ : ℝ) {σ : ℝ} (hσ : 0 < σ) (K : Vec d → Mat d) :
    skewSize σ V.scale (V.nbhd (rhoC d + 3)) K ≤
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ (γ * (V.scale : ℝ))) * V.radius γ K := by
  have hU := rootNear_isOpen_nbhd V (rhoC d + 3)
  have h1 : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ (γ * (V.scale : ℝ))) *
      ENNReal.ofReal ((3 : ℝ) ^ (-γ * (V.scale : ℝ))) = ENNReal.ofReal σ⁻¹ := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hσ.le)
      (Real.rpow_nonneg zero_le_three _)), mul_assoc, ← Real.rpow_add three_pos, neg_mul,
      add_neg_cancel, Real.rpow_zero, mul_one]
  rw [Window.radius, ← mul_assoc, h1, skewSize]
  refine mul_le_mul_right (add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)) _
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact le_iSup₂_of_le x hx (ENNReal.ofReal_le_ofReal (rootNear_norm24_le _))
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact rootNear_ofReal_secondDerivativeNorm_le hU K hx

/-- The radius of a `W^{2,∞}` field is finite. -/
theorem rootNear_radius_ne_top (V : Window d) (γ : ℝ) {K : Vec d → Mat d}
    (hK : IsSkewW2Infty (V.nbhd (rhoC d + 3)) K) : V.radius γ K ≠ ∞ := by
  obtain ⟨L, hL⟩ := hK.2.2
  set U := V.nbhd (rhoC d + 3) with hU
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩)
  · rw [← hU]
    rcases U.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · simp [h]
    obtain ⟨ρ, hρ⟩ := (Metric.isBounded_iff_subset_closedBall z).1
      (rootNear_isBounded_nbhd V (rhoC d + 3))
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
      (r := (d : ℝ) ^ 2 * ((L : ℝ) * ρ + ‖fderiv ℝ K z‖))) (iSup₂_le fun x hx ↦ ?_)
    refine ENNReal.ofReal_le_ofReal ((matrixDerivativeNorm_le_sq_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
    have hdist := (hL.dist_le_mul x hx z hz).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 (hρ hx)) L.coe_nonneg)
    rw [dist_eq_norm] at hdist
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hdist _)
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (d : ℝ) ^ 2 * L))
      (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
    refine div_le_of_le_mul₀ (vecNorm_nonneg _) (by positivity) ?_
    refine (matrixDerivativeNorm_le_sq_mul_norm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h := hL.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_vec_le_vecNorm _) L.coe_nonneg)

theorem rootNear_radius_neg (V : Window d) (γ : ℝ) (K : Vec d → Mat d) :
    V.radius γ (-K) = V.radius γ K := by
  have h : ∀ x, fderiv ℝ (-K) x = -fderiv ℝ K x := fun x ↦ fderiv_neg
  have h2 : ∀ x y, matrixDerivativeNorm (-fderiv ℝ K x - -fderiv ℝ K y) =
      matrixDerivativeNorm (fderiv ℝ K x - fderiv ℝ K y) := fun x y ↦ by
    rw [← matrixDerivativeNorm_neg (fderiv ℝ K x - fderiv ℝ K y), neg_sub, neg_sub_neg]
  simp only [Window.radius, h, matrixDerivativeNorm_neg, h2]

/-- The radius of a constant field vanishes. -/
theorem rootNear_radius_const (V : Window d) (γ : ℝ) (A : Mat d) :
    V.radius γ (fun _ ↦ A) = 0 := by
  have h0 : ENNReal.ofReal (matrixDerivativeNorm (0 : Vec d →L[ℝ] Mat d)) = 0 :=
    ENNReal.ofReal_eq_zero.2 matrixDerivativeNorm_zero_le
  have h : ∀ x : Vec d, fderiv ℝ (fun _ : Vec d ↦ A) x = 0 := fun x ↦ fderiv_const_apply A
  have h2 : ∀ x y : Vec d,
      ENNReal.ofReal (matrixDerivativeNorm (0 : Vec d →L[ℝ] Mat d) / vecNorm (x - y)) = 0 :=
    fun x y ↦ ENNReal.ofReal_eq_zero.2
      (div_nonpos_of_nonpos_of_nonneg matrixDerivativeNorm_zero_le (vecNorm_nonneg _))
  simp only [Window.radius, h, sub_self, h0, h2, ENNReal.iSup_zero, mul_zero, add_zero]

/-! ### The radius of a sum of shells -/

/-- The mean value inequality for the derivative of a shell on a convex set. -/
private theorem rootNear_deriv_sub_le {U : Set (Vec d)} (hU : Convex ℝ U) (j : ShellField d)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ U, matrixSecondDerivativeNorm (secondDeriv j z) ≤ M)
    {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) :
    matrixDerivativeNorm (ShellField.deriv j x - ShellField.deriv j y) ≤ M * vecNorm (x - y) := by
  have hap : ∀ (H : Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) (u : Vec d),
      matrixDerivativeNorm (H u) ≤ matrixSecondDerivativeNorm H * vecNorm u := by
    intro H u
    rcases eq_or_ne u 0 with rfl | hu
    · rw [map_zero]
      exact matrixDerivativeNorm_zero_le.trans
        (mul_nonneg (matrixSecondDerivativeNorm_nonneg _) (vecNorm_nonneg _))
    have hpos : 0 < vecNorm u := (norm_pos_iff.2 hu).trans_le (norm_vec_le_vecNorm _)
    have h1 : vecNorm ((vecNorm u)⁻¹ • u) ≤ 1 := by
      rw [rootNear_vecNorm_smul, abs_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have h2 := matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm H _ h1
    erw [H.map_smul] at h2
    erw [matrixDerivativeNorm_smul_of_nonneg (inv_nonneg.2 hpos.le)] at h2
    rw [inv_mul_le_iff₀ hpos] at h2
    rwa [mul_comm]
  have hb : 0 ≤ M * vecNorm (x - y) := mul_nonneg hM (vecNorm_nonneg _)
  refine (matrixDerivativeNorm_le_iff _ _).2 ⟨hb, fun v hv ↦ ?_⟩
  let T := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  let ev := ContinuousLinearMap.apply ℝ (Mat d) v
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ T (ev (ShellField.deriv j (y + t • (x - y)))))
      (T (ev (secondDeriv j (y + t • (x - y)) (x - y)))) t := by
    intro t
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have h1 := (deriv_hasFDerivAt j (y + t • (x - y))).comp_hasDerivAt t hline
    exact T.hasFDerivAt.comp_hasDerivAt t (ev.hasFDerivAt.comp_hasDerivAt t h1)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ ↦ T (ev (ShellField.deriv j (y + t • (x - y)))))
    (fun t _ ↦ (hder t).hasDerivWithinAt) (C := M * vecNorm (x - y)) fun t ht ↦ by
      have hz : y + t • (x - y) ∈ U :=
        hU.add_smul_sub_mem hy hx ⟨ht.1, ht.2.le⟩
      change matrixOperatorNorm (secondDeriv j (y + t • (x - y)) (x - y) v) ≤ _
      refine (matrixOperatorNorm_apply_le_matrixDerivativeNorm _ v hv).trans
        ((hap _ _).trans (mul_le_mul_of_nonneg_right (h _ hz) (vecNorm_nonneg _)))
  rw [one_smul, zero_smul, add_zero, add_sub_cancel, ← map_sub] at hmv
  exact hmv

/-- **`07:275`**: `r_V(K) ≤ 2 Σ_k 3^{-(1-γ)(k-c)} M_k(N_{ρ_c+3}(V))` for a sum `K` of shells of
scales `k > c`. -/
theorem rootNear_radius_shellSum_le (V : Window d) (γ : ℝ) {I : Finset ℤ}
    (hI : ∀ k ∈ I, V.scale < k) (ω : ℤ → ShellField d) :
    V.radius γ (fun x ↦ ∑ k ∈ I, ω k x) ≤
      2 * ∑ k ∈ I, ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - V.scale)))) *
        shellSize γ k (V.nbhd (rhoC d + 3)) (ω k) := by
  set U := V.nbhd (rhoC d + 3) with hU
  have hD : fderiv ℝ (fun x ↦ ∑ k ∈ I, ω k x) = fun x ↦ ∑ k ∈ I, ShellField.deriv (ω k) x :=
    funext fun x ↦ (HasFDerivAt.fun_sum fun k _ ↦ ShellField.hasFDerivAt (ω k) x).fderiv
  set T₁ : ℤ → ℝ≥0∞ := fun k ↦
    ⨆ x ∈ U, ENNReal.ofReal (matrixDerivativeNorm (ShellField.deriv (ω k) x)) with hT₁
  set T₂ : ℤ → ℝ≥0∞ := fun k ↦
    ⨆ x ∈ U, ENNReal.ofReal (matrixSecondDerivativeNorm (secondDeriv (ω k) x)) with hT₂
  set W : ℤ → ℝ≥0∞ := fun k ↦ ⨆ x ∈ U, ENNReal.ofReal (shellWeight k (ω k) x) with hW
  have hsum0 : ∀ (f : ℤ → Vec d →L[ℝ] Mat d),
      matrixDerivativeNorm (∑ k ∈ I, f k) ≤ ∑ k ∈ I, matrixDerivativeNorm (f k) := fun f ↦
    Finset.le_sum_of_subadditive matrixDerivativeNorm
      (le_antisymm matrixDerivativeNorm_zero_le (matrixDerivativeNorm_nonneg _)).le
      matrixDerivativeNorm_add_le I f
  have hS₁ : (⨆ x ∈ U, ENNReal.ofReal (matrixDerivativeNorm
      (fderiv ℝ (fun x ↦ ∑ k ∈ I, ω k x) x))) ≤ ∑ k ∈ I, T₁ k := by
    refine iSup₂_le fun x hx ↦ ?_
    rw [hD]
    refine (ENNReal.ofReal_le_ofReal (hsum0 _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ matrixDerivativeNorm_nonneg _]
    exact Finset.sum_le_sum fun k _ ↦ le_iSup₂_of_le x hx le_rfl
  have hS₂ : (⨆ x ∈ U, ⨆ y ∈ U, ENNReal.ofReal (matrixDerivativeNorm
      (fderiv ℝ (fun x ↦ ∑ k ∈ I, ω k x) x - fderiv ℝ (fun x ↦ ∑ k ∈ I, ω k x) y) /
        vecNorm (x - y))) ≤ ∑ k ∈ I, T₂ k := by
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
    by_cases hfin : ∀ k ∈ I, T₂ k ≠ ∞
    swap
    · push Not at hfin
      obtain ⟨k, hk, htop⟩ := hfin
      rw [ENNReal.sum_eq_top.2 ⟨k, hk, htop⟩]
      exact le_top
    have hmv : ∀ k ∈ I, matrixDerivativeNorm
        (ShellField.deriv (ω k) x - ShellField.deriv (ω k) y) ≤
          (T₂ k).toReal * vecNorm (x - y) := fun k hk ↦
      rootNear_deriv_sub_le (rootNear_convex_nbhd V _) (ω k) ENNReal.toReal_nonneg
        (fun z hz ↦ (ENNReal.ofReal_le_iff_le_toReal (hfin k hk)).1
          (le_iSup₂ (f := fun z (_ : z ∈ U) ↦
            ENNReal.ofReal (matrixSecondDerivativeNorm (secondDeriv (ω k) z))) z hz)) hx hy
    rw [hD]
    simp only [← Finset.sum_sub_distrib]
    have hq : matrixDerivativeNorm (∑ k ∈ I, (ShellField.deriv (ω k) x -
        ShellField.deriv (ω k) y)) / vecNorm (x - y) ≤ ∑ k ∈ I, (T₂ k).toReal := by
      refine div_le_of_le_mul₀ (vecNorm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ((hsum0 _).trans ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hmv
    refine (ENNReal.ofReal_le_ofReal hq).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_le_sum fun k hk ↦ (ENNReal.ofReal_toReal (hfin k hk)).le
  have h3 : ∀ k : ℤ, (0 : ℝ) < (3 : ℝ) ^ k := fun k ↦ zpow_pos three_pos _
  have hweight : ∀ (k : ℤ), ∀ x ∈ U,
      (3 : ℝ) ^ k * matrixDerivativeNorm (ShellField.deriv (ω k) x) ≤ shellWeight k (ω k) x ∧
      (3 : ℝ) ^ (2 * k) * matrixSecondDerivativeNorm (secondDeriv (ω k) x) ≤
        shellWeight k (ω k) x := by
    intro k x _
    have a := matrixOperatorNorm_nonneg (ω k x)
    have b := mul_nonneg (h3 k).le (matrixDerivativeNorm_nonneg (ShellField.deriv (ω k) x))
    have c := mul_nonneg (h3 (2 * k)).le
      (matrixSecondDerivativeNorm_nonneg (secondDeriv (ω k) x))
    unfold shellWeight
    exact ⟨by linarith only [a, c], by linarith only [a, b]⟩
  have hT : ∀ k : ℤ, ENNReal.ofReal ((3 : ℝ) ^ k) * T₁ k ≤ W k ∧
      ENNReal.ofReal ((3 : ℝ) ^ (2 * k)) * T₂ k ≤ W k := by
    intro k
    constructor <;> simp only [hT₁, hT₂, ENNReal.mul_iSup] <;>
      refine iSup₂_le fun x hx ↦ le_iSup₂_of_le x hx ?_ <;>
      rw [← ENNReal.ofReal_mul (h3 _).le] <;> apply ENNReal.ofReal_le_ofReal
    exacts [(hweight k x hx).1, (hweight k x hx).2]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right hS₁ _)
    (mul_le_mul_right hS₂ _)) _).trans ?_
  rw [Finset.mul_sum I _ (ENNReal.ofReal ((3 : ℝ) ^ V.scale)),
    Finset.mul_sum I _ (ENNReal.ofReal ((3 : ℝ) ^ (2 * V.scale))), ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkc : (V.scale : ℝ) < k := by exact_mod_cast hI k hk
  have hshell : shellSize γ k U (ω k) = ENNReal.ofReal ((3 : ℝ) ^ (-(γ * k))) * W k := rfl
  -- one term: `3^{-γc} 3^{mc} T_m ≤ 3^{-(1-γ)(k-c)} M_k` for `m = 1, 2`
  have hterm : ∀ (m : ℤ), 1 ≤ m → ∀ T : ℝ≥0∞, ENNReal.ofReal ((3 : ℝ) ^ (m * k)) * T ≤ W k →
      ENNReal.ofReal ((3 : ℝ) ^ (-γ * (V.scale : ℝ))) *
          (ENNReal.ofReal ((3 : ℝ) ^ (m * V.scale)) * T) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - V.scale)))) *
          shellSize γ k U (ω k) := by
    intro m hm T hTW
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hz : ∀ n : ℤ, (3 : ℝ) ^ n = (3 : ℝ) ^ (n : ℝ) := fun n ↦ (Real.rpow_intCast _ _).symm
    have hsplit : (3 : ℝ) ^ (-γ * (V.scale : ℝ)) * (3 : ℝ) ^ (m * V.scale) ≤
        (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - V.scale))) * (3 : ℝ) ^ (-(γ * k)) *
          (3 : ℝ) ^ (m * k) := by
      rw [hz, hz, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos,
        ← Real.rpow_add three_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have := mul_nonneg (sub_nonneg.2 hm') (sub_nonneg.2 hkc.le)
      linarith only [this]
    rw [hshell, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hsplit) T).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_three _)
      (Real.rpow_nonneg zero_le_three _)), mul_assoc]
    exact mul_le_mul_right hTW _
  have h1 := hterm 1 le_rfl (T₁ k) (by rw [one_mul]; exact (hT k).1)
  have h2 := hterm 2 one_le_two (T₂ k) (hT k).2
  rw [one_mul] at h1
  rw [mul_add]
  exact (add_le_add h1 h2).trans_eq (two_mul _).symm

end AnomalousScaling.Root
