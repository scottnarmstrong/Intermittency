module

public import AnomalousScaling.Exports.HarmonicP3
public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Local.Base.Comparison
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.LocalStability.Reg.HarmonicComparison

/-! # Interior estimates for a weakly harmonic `H¹` function on a cube (`11-law.tex:12`)

`affHarm_interior`: a weakly harmonic `h ∈ H¹(y + □_j)` has a smooth representative `v` with
`|∂_i v| ≤ C M` and `3^j |∂_k ∂_i v| ≤ C M` on `P_{j-1}`, where
`M = 3^{-j}‖h - (h)_{P_j}‖_{L̲²(P_j)}`. Smoothness is Weyl's lemma, the bounds are AZ's interior
gradient estimate for harmonic functions applied to `v - c` and to `∂_i v`. -/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)

namespace LagrangianIntermittency.Affine

variable {d : ℕ}

/-- Euclidean balls are inside the sup-norm balls of the same radius. -/
private theorem euclideanBall_subset_ball {z x : Vec d} {ρ σ : ℝ} (hρ : 0 < ρ) {R : ℝ}
    (hx : dist x z < σ) (hσ : σ + ρ ≤ R) : euclideanBall x ρ ⊆ Metric.ball z R := by
  intro p hp
  have h1 := euclideanBall_subset_metricBall hρ hp
  rw [Metric.mem_ball] at h1 ⊢
  linarith [dist_triangle p x z]

/-- **Weyl on a cube** (`11-law.tex:12`): a weakly harmonic `h' ∈ H¹(y + □_j)` has a smooth
representative on `ball y (5·3^j/12)` (a.e. equal there) with vanishing Laplacian there. -/
private theorem exists_smooth_rep [NeZero d] {y : Vec d} {j : ℤ} (h : H1Function (cube y j))
    (hharm : ∀ φ : H10Function (cube y j), ∫ x in cube y j, vecDot (h.grad x) (φ.toH1Function.grad x) = 0) :
    ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
      (∀ᵐ x ∂volume, x ∈ Metric.ball y (5 * (3 : ℝ) ^ j / 12) → v x = h.toFun x) ∧
      ∀ x ∈ Metric.ball y (5 * (3 : ℝ) ^ j / 12), euclideanCoordLaplacian v x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hUo : IsOpen (cube y j) := (compare_cube_domain y j).1.isOpen
  have hUb : cube y j = Metric.ball y ((3 : ℝ) ^ j / 2) := Block.blk_cube_eq_ball y j
  have hfin : volume (cube y j) ≠ ⊤ := (compare_cube_domain y j).2.2.1
  have : IsFiniteMeasure (volume.restrict (cube y j)) := ⟨by simpa using hfin.lt_top⟩
  have hw : IsWeaklyHarmonicOn (cube y j) ((cube y j).indicator h.toFun) := by
    intro ψ hψ hc hs
    rw [← isWeaklyHarmonicOn_of_forall_h10Function_integral_vecDot_grad_eq_zero hUo h hharm ψ
      hψ hc hs]
    exact setIntegral_congr_fun hUo.measurableSet fun x hx ↦ by rw [Set.indicator_of_mem hx]
  have hloc : LocallyIntegrable ((cube y j).indicator h.toFun) volume :=
    ((integrable_indicator_iff hUo.measurableSet).2 (h.memL2.integrable one_le_two)).locallyIntegrable
  refine (exists_contDiff_ae_eq_of_isWeaklyHarmonicOn (V := Metric.ball y (5 * (3 : ℝ) ^ j / 12))
    Metric.isOpen_ball (r := (3 : ℝ) ^ j / 12) (by positivity) (fun x hx ↦ ?_) hloc hw).imp
    fun v hv ↦ ⟨hv.1, ?_, hv.2.2⟩
  · intro p hp
    rw [hUb]
    have hp' := (mem_euclideanClosedBall_iff_euclideanNorm_le (by positivity)).1 hp
    rw [Metric.mem_ball] at hx ⊢
    have := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.norm_le_euclideanNorm (p - x)
    rw [dist_eq_norm] at hx ⊢
    calc ‖p - y‖ = ‖(p - x) + (x - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖p - x‖ + ‖x - y‖ := norm_add_le _ _
      _ < _ := by linarith
  · filter_upwards [hv.2.1] with x hx hxV
    rw [hx hxV, Set.indicator_of_mem]
    rw [hUb]
    exact Metric.ball_subset_ball (by nlinarith) hxV


/-- **Interior estimates** (`11-law.tex:12`). A weakly harmonic `h ∈ H¹(y + □_j)` has a smooth
representative `v` (a.e. equal to `h` with `∇v = ∇h` a.e. on `P_{j-1}`) such that, with
`M = 3^{-j}‖h - (h)_{P_j}‖_{L̲²(P_j)}`: `|∂_i v| ≤ C M` and `3^j |∂_k ∂_i v| ≤ C M` on
`P_{j-1}`. -/
theorem affHarm_interior (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Vec d) (j : ℤ) (h : H1Function (cube y j)),
      (∀ φ : H10Function (cube y j),
        ∫ x in cube y j, vecDot (h.grad x) (φ.toH1Function.grad x) = 0) →
      ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
        (∀ᵐ x ∂volume.restrict (cube y (j - 1)), v x = h.toFun x) ∧
        (∀ᵐ x ∂volume.restrict (cube y (j - 1)), ∀ i, fderiv ℝ v x (basisVec i) = h.grad x i) ∧
        (∀ x ∈ cube y (j - 1), ∀ i,
          |fderiv ℝ v x (basisVec i)| ≤ C * cubeOscillation (cube y j) j h.toFun) ∧
        (∀ x ∈ cube y (j - 1), ∀ i k, (3 : ℝ) ^ j *
          |fderiv ℝ (fun z ↦ fderiv ℝ v z (basisVec i)) x (basisVec k)| ≤
            C * cubeOscillation (cube y j) j h.toFun) := by
  obtain ⟨C₀, hC₀, hgrad⟩ := exists_interior_gradient_bound (d := d) (Nat.pos_of_ne_zero (NeZero.ne d))
  set ω : ℝ := Book.Ch01.euclideanUnitBallVolume d with hω
  have hω0 : 0 < ω := euclideanUnitBallVolume_pos d
  set K₁ : ℝ := 8 ^ (d + 1) * C₀ / ω with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ + 8 * C₀ * K₁, by positivity, fun y j h hharm ↦ ?_⟩
  set a : ℝ := (3 : ℝ) ^ j with ha
  have ha0 : 0 < a := zpow_pos (by norm_num) _
  have hUo : IsOpen (cube y j) := (compare_cube_domain y j).1.isOpen
  have hUfin : volume (cube y j) ≠ ⊤ := (compare_cube_domain y j).2.2.1
  have hUvol : (volume (cube y j)).toReal = a ^ d := (compare_cube_domain y j).2.2.2
  have : IsFiniteMeasure (volumeMeasureOn (cube y j)) := ⟨by simpa [volumeMeasureOn] using hUfin.lt_top⟩
  have hUb : cube y j = Metric.ball y (a / 2) := Block.blk_cube_eq_ball y j
  have hP1 : cube y (j - 1) = Metric.ball y (a / 6) := by
    rw [Block.blk_cube_eq_ball, zpow_sub₀ (by norm_num), ← ha]; congr 1; ring
  set c : ℝ := volumeAverage (cube y j) h.toFun with hc
  set h' : H1Function (cube y j) := h - H1Function.const (U := cube y j) c with hh'
  have hh'fun : h'.toFun = fun x ↦ h.toFun x - c := by
    funext x; rw [hh', H1Function.sub_toFun]; rfl
  have hh'grad : h'.grad = h.grad := by
    rw [hh', H1Function.sub_grad]; funext x i; simp [H1Function.const]
  obtain ⟨v', hv's, hv'ae, hv'lap⟩ := exists_smooth_rep h' (fun φ ↦ by rw [hh'grad]; exact hharm φ)
  set v : Vec d → ℝ := fun x ↦ v' x + c with hv
  have hvs : ContDiff ℝ (⊤ : ℕ∞) v := hv's.add contDiff_const
  have hdv : ∀ x, fderiv ℝ v x = fderiv ℝ v' x := fun x ↦ fderiv_add_const c
  have hdv' : (fun z ↦ fderiv ℝ v z) = fun z ↦ fderiv ℝ v' z := funext hdv
  -- the set `V`, the cube `P_{j-1}`
  have hV1 : ∀ x ∈ cube y (j - 1), x ∈ Metric.ball y (5 * a / 12) := fun x hx ↦ by
    rw [hP1] at hx; exact Metric.ball_subset_ball (by linarith) hx
  have hP1o : IsOpen (cube y (j - 1)) := (compare_cube_domain y (j - 1)).1.isOpen
  have hP1fin : IsFiniteMeasure (volume.restrict (cube y (j - 1))) :=
    ⟨by simpa using (compare_cube_domain y (j - 1)).2.2.1.lt_top⟩
  have hP1U : cube y (j - 1) ⊆ cube y j := compare_cube_mono y (by omega)
  have haeP1 : ∀ᵐ x ∂volume.restrict (cube y (j - 1)), v x = h.toFun x := by
    filter_upwards [ae_restrict_of_ae hv'ae, ae_restrict_mem hP1o.measurableSet] with x hx hxm
    have := hx (hV1 x hxm)
    rw [hh'fun] at this
    simp only [hv]; linarith
  have hM : cubeOscillation (cube y j) j h.toFun = a⁻¹ * normalizedL2On (cube y j) h'.toFun := by
    rw [cubeOscillation, zpow_neg, ← ha, hh'fun]
  set M : ℝ := cubeOscillation (cube y j) j h.toFun with hMdef
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hNM : normalizedL2On (cube y j) h'.toFun = a * M := by rw [hM]; field_simp
  -- first derivatives on `ball y (a/6 + a/8)`
  have hb1 : ∀ x ∈ Metric.ball y (7 * a / 24), ∀ i, |fderiv ℝ v x (basisVec i)| ≤ K₁ * M := by
    intro x hx i
    rw [hdv]
    have hρ : (0 : ℝ) < a / 8 := by positivity
    have hxd : dist x y < 7 * a / 24 := Metric.mem_ball.1 hx
    have hBV : euclideanBall x (a / 8) ⊆ Metric.ball y (5 * a / 12) :=
      euclideanBall_subset_ball hρ hxd (by linarith)
    have hBU : euclideanBall x (a / 8) ⊆ cube y j :=
      hBV.trans (by rw [hUb]; exact Metric.ball_subset_ball (by linarith))
    have hBm : MeasurableSet (euclideanBall x (a / 8)) := (isOpen_euclideanBall x _).measurableSet
    have hlap : ∀ z ∈ euclideanBall x (a / 8), euclideanCoordLaplacian v' z = 0 :=
      fun z hz ↦ hv'lap z (hBV hz)
    have h1 := hgrad v' hv's (a / 8) hρ x hlap i
    have hB1 : ∫ z in euclideanBall x (a / 8), |v' z| ≤ a ^ d * (a * M) := by
      have e1 : ∫ z in euclideanBall x (a / 8), |v' z| = ∫ z in euclideanBall x (a / 8), |h'.toFun z| :=
        integral_congr_ae (by
          filter_upwards [ae_restrict_of_ae hv'ae, ae_restrict_mem hBm] with z hz hzB
          rw [hz (hBV hzB)])
      have e2 : ∫ z in euclideanBall x (a / 8), |h'.toFun z| ≤ ∫ z in cube y j, |h'.toFun z| :=
        setIntegral_mono_set ((h'.memL2.integrable one_le_two).abs)
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hBU)
      have e3 : ∫ z in cube y j, |h'.toFun z| ≤ a ^ d * (a * M) := by
        have key := abs_volumeAverage_le_normalizedL2On (f := fun z ↦ |h'.toFun z|)
          hUo.measurableSet (by rw [hUvol]; positivity) (h'.memL2.integrable one_le_two).abs
          (by simp only [sq_abs]; exact h'.memL2.integrable_sq)
        have habs : normalizedL2On (cube y j) (fun z ↦ |h'.toFun z|) = a * M := by
          rw [← hNM]
          simp only [normalizedL2On, sq_abs]
        rw [habs, volumeAverage, hUvol,
          abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)),
          inv_mul_le_iff₀ (by positivity)] at key
        exact key
      linarith
    have hvolB := volume_euclideanBall_toReal x hρ
    have hvolpos : 0 < (a / 8) ^ d * ω := by positivity
    rw [hvolB] at h1
    refine le_trans h1 ?_
    calc C₀ / (a / 8) * ((∫ z in euclideanBall x (a / 8), |v' z|) / ((a / 8) ^ d * ω))
        ≤ C₀ / (a / 8) * ((a ^ d * (a * M)) / ((a / 8) ^ d * ω)) := by gcongr
      _ = K₁ * M := by rw [hK₁, div_pow]; field_simp; ring
  have hMK : K₁ * M ≤ (K₁ + 8 * C₀ * K₁) * M := by nlinarith [mul_nonneg (mul_nonneg hC₀ hK₁0) hM0]
  have hgradae : ∀ᵐ x ∂volume.restrict (cube y (j - 1)),
      ∀ i, fderiv ℝ v x (basisVec i) = h.grad x i := by
    refine (Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hP1o
      (u := H1Function.ofContDiffOnIsOpenBoundedConvexDomain (compare_cube_domain y (j - 1)).1
        (hvs.of_le (by simp)))
      (v := h.restrict hP1o hP1U) haeP1).mono fun x hx i ↦ congrFun hx i
  have hP1B : cube y (j - 1) ⊆ Metric.ball y (7 * a / 24) :=
    hP1.subset.trans (Metric.ball_subset_ball (by linarith))
  refine ⟨v, hvs, haeP1, hgradae, fun x hx i ↦ (hb1 x (hP1B hx) i).trans hMK, ?_⟩
  intro x hx i k
  have hρ : (0 : ℝ) < a / 8 := by positivity
  have hxd : dist x y < a / 6 := by rw [hP1] at hx; exact Metric.mem_ball.1 hx
  have hBV : euclideanBall x (a / 8) ⊆ Metric.ball y (5 * a / 12) :=
    euclideanBall_subset_ball hρ hxd (by linarith)
  have hB1 : euclideanBall x (a / 8) ⊆ Metric.ball y (7 * a / 24) :=
    euclideanBall_subset_ball hρ hxd (by linarith)
  have hBfin : volume (euclideanBall x (a / 8)) ≠ ⊤ :=
    ((measure_mono hB1).trans_lt measure_ball_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (euclideanBall x (a / 8))) := ⟨by simpa using hBfin.lt_top⟩
  have hu₂ : ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i v') := contDiff_euclideanCoordDeriv hv's i
  have hlap : ∀ z ∈ euclideanBall x (a / 8), euclideanCoordLaplacian (euclideanCoordDeriv i v') z = 0 :=
    fun z hz ↦ euclideanCoordLaplacian_euclideanCoordDeriv_eq_zero hv's
      (Metric.isOpen_ball (x := y) (ε := 5 * a / 12)) hv'lap (hBV hz) i
  have h2 := hgrad _ hu₂ (a / 8) hρ x hlap k
  have hvolB := volume_euclideanBall_toReal x hρ
  have hvolpos : 0 < (a / 8) ^ d * ω := by positivity
  have hint : ∫ z in euclideanBall x (a / 8), |euclideanCoordDeriv i v' z| ≤
      K₁ * M * ((a / 8) ^ d * ω) := by
    rw [← hvolB]
    calc _ ≤ ∫ _ in euclideanBall x (a / 8), K₁ * M :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)
            ((ae_restrict_mem (isOpen_euclideanBall x _).measurableSet).mono fun z hz ↦ by
              have := hb1 z (hB1 hz) i
              rwa [hdv] at this)
      _ = _ := by simp [Measure.real, mul_comm]
  rw [hvolB] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hvolpos).2 hint) (by positivity))
  have e : fderiv ℝ (fun z ↦ fderiv ℝ v z (basisVec i)) x (basisVec k) =
      euclideanCoordDeriv k (euclideanCoordDeriv i v') x := by
    simp only [hdv]; rfl
  rw [e]
  have e2 : a * (C₀ / (a / 8) * (K₁ * M)) = 8 * C₀ * K₁ * M := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h3 ha0.le
  nlinarith [mul_nonneg (mul_nonneg hC₀ hK₁0) hM0, mul_nonneg hK₁0 hM0]

end LagrangianIntermittency.Affine
