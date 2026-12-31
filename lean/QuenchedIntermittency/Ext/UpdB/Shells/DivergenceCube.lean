module

public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Signed.Flux.Cutoff
import IntermittentField.Signed.NinthId.Cutoff
import QuenchedIntermittency.Ext.UpdB.Shells.DivergenceTest

/-! # Pairing with a divergence shell on a cube

The test cutoffs keep the boundary contribution in Step A2 proportional to
the surface area of the cube. The distributional divergence identity is
tested with the cutoff times the other shell.
-/

public section

open MeasureTheory Filter Homogenization Topology
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

private theorem divForm_cube_cutoffs {d : ℕ} (z : Vec d) (k : ℤ) :
    ∃ χ : ℕ → Vec d → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) ∧ (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n, tsupport (χ n) ⊆ cube z k) ∧
      (∀ x ∈ cube z k, Tendsto (fun n ↦ χ n x) atTop (𝓝 1)) ∧
      ∀ n (c : Fin d), (∫ x, |fderiv ℝ (χ n) x (Pi.single c 1)|) ≤
        2 * ((3 : ℝ) ^ k) ^ (d - 1) := by
  let r : ℝ := (3 : ℝ) ^ k / 2
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨hs, h01, hc, hsub, hlim, hint⟩ := cnid_cut_spec (d := d) hr
  let Q := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let χ (n : ℕ) (x : Vec d) := cnid_cut r n (WithLp.toLp 2 (x - z))
  have hχ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d ↦ cnid_cut r n (WithLp.toLp 2 x)) :=
    (hs n).comp Q.symm.contDiff
  let e : Vec d ≃ₜ EuclideanSpace ℝ (Fin d) := (Homeomorph.addRight (-z)).trans Q.symm.toHomeomorph
  have he (x : Vec d) : e x = WithLp.toLp 2 (x - z) := by simp [e, Q, sub_eq_add_neg]
  refine ⟨χ, fun n ↦ (hχ n).comp (contDiff_id.sub contDiff_const), fun n x ↦ h01 n _,
    fun n ↦ ?_, fun n ↦ ?_, fun x hx ↦ hlim _ ((compare_mem_cube.mp hx)), ?_⟩
  · have hh := (hc n).comp_homeomorph e
    simpa only [Function.comp_def, he] using hh
  · have hh : tsupport (χ n) = e ⁻¹' tsupport (cnid_cut r n) := by
      simpa only [Function.comp_def, he] using tsupport_comp_eq_preimage (cnid_cut r n) e
    intro x hx
    rw [hh] at hx
    have hm : ∀ i, |(e x).ofLp i| < r := hsub n hx
    exact compare_mem_cube.mpr fun i ↦ by
      simpa only [he, WithLp.ofLp_toLp, Pi.sub_apply] using hm i
  · intro n c
    let ψ (x : Vec d) := cnid_cut r n (WithLp.toLp 2 x)
    have hderiv (x : Vec d) :
        fderiv ℝ (χ n) x (Pi.single c 1) =
          fderiv ℝ (cnid_cut r n) (WithLp.toLp 2 (x - z)) (EuclideanSpace.single c 1) := by
      have hh := ((hχ n).differentiable (by simp) (x - z)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hasFDerivAt_const z x))
      have hd := congrArg (fun A : Vec d →L[ℝ] ℝ ↦ A (Pi.single c 1)) hh.fderiv
      change fderiv ℝ (χ n) x (Pi.single c 1) = _ at hd
      simp only [ContinuousLinearMap.comp_apply, sub_zero, ContinuousLinearMap.id_apply] at hd
      exact hd.trans (sgflux_fderiv_toLp _ ((hs n).differentiable (by simp)) (x - z) c)
    let w (y : EuclideanSpace ℝ (Fin d)) := |fderiv ℝ (cnid_cut r n) y (EuclideanSpace.single c 1)|
    simp_rw [hderiv]
    change (∫ x : Vec d, w (WithLp.toLp 2 (x - z))) ≤ _
    rw [integral_sub_right_eq_self (fun x : Vec d ↦ w (WithLp.toLp 2 x))]
    refine ((PiLp.volume_preserving_toLp (Fin d)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin d → ℝ)) w).trans_le ?_
    have hr₂ : 2 * r = (3 : ℝ) ^ k := by dsimp only [r]; ring
    simpa only [hr₂] using hint n c

/-- The cube cross term in Step A2. The volume term comes from the derivative of
the test factor and the surface term comes from the derivative of the cutoff. -/
theorem divForm_cube_pairing_bound {d : ℕ} {f g : Vec d → ℝ} {T : Fin d → Vec d → ℝ}
    (hf : Continuous f) (hg : ContDiff ℝ 1 g) (hT : ∀ c, AEStronglyMeasurable (T c) volume)
    {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hfA : ∀ x, |f x| ≤ A) (hgC : ∀ x, |g x| ≤ C)
    (hgD : ∀ x c, |fderiv ℝ g x (Pi.single c 1)| ≤ D)
    (hTB : ∀ c, ∀ᵐ x ∂volume, |T c x| ≤ B)
    (hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, f x * φ x) = -∑ c, ∫ x, T c x * fderiv ℝ φ x (Pi.single c 1))
    (z : Vec d) (k : ℤ) :
    |volumeAverage (cube z k) (fun x ↦ f x * g x)| ≤
      (d : ℝ) * B * (D + 2 * C / (3 : ℝ) ^ k) := by
  classical
  let U := cube z k
  let l : ℝ := (3 : ℝ) ^ k
  obtain ⟨hU, -, hfin, hvol⟩ := compare_cube_domain z k
  have hl : 0 < l := by dsimp only [l]; positivity
  obtain ⟨χ, hχ, hχ01, hχc, hχs, hχlim, hχD⟩ := divForm_cube_cutoffs z k
  have hχzero (n : ℕ) (x : Vec d) (hx : x ∉ U) : χ n x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hχs n h))
  let ψ (n : ℕ) (x : Vec d) := g x * χ n x
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) := hg.mul ((hχ n).of_le (by simp))
  have hψc (n : ℕ) : HasCompactSupport (ψ n) := (hχc n).mul_left
  have hlim : Tendsto (fun n ↦ ∫ x, f x * ψ n x) atTop
      (𝓝 (∫ x in U, f x * g x)) := by
    rw [← integral_indicator hU.isOpen.measurableSet]
    refine tendsto_integral_of_dominated_convergence (U.indicator fun _ ↦ A * C)
      (fun n ↦ (hf.mul (hψ n).continuous).aestronglyMeasurable) ?_ ?_ ?_
    · rw [integrable_indicator_iff hU.isOpen.measurableSet]
      exact integrableOn_const hfin
    · intro n
      apply ae_of_all
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, show ψ n x = g x * χ n x from rfl,
          abs_mul, abs_mul, abs_of_nonneg (hχ01 n x).1]
        exact mul_le_mul (hfA x)
          ((mul_le_mul_of_nonneg_left (hχ01 n x).2 (abs_nonneg _)).trans_eq (mul_one _)
            |>.trans (hgC x)) (mul_nonneg (abs_nonneg _) (hχ01 n x).1) hA
      · simp only [Set.indicator_of_notMem hx, ψ, hχzero n x hx, mul_zero, norm_zero, le_rfl]
    · apply ae_of_all
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        simpa only [ψ, mul_one] using ((hχlim x hx).const_mul (g x)).const_mul (f x)
      · rw [Set.indicator_of_notMem (show x ∉ cube z k from hx)]
        simp only [ψ, hχzero _ x hx, mul_zero, tendsto_const_nhds]
  have hpair (n : ℕ) (c : Fin d) :
      |∫ x, T c x * fderiv ℝ (ψ n) x (Pi.single c 1)| ≤ B * (D * l ^ d + C * (2 * l ^ (d - 1))) := by
    let w (x : Vec d) := |fderiv ℝ (χ n) x (Pi.single c 1)|
    have hw : Integrable w := (((hχ n).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := (Pi.single c 1 : Vec d)))).abs.integrable_of_hasCompactSupport
        ((hχc n).fderiv_apply ℝ _).abs
    have hu : Integrable (U.indicator fun _ ↦ D) := by
      rw [integrable_indicator_iff hU.isOpen.measurableSet]
      exact integrableOn_const hfin
    have hnorm (x : Vec d) :
        |fderiv ℝ (ψ n) x (Pi.single c 1)| ≤ U.indicator (fun _ ↦ D) x + C * w x := by
      have hprod :
          fderiv ℝ (ψ n) x (Pi.single c 1) = g x * fderiv ℝ (χ n) x (Pi.single c 1) +
            χ n x * fderiv ℝ g x (Pi.single c 1) := by
        dsimp only [ψ]
        rw [fderiv_fun_mul (hg.differentiable (by simp) x) ((hχ n).differentiable (by simp) x)]
        rfl
      rw [hprod]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hχ01 n x).1, add_comm]
      apply add_le_add _ (mul_le_mul_of_nonneg_right (hgC x) (abs_nonneg _))
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        exact (mul_le_mul_of_nonneg_right (hχ01 n x).2 (abs_nonneg _)).trans
          ((one_mul _).le.trans (hgD x c))
      · rw [Set.indicator_of_notMem hx, hχzero n x hx, zero_mul]
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x, B * (U.indicator (fun _ ↦ D) x + C * w x) := by
        refine norm_integral_le_of_norm_le ((hu.add (hw.const_mul _)).const_mul _)
          ((hTB c).mono fun x hx ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hx (hnorm x) (abs_nonneg _) hB
      _ ≤ _ := by
        rw [integral_const_mul, integral_add hu (hw.const_mul _), integral_const_mul,
          integral_indicator hU.isOpen.measurableSet, setIntegral_const, smul_eq_mul, measureReal_def, hvol,
          mul_comm (l ^ d) D]
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_left (hχD n c) hC) _) hB
  have hei (n : ℕ) : |∫ x, f x * ψ n x| ≤ (d : ℝ) * (B * (D * l ^ d + C * (2 * l ^ (d - 1)))) := by
    rw [divForm_test_contDiff_one hf hT hA hB hfA hTB hdiv _ (hψ n) (hψc n), abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ ↦ hpair n c).trans_eq (by simp))
  have h := le_of_tendsto hlim.abs (Eventually.of_forall hei)
  rw [volumeAverage, abs_mul, abs_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg), hvol]
  by_cases hd : d = 0
  · subst d
    simpa using h
  · have he : l ^ d = l ^ (d - 1) * l := by
      rw [← pow_succ]
      congr
      omega
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [he]
    field_simp
    ring

end QuenchedIntermittency
