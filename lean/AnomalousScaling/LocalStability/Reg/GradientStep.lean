module

public import AnomalousScaling.LocalStability.Reg.HarmonicComparison
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.NormalizedEnergy
import AnomalousScaling.LocalStability.Reg.HarmonicGradient
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.HarmonicGradientSubmean
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.DyadicRadii
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction

/-!
# One interior gradient step on concentric balls

The harmonic comparison bounds the new gradient energy without a volume loss on the
harmonic part. The harmonic Lipschitz estimate contracts its oscillation by the ratio of
the radii. Only the comparison error pays for restriction to the inner ball.
-/

public section

namespace AnomalousScaling.LocalStability.Reg

open Homogenization MeasureTheory Metric
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem reg_vectorNormalizedL2On_le_of_ae_le {W : Set (Vec d)} {f : Vec d → Vec d}
    {M : ℝ} (hW : 0 < (volume W).toReal) (hM : 0 ≤ M) (hi : MemVectorL2 W f)
    (h : ∀ᵐ x ∂volume.restrict W, euclideanNorm (f x) ≤ M) :
    vectorNormalizedL2On W f ≤ M := by
  let : IsFiniteMeasure (volume.restrict W) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (ENNReal.toReal_ne_zero.mp hW.ne').2⟩
  have hint : IntegrableOn (fun x ↦ euclideanNorm (f x) ^ 2) W := by
    simpa only [euclideanNorm_sq] using integrableOn_vecNormSq_of_memVectorL2 hi
  have hle : volumeAverage W (fun x ↦ euclideanNorm (f x) ^ 2) ≤
      volumeAverage W (fun _ ↦ M ^ 2) := by
    unfold volumeAverage
    refine mul_le_mul_of_nonneg_left (integral_mono_ae hint (integrable_const _) ?_)
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
    exact h.mono fun x hx ↦ pow_le_pow_left₀ (by unfold euclideanNorm; positivity) hx _
  rw [volumeAverage_const_of_toReal_pos hW] at hle
  exact normalizedL2On_le_of_sq_le hM hle

private theorem reg_ball_volume_pos (z : Vec d) {r : ℝ} (hr : 0 < r) :
    0 < (volume (euclideanBall z r)).toReal :=
  lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero z hr))

private theorem reg_ball_mono (z : Vec d) {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    euclideanBall z r ⊆ euclideanBall z R := fun _ hx ↦
  lt_of_lt_of_le hx (pow_le_pow_left₀ hr h 2)

private theorem reg_cast_grad {z : Vec d} {r R : ℝ} (h : r = R)
    (u : H1Function (euclideanBall z R)) (x : Vec d) :
    (h ▸ u : H1Function (euclideanBall z r)).grad x = u.grad x := by
  subst r
  rfl

private theorem reg_cast_harmonic {z : Vec d} {r R : ℝ} (h : r = R)
    {u : H1Function (euclideanBall z R)} (hu : IsUnitWeaklyHarmonicOn (euclideanBall z R) u) :
    IsUnitWeaklyHarmonicOn (euclideanBall z r) (h ▸ u) := by
  subst r
  exact hu

/-- The energy and oscillation step in the (C^{1,1/2}) iteration. The errors in
the two bounds are priced by the coefficient oscillation and the bounded forcing. -/
theorem exists_gradientStep_frozen [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R θ : ℝ}, 0 < R →
      0 < θ → θ ≤ (16 * (d : ℝ))⁻¹ →
      ∀ {a : CoeffField d} {u : H1Function (euclideanBall z R)}
        {f : Vec d → ℝ} {s δ : ℝ},
      0 < s → symmPart (a z) = s • (1 : Mat d) →
      ContinuousOn a (euclideanBall z R) →
      0 ≤ δ → δ ≤ smallContrastThreshold d (1 / 2) →
      CoefficientIdentityDistanceLE (euclideanBall z R) (normalizedFrozenCoeff s a z) δ →
      IsScalarForcedWeakSolution a (euclideanBall z R) f u →
      MemScalarLInfOn (euclideanBall z R) f →
      let E := 2 * δ * vectorNormalizedL2On (euclideanBall z R) u.grad +
        4 * unitCubeDirichletPoincareExplicit d * (d : ℝ) * R *
          (s⁻¹ * scalarLInfSizeOn (euclideanBall z R) f)
      let P := Real.sqrt ((θ⁻¹) ^ d)
      (vectorNormalizedL2On (euclideanBall z (θ * R)) u.grad ≤
        vectorNormalizedL2On (euclideanBall z R) u.grad + (P + 1) * E) ∧
      ∃ q : Vec d, ∀ p : Vec d,
        vectorNormalizedL2On (euclideanBall z (θ * R)) (fun x ↦ u.grad x - q) ≤
          C * θ * vectorNormalizedL2On (euclideanBall z R) (fun x ↦ u.grad x - p) +
            (P + C * θ) * E := by
  obtain ⟨C, hC, hLip⟩ := exists_harmonicGradient_lipschitz (d := d)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  let C₁ := C * (8 * (d : ℝ))
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁, ?_⟩
  intro z R θ hR hθ hθmax a u f s δ hs hk ha hδ hsmall hcontrast hu hf E P
  let W := euclideanBall z R
  let V := euclideanBall z (θ * R)
  have hθR : 0 < θ * R := mul_pos hθ hR
  have hθ₁ : θ ≤ 1 := hθmax.trans (inv_le_one_of_one_le₀ (by linarith))
  have hsub : V ⊆ W := reg_ball_mono z hθR.le
    (mul_le_of_le_one_left hR.le hθ₁)
  have hW := reg_ball_volume_pos z hR
  have hV := reg_ball_volume_pos z hθR
  let : IsFiniteMeasure (volumeMeasureOn W) :=
    Homogenization.Book.Ch01.isFiniteMeasure_volumeMeasureOn_euclideanBall z R
  let : IsFiniteMeasure (volumeMeasureOn V) :=
    Homogenization.Book.Ch01.isFiniteMeasure_volumeMeasureOn_euclideanBall z (θ * R)
  obtain ⟨h, hharm, hcomp⟩ := exists_harmonicComparison_frozen z hR hs hk ha hδ
    hsmall hcontrast hu hf
  let F : Vec d → Vec d := fun x ↦ h.grad x - u.grad x
  have hcomp' : vectorNormalizedL2On W F ≤ E := hcomp
  have hF : MemVectorL2 W F := h.grad_memVectorL2.sub u.grad_memVectorL2
  have hFV : MemVectorL2 V F := hF.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hratio : Real.sqrt ((volume W).toReal / (volume V).toReal) = P := by
    unfold W V P
    rw [volume_euclideanBall_toReal_eq_unit_mul_pow z hR,
      volume_euclideanBall_toReal_eq_unit_mul_pow z hθR, mul_pow, inv_pow]
    congr 1
    have hunit := (reg_ball_volume_pos (0 : Vec d) (show (0 : ℝ) < 1 by norm_num)).ne'
    change (volume (smallContrastUnitBall d)).toReal ≠ 0 at hunit
    field_simp [hunit, hR.ne', hθ.ne']
  have hrestrict := vectorNormalizedL2On_le_of_subset hsub hW hV
    (memHilbertVectorL2_hilbertifyVecField hF)
  rw [hratio] at hrestrict
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hinner : vectorNormalizedL2On V F ≤ P * E :=
    hrestrict.trans (mul_le_mul_of_nonneg_left hcomp hP)
  have hhV : MemVectorL2 V h.grad :=
    h.grad_memVectorL2.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hhh := vectorNormalizedL2On_grad_mono_euclideanBall hR hθR
    (mul_le_of_le_one_left hR.le hθ₁) h hharm
  constructor
  · have htri := vectorNormalizedL2On_sub_le hhV hFV
    have heq : (fun x ↦ h.grad x - F x) = u.grad := by
      funext x
      simp only [F, sub_sub_cancel]
    rw [heq] at htri
    have houter := vectorNormalizedL2On_add_le u.grad_memVectorL2 hF
    have hexpand : (fun x ↦ u.grad x + F x) = h.grad := by
      funext x
      simp only [F, add_sub_cancel]
    rw [hexpand] at houter
    exact htri.trans ((add_le_add (hhh.trans (houter.trans (add_le_add le_rfl hcomp')))
      hinner).trans_eq (by ring))
  let r := R / (8 * (d : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 8 * (d : ℝ) * r = R := by
    dsimp [r]
    exact mul_div_cancel₀ _ (by positivity)
  have hθr : θ * R ≤ r / 2 := by
    apply (mul_le_mul_of_nonneg_right hθmax hR.le).trans_eq
    dsimp [r]
    field_simp
    ring
  obtain ⟨g, hg, hglip⟩ := hLip z hr (hrR ▸ h) (reg_cast_harmonic hrR hharm)
  have hcast := reg_cast_grad hrR h
  have hgV : g =ᵐ[volume.restrict V] h.grad := by
    filter_upwards [hg.filter_mono (ae_mono (Measure.restrict_mono
      (reg_ball_mono z hθR.le hθr) le_rfl))] with x hx
    exact hx.trans (hcast x)
  refine ⟨g z, fun p ↦ ?_⟩
  have hLipBound : vectorNormalizedL2On V (fun x ↦ h.grad x - g z) ≤
      C₁ * θ * vectorNormalizedL2On W (fun x ↦ h.grad x - p) := by
    refine reg_vectorNormalizedL2On_le_of_ae_le hV ?_
      (hhV.sub (memVectorL2_const _)) ?_
    · have := normalizedL2On_nonneg W (fun x ↦ euclideanNorm (h.grad x - p))
      exact mul_nonneg (mul_nonneg hC₁ hθ.le) this
    · filter_upwards [hgV, self_mem_ae_restrict (isOpen_euclideanBall z _).measurableSet] with x hx hxV
      have hxsmall := reg_ball_mono z hθR.le hθr hxV
      have hzsmall := (mem_euclideanBall_toEuc_iff z z (by positivity : 0 < r / 2)).1
        (Metric.mem_ball_self (by positivity))
      have hpoint := hglip p x z hxsmall hzsmall
      simp only [hcast, hrR] at hpoint
      have hxnorm : euclideanNorm (x - z) ≤ θ * R := by
        have hxd := Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff x z hθR).2 hxV)
        rw [dist_eq_norm, show ‖toEuc x - toEuc z‖ = euclideanNorm (x - z) by
          unfold euclideanNorm
          change _ = Real.sqrt (euclideanSqDist x z)
          rw [← norm_sq_toEuc_sub, Real.sqrt_sq (norm_nonneg _)]] at hxd
        exact hxd.le
      rw [← hx]
      refine hpoint.trans ((mul_le_mul_of_nonneg_left hxnorm ?_).trans_eq ?_)
      · have := normalizedL2On_nonneg W (fun x ↦ euclideanNorm (h.grad x - p))
        exact mul_nonneg (mul_nonneg hC (inv_nonneg.mpr hr.le)) this
      · have hs : C * r⁻¹ * (θ * R) = C₁ * θ := by
          rw [← hrR]
          dsimp [C₁]
          field_simp [hr.ne']
        calc
          C * r⁻¹ * vectorNormalizedL2On W _ * (θ * R) =
              (C * r⁻¹ * (θ * R)) * vectorNormalizedL2On W _ := by ring
          _ = _ := by rw [hs]
  have htri := vectorNormalizedL2On_sub_le (hhV.sub (memVectorL2_const (g z))) hFV
  have heq : (fun x ↦ (h.grad x - g z) - F x) = fun x ↦ u.grad x - g z := by
    funext x
    dsimp [F]
    abel
  simp only [Pi.sub_apply, heq] at htri
  have houter := vectorNormalizedL2On_add_le
    (u.grad_memVectorL2.sub (memVectorL2_const p)) hF
  have heq' : (fun x ↦ (u.grad x - p) + F x) = fun x ↦ h.grad x - p := by
    funext x
    dsimp [F]
    abel
  simp only [Pi.sub_apply, heq'] at houter
  change vectorNormalizedL2On W (fun x ↦ h.grad x - p) ≤
    vectorNormalizedL2On W (fun x ↦ u.grad x - p) + vectorNormalizedL2On W F at houter
  exact htri.trans ((add_le_add (hLipBound.trans
    (mul_le_mul_of_nonneg_left (houter.trans (add_le_add le_rfl hcomp')) (by positivity)))
    hinner).trans_eq (by ring))

end

end AnomalousScaling.LocalStability.Reg
