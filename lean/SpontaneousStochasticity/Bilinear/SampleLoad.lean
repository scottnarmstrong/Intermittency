module

public import SpontaneousStochasticity.Bilinear.SampleEnergy
public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Newton.NewtonianField
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Clipped resolvent data and the Newtonian divergence load -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open Homogenization Homogenization.Book.Ch02 MeasureTheory Pairing Resolvent Set WithLp
open scoped ENNReal

variable {d : ℕ}

private theorem newton_test_eq (φ : Vec d → ℝ) (x v : Vec d) :
    vecDot v (euclideanGradient φ x) = fderiv ℝ φ x v := by
  have hv : (∑ i : Fin d, v i • basisVec i) = v := by
    ext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    _ = ∑ i : Fin d, v i • fderiv ℝ φ x (basisVec i) := rfl
    _ = fderiv ℝ φ x (∑ i : Fin d, v i • basisVec i) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := congrArg (fderiv ℝ φ x) hv

private theorem newton_h10_test {Q : Set (Vec d)} [IsFiniteMeasure (volume.restrict Q)]
    {F : Vec d → EuclideanSpace ℝ (Fin d)} {b : Vec d → ℝ}
    (hF : MemLp F ∞ (volume.restrict Q)) (hb : MemLp b ∞ (volume.restrict Q))
    (hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x in Q, fderiv ℝ φ x (ofLp (F x))) = -(∫ x in Q, b x * φ x))
    (φ : H10Function Q) :
    (∫ x in Q, vecDot (ofLp (F x)) (φ.toH1Function.grad x)) =
      -(∫ x in Q, b x * φ.toH1Function.toFun x) := by
  have hF2 : MemLp F 2 (volume.restrict Q) := hF.mono_exponent le_top
  have hFentry (i : Fin d) : MemLp (fun x => ofLp (F x) i) 2 (volume.restrict Q) :=
    hF2.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
  have hb2 : MemLp (-b) 2 (volume.restrict Q) := (hb.mono_exponent le_top).neg
  have htest := killed_flux_weak_of_smooth hFentry hb2 (by
    intro ψ hs hc hsub
    simp only [newton_test_eq, Pi.neg_apply, neg_mul, integral_neg]
    exact hdiv ψ (hs.of_le (by simp)) hc hsub) φ
  simpa only [Pi.neg_apply, neg_mul, integral_neg] using htest

private theorem seminorm_le_of_scaled_bound {U : Set (Vec d)}
    {F : Vec d → EuclideanSpace ℝ (Fin d)} {s a K : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ U, ∀ y ∈ U, a * ‖F x - F y‖ ≤ K * euclideanDist x y ^ s) :
    pairingHolderSeminormOn U s F ≤ ENNReal.ofReal (K / a) := by
  unfold pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hxy => ENNReal.ofReal_le_ofReal ?_
  have hd : 0 < euclideanDist x y := lt_of_le_of_ne (euclideanDist_nonneg _ _)
    (Ne.symm (euclideanDist_eq_zero_iff.not.mpr hxy))
  have hp := Real.rpow_pos_of_pos hd s
  apply (div_le_div_iff₀ hp ha).2
  rw [mul_comm _ a]
  exact h x hx y hy

/-- Clipping and the Newtonian lift in sections/06-rate.tex:342–346. Apply
this to the negated sample to obtain the adjoint estimate with the same
constant. Both Hölder seminorms are controlled on the closed cube. -/
theorem bilinear_sample_load (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
        (z : Vec d) (M : ℕ) (ν lam : Ioi (0 : ℝ)) (β : ℝ),
        0 < β → β < 1 →
        let r := (3 : ℝ) ^ M
        let Q := openCube z r
        let μ := volume.restrict Q
        ∀ (f : ScalarL2 Q), MemLp f ∞ μ →
          ∃ (u : H10Function Q) (g : Vec d → Vec d),
            ZeroTraceSobolev.ofH10Function u = killedResolvent hγ j z r ν.property lam.property.le f ∧
            MemLp u.toH1Function.toFun ∞ μ ∧
            lpNorm u.toH1Function.toFun ∞ μ ≤ (lam : ℝ)⁻¹ * lpNorm f ∞ μ ∧
            (ν : ℝ) * ‖u.toH1Function.gradToHilbertVectorL2‖ ^ 2 ≤
              (volume Q).toReal * lpNorm f ∞ μ ^ 2 / (4 * lam : ℝ) ∧
            IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) + anchoredStream hγ j x)
              Q u.toH1Function g ∧
            let S := pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g)
            let T := pairingHolderSeminormOn (closure Q) (1 - β) (HilbertVec.ofVec ∘ g)
            S < ∞ ∧ T < ∞ ∧
              (3 : ℝ) ^ ((M : ℝ) / 2) * S.toReal +
                β * (3 : ℝ) ^ ((1 - β) * (M : ℝ)) * T.toReal ≤ C * r * lpNorm f ∞ μ := by
  obtain ⟨C, hC, hNewton⟩ := Newton.newtonian_field d hd
  refine ⟨6 * C, by positivity, ?_⟩
  intro γ hγ j z M ν lam β hβ hβ₁ r Q μ f hf
  obtain ⟨u, hu, hw⟩ := killedResolvent_exists_weak_lift hγ j z r ν.property lam.property.le f
  let F := lpNorm f ∞ μ
  let b : Vec d → ℝ := f - (lam : ℝ) • u.toH1Function.toFun
  have hQ := killed_openCube_domain z r
  have hskew : ∀ᵐ x ∂μ, matTranspose (anchoredStream hγ j x) = -anchoredStream hγ j x :=
    Filter.Eventually.of_forall (killed_anchoredStream_skew hγ j)
  obtain ⟨hum, hul⟩ := killedWeak_linf_norm hQ ν.property lam.property hskew u hw hf
  have hb : MemLp b ∞ μ := hf.sub (hum.const_smul (lam : ℝ))
  have hlam : 0 < (lam : ℝ) := lam.property
  have hb' : lpNorm b ∞ μ ≤ 2 * F := by
    calc
      _ ≤ F + lpNorm ((lam : ℝ) • u.toH1Function.toFun) ∞ μ := lpNorm_sub_le hf le_top
      _ = F + (lam : ℝ) * lpNorm u.toH1Function.toFun ∞ μ := by
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hlam]
      _ ≤ F + (lam : ℝ) * ((lam : ℝ)⁻¹ * F) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hul hlam.le) F
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, two_mul]
  have hcast : (3 : ℝ) ^ (M : ℤ) = r := zpow_natCast ..
  obtain ⟨hdiv, hLp, -, hH⟩ := hNewton z (M : ℤ) b (by simpa only [hcast] using hb)
  simp only [hcast, Int.cast_natCast] at hdiv hLp hH
  let g (x : Vec d) : Vec d := ofLp (Newton.newtonField z r b x)
  refine ⟨u, g, hu, hum, hul, ?_, ?_, ?_⟩
  · rw [← ZeroTraceSobolev.gradient_ofH10Function, hu]
    exact bilinear_sample_energy hγ j z (pow_pos (by norm_num) _) ν lam f hf
  · let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
    intro φ
    exact (hw.2 φ).trans (by rw [newton_h10_test hLp hb hdiv φ, neg_neg]; rfl)
  · intro S T
    have hform : HilbertVec.ofVec ∘ g = Newton.newtonField z r b := rfl
    have he (x y : Vec d) : ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ =
        euclideanDist x y := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    simp only [he] at hH
    have hS : S ≤ ENNReal.ofReal ((C / (1 - (1 / 2 : ℝ))) * r * lpNorm b ∞ μ /
        (3 : ℝ) ^ ((1 / 2 : ℝ) * (M : ℝ))) := by
      unfold S
      rw [hform]
      exact seminorm_le_of_scaled_bound (by positivity) (hH (1 / 2) (by norm_num) (by norm_num))
    have hT : T ≤ ENNReal.ofReal ((C / β) * r * lpNorm b ∞ μ /
        (3 : ℝ) ^ ((1 - β) * (M : ℝ))) := by
      unfold T
      rw [hform]
      have h := hH (1 - β) (sub_pos.mpr hβ₁) (by linarith only [hβ])
      simp only [sub_sub_cancel] at h
      exact seminorm_le_of_scaled_bound (by positivity) h
    refine ⟨hS.trans_lt ENNReal.ofReal_lt_top, hT.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    have hS' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    have hT' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
    have hr : 0 ≤ r := pow_nonneg (by norm_num) _
    have hb0 : 0 ≤ lpNorm b ∞ μ := lpNorm_nonneg
    rw [ENNReal.toReal_ofReal (by positivity)] at hS'
    rw [ENNReal.toReal_ofReal (by positivity)] at hT'
    have hhalf : (1 / 2 : ℝ) * (M : ℝ) = (M : ℝ) / 2 := by ring
    rw [hhalf] at hS'
    have hs := mul_le_mul_of_nonneg_left hS'
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((M : ℝ) / 2))
    have ht := mul_le_mul_of_nonneg_left hT'
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((1 - β) * (M : ℝ)))
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne'] at hs ht
    have ht' := mul_le_mul_of_nonneg_left ht hβ.le
    have hβC : β * (C / β * r * lpNorm b ∞ μ) = C * r * lpNorm b ∞ μ := by
      field_simp [hβ.ne']
    rw [hβC] at ht'
    have hbt := mul_le_mul_of_nonneg_left hb' (mul_nonneg hC.le hr)
    norm_num at hs
    rw [mul_assoc β]
    linarith only [hs, ht', hbt]

end SpontaneousStochasticity.Bilinear
