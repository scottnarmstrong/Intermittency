module

public import SpontaneousStochasticity.Brown.Correction
public import SpontaneousStochasticity.Brown.Contraction
public import SpontaneousStochasticity.Frozen.Defs.AnchoredStream
import AnomalousScaling.Exports.LagrangianP2Rot
public import SpontaneousStochasticity.Brown.Forcing
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-!
# One discounted resolvent factor on a cube `y + □_L` (Lemma 13.1(b), 10:33–35)

Adapted from an earlier version of the SpontaneousStochasticity library (the lemmas
`brownian_undiscountedLp_bound` and `brownian_oneFactor_sample`), which treat the cube centred at `0`; here
the centre `z` is arbitrary, since the event `Q(y + □_L, ε)` is not translated. The undiscounted solutions `u`
(of `-∇·a∇u = w := f − λu`) and `v` (of `-σ̄Δv = w`) are compared through the Newtonian lift of `w`
and the hypothesis `hCompare` (supplied by `llres_zero`); the discount is restored by SS's public
`brownianDirichlet_shift_correction_bound`. SS's version bounds `λR_λf − λR̄_λf` by `4C E λ τ ‖f‖`.
-/

public section

open SpontaneousStochasticity
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open Homogenization Homogenization.Book.Ch02 MeasureTheory Resolvent ZeroTraceSobolev Brown
open scoped ENNReal

namespace LagrangianIntermittency.Invariance.Resolvent

variable {d : ℕ}

private theorem llres_undiscountedLp_bound
    {Q : Set (Vec d)} (u v : ScalarL2 Q) {e b : ℝ} (he : 0 < e) (hb : 0 ≤ b)
    (h : ENNReal.ofReal e * eLpNorm ⇑(u - v) ∞ (volume.restrict Q) ≤ ENNReal.ofReal b) :
    MemLp ⇑(u - v) ∞ (volume.restrict Q) ∧
      lpNorm ⇑(u - v) ∞ (volume.restrict Q) ≤ b / e := by
  have hf : eLpNorm ⇑(u - v) ∞ (volume.restrict Q) < ∞ := by
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr he)] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  refine ⟨hf, (le_div_iff₀ he).2 ?_⟩
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal he.le, ENNReal.toReal_ofReal hb,
    toReal_eLpNorm] at hr
  rwa [mul_comm]

variable [NeZero d]

/-- **One discounted factor.** Given the Newtonian lift `hNewton` (constant `C`) and the zero-rate comparison
`hCompare` on the cube `openCube z (3^L)` with error `E`, the normalized resolvents `λR_λ` (anchored viscous
field `j`, viscosity `nu`) and `λR̄_λ` (`σ̄ = sigma`) differ by at most `4 C E λ 3^{2L}/σ̄` in `L^∞ → L^∞`. -/
theorem llres_oneFactor
    {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (z : Vec d) (L : ℤ) (nu sigma : Set.Ioi (0 : ℝ)) (E : ℝ) (hE : 0 ≤ E)
    (C : ℝ) (hC : 0 < C)
    (hNewton : ∀ (z : Vec d) (m : ℤ) (w : Vec d → ℝ),
      let a := (3 : ℝ) ^ m
      let Q := openCube z a
      let mu := volume.restrict Q
      MemLp w ∞ mu →
      ∃ (g : Vec d → Vec d) (K : ℝ), 0 ≤ K ∧
        (3 : ℝ) ^ ((m : ℝ) / 2) * K ≤ C * a * lpNorm w ∞ mu ∧
        (∀ x ∈ Q, ∀ y ∈ Q, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) ∧
        (∀ φ : H10Function Q,
          ∫ x in Q, vecDot (g x) (φ.toH1Function.grad x) =
            -(∫ x in Q, w x * φ.toH1Function.toFun x)))
    (hCompare :
      let Q := openCube z ((3 : ℝ) ^ L)
      ∀ (g : Vec d → Vec d) (K : ℝ), 0 ≤ K →
        (∀ x ∈ Q, ∀ y ∈ Q, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) →
        ∀ (u v : H10Function Q),
          IsDivFormWeakSolutionOn
            (fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x) Q u.toH1Function g →
          IsDivFormWeakSolutionOn (fun _ => sigma.1 • (1 : Mat d)) Q v.toH1Function g →
          ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ))) *
            eLpNorm (fun x => u.toH1Function.toFun x - v.toH1Function.toFun x)
              ∞ (volume.restrict Q) ≤
            ENNReal.ofReal (E * sigma.1⁻¹ * (3 : ℝ) ^ ((L : ℝ) / 2) * K))
    (lam : Set.Ioi (0 : ℝ)) :
    let a := (3 : ℝ) ^ L
    let Q := openCube z a
    let mu := volume.restrict Q
    let A := lam.1 • brownianViscousResolvent hg j z a nu lam.property.le
    let B := lam.1 • (toL2.comp (brownianDirichlet z a sigma lam.property.le))
    ∀ f : ScalarL2 Q, MemLp f ∞ mu →
      lpNorm ⇑(A f - B f) ∞ mu ≤
        (4 * C) * E * (lam.1 * (3 : ℝ) ^ (2 * L) / sigma.1) * lpNorm f ∞ mu := by
  intro a Q mu A B f hf
  let R := killedResolvent hg j z a nu.property lam.property.le f
  let u := toL2 R
  let w := f - lam.1 • u
  let S := brownianDirichlet z a sigma (le_refl 0) w
  let v := toL2 S
  have hA : A f = lam.1 • u := by
    change lam.1 • brownianViscousResolvent hg j z a nu lam.property.le f = _
    rw [brownianViscousResolvent_apply]
  have hcontract := brownianViscousResolvent_discounted_contract hg j z a nu lam.property f hf
  change MemLp (A f) ∞ mu ∧ lpNorm (A f) ∞ mu ≤ lpNorm f ∞ mu at hcontract
  have hw : MemLp w ∞ mu := brownian_memLp_sub f (lam.1 • u) hf (hA ▸ hcontract.1)
  have hwnorm : lpNorm w ∞ mu ≤ 2 * lpNorm f ∞ mu := calc
    _ ≤ lpNorm f ∞ mu + lpNorm ⇑(lam.1 • u) ∞ mu := brownian_lpNorm_sub_le _ _ hf
    _ ≤ lpNorm f ∞ mu + lpNorm f ∞ mu := add_le_add (le_refl _) (hA ▸ hcontract.2)
    _ = _ := by ring
  obtain ⟨g, K, hK, hsize, hHolder, hdiv⟩ := hNewton z L w hw
  obtain ⟨U, hU, hUweak⟩ := killedResolvent_exists_weak_lift hg j z a nu.property
    lam.property.le f
  have hUval : u = U.toH1Function.toScalarL2 := by
    change toL2 (killedResolvent hg j z a nu.property lam.property.le f) = _
    rw [← hU, toL2_ofH10Function]
  have hUae := U.toH1Function.coeFn_toScalarL2
  rw [← hUval] at hUae
  have hwAe : ⇑w =ᵐ[mu] fun x => f x - lam.1 * U.toH1Function.toFun x := by
    filter_upwards [Lp.coeFn_sub f (lam.1 • u), Lp.coeFn_smul lam.1 u, hUae]
      with x hx hx' hx''
    exact hx.trans (congrArg (f x - ·) (hx'.trans (congrArg (lam.1 * ·) hx'')))
  have hUs : IsScalarForcedWeakSolution _ Q w U.toH1Function :=
    hUweak.congr_datum hwAe
  let hQ := killed_openCube_domain z a
  obtain ⟨V, hV⟩ := killed_exists_h10_lift hQ S
  have hVval : v = V.toH1Function.toScalarL2 := by
    change toL2 S = _
    rw [← hV, toL2_ofH10Function]
  have hVae := V.toH1Function.coeFn_toScalarL2
  rw [← hVval] at hVae
  have hVs : IsScalarForcedWeakSolution (fun _ => sigma.1 • (1 : Mat d)) Q w V.toH1Function := by
    have hVw := (brownianDirichlet_weak_iff z a sigma (le_refl 0) w S).2 rfl
    rw [← hV] at hVw
    simpa only [zero_mul, sub_zero] using (killed_weak_lift_iff hQ w V).1 hVw
  have hweak {a₀ : CoeffField d} {F : H1Function Q}
      (h : IsScalarForcedWeakSolution a₀ Q w F) : IsDivFormWeakSolutionOn a₀ Q F g :=
    isDivFormWeakSolutionOn_def.2 fun φ => (h.2 φ).trans (by rw [hdiv φ, neg_neg])
  have hCmp := hCompare g K hK hHolder U V (hweak hUs) (hweak hVs)
  have hAe : ⇑(u - v) =ᵐ[mu] fun x => U.toH1Function.toFun x - V.toH1Function.toFun x := by
    filter_upwards [Lp.coeFn_sub u v, hUae, hVae] with x hx h1 h2
    exact hx.trans (congrArg₂ (· - ·) h1 h2)
  have hweight : 0 < (3 : ℝ) ^ (-(L : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hgain : 0 ≤ E * sigma.1⁻¹ := mul_nonneg hE (inv_nonneg.mpr sigma.property.le)
  have hscaled :
      ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ))) * eLpNorm ⇑(u - v) ∞ mu ≤
        ENNReal.ofReal (E * sigma.1⁻¹ * (C * a * lpNorm w ∞ mu)) := by
    rw [eLpNorm_congr_ae hAe]
    refine hCmp.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsize hgain
  have hn := llres_undiscountedLp_bound u v hweight
    (mul_nonneg hgain (mul_nonneg (mul_nonneg hC.le (zpow_nonneg (by norm_num) _))
      lpNorm_nonneg)) hscaled
  have hcorr := brownianDirichlet_shift_correction_bound z a sigma lam.property u f hn.1
  change lpNorm ⇑(lam.1 • u - B f) ∞ mu ≤ _ at hcorr
  rw [hA]
  have hTwoLam : 0 ≤ 2 * lam.1 := mul_nonneg (by norm_num) lam.property.le
  refine hcorr.trans ((mul_le_mul_of_nonneg_left hn.2 hTwoLam).trans ?_)
  have ha : (3 : ℝ) ^ (-(L : ℝ)) = a⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_intCast]
  rw [ha, div_inv_eq_mul]
  have ha0 : 0 ≤ a := zpow_nonneg (by norm_num) _
  have hnorm := mul_le_mul_of_nonneg_left hwnorm
    (mul_nonneg (mul_nonneg hTwoLam (mul_nonneg hgain (mul_nonneg hC.le ha0))) ha0)
  have ha2 : a * a = (3 : ℝ) ^ (2 * L) := by
    change (3 : ℝ) ^ L * (3 : ℝ) ^ L = _
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), two_mul]
  calc
    _ = (2 * lam.1 * (E * sigma.1⁻¹ * (C * a)) * a) * lpNorm w ∞ mu := by ring
    _ ≤ (2 * lam.1 * (E * sigma.1⁻¹ * (C * a)) * a) * (2 * lpNorm f ∞ mu) := hnorm
    _ = _ := by rw [← ha2, div_eq_mul_inv]; ring

end LagrangianIntermittency.Invariance.Resolvent
