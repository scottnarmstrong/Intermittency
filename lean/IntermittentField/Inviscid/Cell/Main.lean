module

public import IntermittentField.Inviscid.Cell.Det
public import IntermittentField.Inviscid.Cell.Prob
public import IntermittentField.Inviscid.Cell.Cover
public import IntermittentField.Inviscid.Derivative.Family
public import IntermittentField.Inviscid.Derivative.Quotient
public import IntermittentField.Inviscid.PreA.MomentsE
public import IntermittentField.Inviscid.PreA.AdjointBounds
public import IntermittentField.Inviscid.PreB.Holder
public import SpontaneousStochasticity.Credit.Cascade.Rate

import IntermittentField.Inviscid.Derivative.Pairing
import IntermittentField.Inviscid.PreA.Adjoint
import AnomalousScaling.Prelim.HomogDet.Transport
import SpontaneousStochasticity.Pairing.Law

/-!
# (e.inv.cell): the pairing on one cell, expectation of the supremum (07:80-92)
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling DivergenceFormProcess.Form Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open SpontaneousStochasticity SpontaneousStochasticity.Newton
open scoped ENNReal

namespace IntermittentField

/-- The real inequalities of (e.inv.normalization): the deterministic pairing bound of `ivcell_det_pairing`
is at most `c Θ (1+E) r² (1+S)²`, with `r = 3^{(1-α)X/2} ≥ 1`, `t = 3^{-βn} ≥ 1`, `w = s⁻¹ 3^{αn} ≤ 4`. -/
private theorem ivcell_alg {T V s Θ S E r t Cu Cv KG w K : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V) (hs : 0 ≤ s)
    (hΘ : 0 ≤ Θ) (hS : 0 ≤ S) (hE : 0 ≤ E) (hr : 1 ≤ r) (ht : 1 ≤ t) (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hKG : 0 ≤ KG) (hw0 : 0 ≤ w) (hw : w ≤ 4) (hK : 1 ≤ K) :
    T * V * s * Θ * ((1 + K * S) * t * (Cu * r)) *
        ((1 + K * S) * t * (Cv * r * (1 + E)) + w * KG) ≤
      (T * V * s * t ^ 2 * K ^ 2 * Cu * (Cv + 4 * KG)) * (Θ * (1 + E) * r ^ 2 * (1 + S) ^ 2) := by
  have hb : 1 + K * S ≤ K * (1 + S) := by nlinarith
  have hb1 : 1 ≤ K * (1 + S) := by nlinarith
  have hbt : 1 ≤ K * (1 + S) * t := by nlinarith
  have hrE : 1 ≤ r * (1 + E) := by nlinarith
  have h1 : (1 + K * S) * t * (Cu * r) ≤ K * (1 + S) * t * (Cu * r) := by gcongr
  have h2 : (1 + K * S) * t * (Cv * r * (1 + E)) + w * KG ≤
      K * (1 + S) * t * (r * (1 + E)) * (Cv + 4 * KG) := by
    have e1 : (1 + K * S) * t * (Cv * r * (1 + E)) ≤ K * (1 + S) * t * (Cv * (r * (1 + E))) := by
      rw [← mul_assoc Cv]; gcongr
    have e2 : w * KG ≤ K * (1 + S) * t * (r * (1 + E)) * (4 * KG) := by
      have : (4 : ℝ) ≤ K * (1 + S) * t * (r * (1 + E)) * 4 := by nlinarith
      nlinarith
    nlinarith
  have hA : 0 ≤ T * V * s * Θ := by positivity
  calc _ ≤ T * V * s * Θ * (K * (1 + S) * t * (Cu * r)) *
        (K * (1 + S) * t * (r * (1 + E)) * (Cv + 4 * KG)) := by
        gcongr
    _ = _ := by ring

variable {d : ℕ} [NeZero d]

open scoped Classical in
/-- The pairing `ν ∫_Q χ ∇u^ν·∇v^ν_g` of (e.inv.cell), with `u^ν = u^ν_0[ξ]` (`ivderiv_grad`) and `v^ν_g`
the adjoint solution (`ivpre_adj`); the junk value `0` is taken off `L^∞(D)`. -/
@[expose] noncomputable def ivcell_pairing (hd : 2 ≤ d) (ξ : Vec d) (ν : {v : ℝ // 0 < v}) (Q : Set (Vec d))
    (χ : Vec d → ℝ) (g : Vec d → ℝ) (ω : ℤ → ShellField d) : ℝ :=
  if hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)) then
    ν.1 * ∫ x in Q, χ x * vecDot (hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (ivpre_adj hd ν ω g hg)) x) (hilbertVectorL2ToVectorL2 (ivderiv_grad ξ ω ν.1) x)
  else 0

omit [NeZero d] in
/-- A weak solution on `W = □_0` as a solution on `cube 0 0`, with the given a.e. data. -/
private theorem ivcell_transport {a : CoeffField d} {g : Vec d → Vec d} {f : Vec d → ℝ} {f' : Vec d → Vec d}
    (W : Set (Vec d)) (hW : W = cube (0 : Vec d) 0) (u : H1Function W) (hu : IsDivFormWeakSolutionOn a W u g)
    (h1 : u.toFun =ᵐ[volume.restrict W] f) (h2 : u.grad =ᵐ[volume.restrict W] f') :
    ∃ u' : H1Function (cube (0 : Vec d) 0), IsDivFormWeakSolutionOn a (cube 0 0) u' g ∧
      u'.toFun =ᵐ[volume.restrict (cube 0 0)] f ∧ u'.grad =ᵐ[volume.restrict (cube 0 0)] f' := by
  subst hW
  exact ⟨u, hu, h1, h2⟩

omit [NeZero d] in
/-- A Hölder bound in the Euclidean distance with a positive exponent gives continuity. -/
private theorem ivcell_cont_of_holder {f : Vec d → Vec d} {s : Set (Vec d)} {K θ : ℝ} (hθ : 0 < θ)
    (h : ∀ x ∈ s, ∀ y ∈ s, euclideanDist (f x) (f y) ≤ K * euclideanDist x y ^ θ) : ContinuousOn f s := by
  refine continuousOn_pi.2 fun i x hx ↦ ?_
  have hc : Continuous fun y : Vec d ↦ euclideanDist x y := by
    have e1 (y : Vec d) : euclideanDist x y = ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    simp only [e1]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_const.sub continuous_id) |>.norm
  have h0 : Filter.Tendsto (fun y ↦ K * euclideanDist x y ^ θ) (𝓝[s] x) (𝓝 0) := by
    have := (((hc.rpow_const fun _ ↦ Or.inr hθ.le).const_mul K).tendsto x)
    simp only [euclideanDist, sub_self, euclideanNorm_zero, Real.zero_rpow hθ.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) h0)
  rw [Real.dist_eq]
  exact (abs_coordinate_le_euclideanNorm (f y - f x) i).trans ((h y hy x hx).trans_eq (by rw [euclideanDist_comm y x]))

/-- The pairing of `u = u^ν_0[ξ]` and `v = v^ν_g` on one cell: `u` and `v` are given continuous
representatives on `D̄` with the Hölder bounds, and `ivcell_det_pairing` is applied. -/
private theorem ivcell_pt {γ cstar : ℝ} (hc : 0 < cstar) (hγ : 0 < γ) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hd : 2 ≤ d) (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ)
    (hβ : Creg * Real.sqrt γ < 1 / 2) (ν : {v : ℝ // 0 < v}) {n : ℤ} (hn : n ≤ 0) (z : Vec d)
    (hU : openCube z ((3 : ℝ) ^ (n + 1)) ⊆ cube (0 : Vec d) 0) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M)
    (hfin : skewSize (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n) n (openCube z ((3 : ℝ) ^ (n + 1)))
      (fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y) ≠ ⊤)
    (ξ : Vec d) (hE : ivpre_E M ν ω ≠ ⊤) {Cu Cv KG r : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hKG : 0 ≤ KG)
    (hr : 1 ≤ r)
    (hw : (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n)⁻¹ *
      (3 : ℝ) ^ ((1 - Creg * Real.sqrt γ) * (n : ℝ)) ≤ 4)
    (hup : ∃ w : Vec d → ℝ, ContinuousOn w (closure (cube (0 : Vec d) 0)) ∧
      w =ᵐ[volume.restrict (cube (0 : Vec d) 0)] TwoLevel.solutionFun (cube (0 : Vec d) 0) (cube_isDomain 0 0)
        (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 ∧
      ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
        |w x - w y| ≤ Cu * r * euclideanDist x y ^ (1 - Creg * Real.sqrt γ))
    (g : Vec d → ℝ) (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (hg1 : lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1)
    (hvp : ∃ w : Vec d → ℝ, ContinuousOn w (closure (cube (0 : Vec d) 0)) ∧
      w =ᵐ[volume.restrict (cube (0 : Vec d) 0)] ZeroTraceSobolev.toL2 (ivpre_adj hd ν ω g hg) ∧
      ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
        |w x - w y| ≤ Cv * r * (1 + (ivpre_E M ν ω).toReal) * euclideanDist x y ^ (1 - Creg * Real.sqrt γ))
    (hG : ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      euclideanDist (WithLp.ofLp (newtonField 0 1 g x)) (WithLp.ofLp (newtonField 0 1 g y)) ≤
        KG * euclideanDist x y ^ (1 - Creg * Real.sqrt γ))
    (χ : Vec d → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ openCube z ((3 : ℝ) ^ n)) :
    |ivcell_pairing hd ξ ν (openCube z ((3 : ℝ) ^ n)) χ g ω| ≤
      ((PairingScaling.pairingTestSize n χ).toReal * (volume (openCube z ((3 : ℝ) ^ n))).toReal *
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n * ((3 : ℝ) ^ (-(Creg * Real.sqrt γ) * (n : ℝ))) ^ 2 *
        (4 * (d : ℝ) ^ 6) ^ 2 * Cu * (Cv + 4 * KG)) *
      ((Pairing.localPairingRandomScore (ivbridge_shellLaw M hM hc) Creg n ν z ω).toReal *
        (1 + (ivpre_E M ν ω).toReal) * r ^ 2 * (1 + (skewSize (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n) n
          (openCube z ((3 : ℝ) ^ (n + 1))) (fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y)).toReal) ^ 2) := by
  classical
  have hγM : M.gamma = γ := hM.1
  subst hγM
  set β := Creg * Real.sqrt M.gamma with hβdef
  have hθ : 0 < 1 - β := by linarith only [hβ]
  have hE0 : 0 ≤ (ivpre_E M ν ω).toReal := ENNReal.toReal_nonneg
  -- `u`
  obtain ⟨wu, hwuc, hwuae, hwuH⟩ := hup
  obtain ⟨u0, h0, hsol, -, -, -, hu_fun, hu_grad⟩ := ivpre_affineDirichlet ν ω ξ
  obtain ⟨u1, hu1w, hu1f, hu1g⟩ := ivcell_transport _ (cube_zero_eq 0).symm u0 hsol.isDivFormWeakSolutionOn
    hu_fun hu_grad
  obtain ⟨u, hu_fun', hu_grad'⟩ := ivcell_h1_ae u1 (hwuae.trans hu1f.symm)
  have hu_weak : IsDivFormWeakSolutionOn (coeffField ν.1 0 ω).toFun (cube (0 : Vec d) 0) u (fun _ ↦ 0) :=
    fun φ ↦ by rw [hu_grad']; exact hu1w φ
  -- `v`
  obtain ⟨Ks, hKs, hsup⟩ := ivpre_adj_sup hd
  obtain ⟨wv, hwvc, hwvae, hwvH⟩ := hvp
  obtain ⟨v0, hv0, hv0w, -⟩ := hsup M ν ω (Gauge.lowerTailGood_of_omegaReg hγ ⟨ω, hω⟩) hE g hg hg1
  have hvL2 : ZeroTraceSobolev.toL2 (ivpre_adj hd ν ω g hg) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      v0.toH1Function.toFun := by
    rw [← hv0, ZeroTraceSobolev.toL2_ofH10Function]
    exact v0.toH1Function.coeFn_toScalarL2
  obtain ⟨v, hv_fun, hv_grad⟩ := ivcell_h1_ae v0.toH1Function (hwvae.trans hvL2)
  have hv_weak : IsDivFormWeakSolutionOn (adjointCoeffField (coeffField ν.1 0 ω).toFun) (cube (0 : Vec d) 0) v
      (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) := fun φ ↦ by rw [hv_grad]; exact hv0w φ
  have hPu : 0 ≤ Cu * r := mul_nonneg hCu (by linarith only [hr])
  have hPv : 0 ≤ Cv * r * (1 + (ivpre_E M ν ω).toReal) :=
    mul_nonneg (mul_nonneg hCv (by linarith only [hr])) (by linarith only [hE0])
  have hD := ivcell_det_pairing hc hγ M hM Creg hβ₀ hβ ν hn z hU hω hfin u v _ hu_weak hv_weak
    (hu_fun' ▸ hwuc) (hv_fun ▸ hwvc) (ivcell_cont_of_holder hθ hG) hPu hPv hKG
    (fun x hx y hy ↦ by rw [hu_fun']; exact hwuH x hx y hy) (fun x hx y hy ↦ by rw [hv_fun]; exact hwvH x hx y hy)
    hG χ hχ hχc hχs
  -- the pairing is the integral of `∇u · ∇v`
  have hQD : openCube z ((3 : ℝ) ^ n) ⊆ cube (0 : Vec d) 0 := by
    refine Set.Subset.trans ?_ hU
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.ball_subset_ball (by gcongr <;> norm_num)
  have hv' : ZeroTraceSobolev.gradient (ivpre_adj hd ν ω g hg) = v0.toH1Function.gradToHilbertVectorL2 := by
    rw [← hv0, ZeroTraceSobolev.gradient_ofH10Function]
  have hA : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ivpre_adj hd ν ω g hg)) x = v.grad x := by
    filter_upwards [ivderiv_grad_ae v0.toH1Function] with x hx
    rw [hv', hx, hv_grad]
  have hB : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
      hilbertVectorL2ToVectorL2 (ivderiv_grad ξ ω ν.1) x = u.grad x := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ivderiv_grad ξ ω ν.1),
      Lp.coeFn_add (ivderiv_X ξ) (ZeroTraceSobolev.gradient (ivderiv_w ξ ω ν.1)),
      Lp.coeFn_const (p := 2) (μ := volumeMeasureOn (cube (0 : Vec d) 0)) (HilbertVec.ofVec ξ),
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ivderiv_w ξ ω ν.1)), hu1g]
      with x h1 h2 h3 h4 h5
    rw [h1, hu_grad', h5]
    change (((ivderiv_X ξ + ZeroTraceSobolev.gradient (ivderiv_w ξ ω ν.1)) x).toVec) = _
    rw [h2, Pi.add_apply]
    rw [ivderiv_w_eq] at h4 ⊢
    have h3' : (ivderiv_X ξ : Vec d → HilbertVec d) x = HilbertVec.ofVec ξ := h3
    rw [h3']
    rw [solutionGrad, h4]
    funext i
    rfl
  have hint : ivcell_pairing hd ξ ν (openCube z ((3 : ℝ) ^ n)) χ g ω =
      ν.1 * ∫ x in openCube z ((3 : ℝ) ^ n), χ x * vecDot (u.grad x) (v.grad x) := by
    simp only [ivcell_pairing, hg, ↓reduceDIte]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQD hA, ae_restrict_of_ae_restrict_of_subset hQD hB]
      with x h1 h2
    rw [h1, h2, vecDot_comm]
  rw [hint]
  have hs : 0 < sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n := (Annealed.sigmaBar _ _).2
  have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine hD.trans (ivcell_alg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hs.le ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hE0 hr (Real.one_le_rpow (by norm_num) (by nlinarith [mul_nonneg hβ₀ (neg_nonneg.2 hn')])) hCu hCv hKG
    (mul_nonneg (inv_nonneg.2 hs.le) (Real.rpow_nonneg (by norm_num) _)) hw ?_)
  nlinarith [one_le_pow₀ hd1 (n := 6)]


omit [NeZero d] in
/-- From the real pointwise bound to the `ℝ≥0∞` form used by `ivcell_expect_sup_le`. -/
private theorem ivcell_enn {P c₁ Θr Er r S : ℝ} {Θ E H : ℝ≥0∞} (hΘ : Θ = ENNReal.ofReal Θr)
    (hE : E = ENNReal.ofReal Er) (hS : ENNReal.ofReal S ≤ H) (hΘ0 : 0 ≤ Θr) (hE0 : 0 ≤ Er) (hc : 0 ≤ c₁)
    (hS0 : 0 ≤ S) (h : |P| ≤ c₁ * (Θr * (1 + Er) * r ^ 2 * (1 + S) ^ 2)) :
    ‖P‖ₑ ≤ ENNReal.ofReal c₁ * (Θ * (1 + E) * ENNReal.ofReal (r ^ 2) * (1 + H) ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs]
  calc ENNReal.ofReal |P| ≤ ENNReal.ofReal (c₁ * (Θr * (1 + Er) * r ^ 2 * (1 + S) ^ 2)) :=
        ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal c₁ * (ENNReal.ofReal Θr * (1 + ENNReal.ofReal Er) * ENNReal.ofReal (r ^ 2) *
        (1 + ENNReal.ofReal S) ^ 2) := by
      have h1 : ENNReal.ofReal (1 + Er) = 1 + ENNReal.ofReal Er := by
        rw [ENNReal.ofReal_add zero_le_one hE0, ENNReal.ofReal_one]
      have h2 : ENNReal.ofReal ((1 + S) ^ 2) = (1 + ENNReal.ofReal S) ^ 2 := by
        rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_add zero_le_one hS0, ENNReal.ofReal_one]
      have hA : 0 ≤ Θr * (1 + Er) := mul_nonneg hΘ0 (by linarith)
      rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (mul_nonneg hA (sq_nonneg r)),
        ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hΘ0, h1, h2]
    _ ≤ _ := by rw [hΘ, hE]; gcongr

omit [NeZero d] in
/-- `s⁻¹ 3^{(1-β)n} ≤ 4` from `σ_0 ≥ 1/2` and `σ_0 ≤ 2·3^{-γn} s` (e.inv.shom). -/
private theorem ivcell_w {s σ γ β : ℝ} {n : ℤ} (hn : n ≤ 0) (hs : 0 < s) (h0 : 1 / 2 ≤ σ)
    (h : σ ≤ 2 * (3 : ℝ) ^ (γ * (((0 : ℤ) - n : ℤ) : ℝ)) * s) (hβ : γ + β ≤ 1) :
    s⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) ≤ 4 := by
  have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
  have e : (3 : ℝ) ^ (γ * (((0 : ℤ) - n : ℤ) : ℝ)) * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) =
      (3 : ℝ) ^ ((1 - β - γ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  have h1 : (3 : ℝ) ^ ((1 - β - γ) * (n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  have hE : 0 < (3 : ℝ) ^ (γ * (((0 : ℤ) - n : ℤ) : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hF : 0 < (3 : ℝ) ^ ((1 - β) * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [inv_mul_le_iff₀ hs]
  nlinarith [mul_pos hE hF]

omit [NeZero d] in
private theorem ivcell_ofReal_prod {c a b y k : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) (hk : 0 ≤ k) :
    ENNReal.ofReal c * (ENNReal.ofReal a * (1 + ENNReal.ofReal b) * ENNReal.ofReal y * (1 + ENNReal.ofReal k) ^ 2) =
      ENNReal.ofReal (c * (a * (1 + b) * y * (1 + k) ^ 2)) := by
  have h1 : ENNReal.ofReal (1 + b) = 1 + ENNReal.ofReal b := by
    rw [ENNReal.ofReal_add zero_le_one hb, ENNReal.ofReal_one]
  have h2 : ENNReal.ofReal ((1 + k) ^ 2) = (1 + ENNReal.ofReal k) ^ 2 := by
    rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_add zero_le_one hk, ENNReal.ofReal_one]
  have hA : 0 ≤ a * (1 + b) := mul_nonneg ha (by linarith)
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (mul_nonneg hA hy),
    ENNReal.ofReal_mul hA, ENNReal.ofReal_mul ha, h1, h2]

omit [NeZero d] in
/-- The last inequality of (e.inv.cell): the constants of the pointwise bound against `C`. -/
private theorem ivcell_final {T Cχ V s R R' t K2 CH nξ CAK Cθ Fn S0 : ℝ} (hT : T ≤ Cχ) (hT0 : 0 ≤ T)
    (hsR0 : 0 ≤ s * R) (hsR : s * R ≤ 18 * S0 * R') (hV : 0 ≤ V) (ht : 0 ≤ t) (hK : 0 ≤ K2) (hCH : 0 ≤ CH) (hn : 0 ≤ nξ)
    (hA : 0 ≤ CAK) (hCθ : 0 ≤ Cθ) (hF : 0 ≤ Fn) (hR' : 0 ≤ R') :
    T * V * s * t * K2 * (CH * nξ) * CAK * (R * (Cθ * Fn)) ≤
      (K2 * CH * CAK * (Cθ * (18 * S0) * Fn) + 1) * (Cχ * nξ * V * t * R') := by
  have hC0 : 0 ≤ Cχ := hT0.trans hT
  have h0 : 0 ≤ T * V * t * K2 * (CH * nξ) * CAK := by positivity
  have h1 : 0 ≤ K2 * CH * CAK * (Cθ * Fn) := by positivity
  calc T * V * s * t * K2 * (CH * nξ) * CAK * (R * (Cθ * Fn))
      = (T * V * t * K2 * (CH * nξ) * CAK) * (s * R) * (Cθ * Fn) := by ring
    _ ≤ (Cχ * V * t * K2 * (CH * nξ) * CAK) * (18 * S0 * R') * (Cθ * Fn) := by gcongr
    _ = (K2 * CH * CAK * (Cθ * (18 * S0) * Fn)) * (Cχ * nξ * V * t * R') := by ring
    _ ≤ _ := by
      have : 0 ≤ Cχ * nξ * V * t * R' := by positivity
      nlinarith

omit [NeZero d] in
/-- `s (ν/s)^κ ≤ 18 S₀ (ν/s₀)^κ` for `s ≤ 18 s₀`, `s₀ ≤ S₀`, `κ ≤ 1`. -/
private theorem ivcell_sRate {s s₀ S₀ ν κ : ℝ} (hs : 0 < s) (hs₀ : 0 < s₀) (hν : 0 < ν) (hκ0 : 0 < κ) (hκ : κ < 1)
    (h18 : s ≤ 18 * s₀) (hS : s₀ ≤ S₀) : s * (ν / s) ^ κ ≤ 18 * S₀ * (ν / s₀) ^ κ := by
  have hq : 0 < s / s₀ := by positivity
  have hq18 : s / s₀ ≤ 18 := by rw [div_le_iff₀ hs₀]; linarith only [h18]
  have e1 : s * (ν / s) ^ κ = s₀ * (ν / s₀) ^ κ * (s / s₀) ^ (1 - κ) := by
    rw [Real.rpow_sub hq, Real.rpow_one, show ν / s = (ν / s₀) / (s / s₀) by field_simp,
      Real.div_rpow (by positivity) hq.le]
    field_simp
  have h1 : (s / s₀) ^ (1 - κ) ≤ 18 := by
    calc (s / s₀) ^ (1 - κ) ≤ 18 ^ (1 - κ) := Real.rpow_le_rpow hq.le hq18 (by linarith only [hκ])
      _ ≤ 18 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hκ0])
      _ = 18 := Real.rpow_one _
  rw [e1]
  have : 0 ≤ (ν / s₀) ^ κ := by positivity
  nlinarith [mul_nonneg hs₀.le this, mul_nonneg (sub_nonneg.2 hS) this]

theorem ivcell_pairing_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg →
      ∃ κ₁ γA : ℝ, 0 < κ₁ ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ C : ℝ, 0 < C ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ s₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 s₀) →
        ∀ ν : {v : ℝ // 0 < v}, ν.1 ≤ s₀ → ∀ n : ℤ, n ≤ 0 → ∀ z : Vec d, cube z (n + 1) ⊆ cube 0 0 →
        ∀ (ξ : Vec d) (χ : Vec d → ℝ) (Cχ : ℝ), 0 ≤ Cχ → ContDiff ℝ 1 χ → HasCompactSupport χ →
          tsupport χ ⊆ cube z n → SpontaneousStochasticity.PairingScaling.pairingTestSize n χ ≤ ENNReal.ofReal Cχ →
          ∫⁻ ω, ⨆ g ∈ {g | IvderivBall d g}, ‖ivcell_pairing hd ξ ν (cube z n) χ g ω‖ₑ ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * Cχ * vecNorm ξ * (volume (cube z n)).toReal *
              (3 : ℝ) ^ (-2 * (1 - ivpre_alpha Creg γ) * (n : ℝ)) * (ν.1 / s₀) ^ κ₁) := by
  obtain ⟨fH, CH, kH, hfH, hCH, hkH, hhold⟩ := ivpre_holder d hd cstar hc
  obtain ⟨fA, CA, kA, hfA, hCA, hkA, hadj⟩ := ivpre_adjoint d hd cstar hc
  obtain ⟨KN, hKN, hnewton⟩ := ivpre_newton_holder hd
  obtain ⟨Cup, γU, hCup, hγU, hup⟩ := ivcell_upper_majorant d hd cstar hc
  obtain ⟨γS, hγS, hσ⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  have hC1 : 2 ≤ max fH fA := hfH.trans (le_max_left _ _)
  have hkC : 11 ≤ max kH kA := hkH.trans (le_max_left _ _)
  obtain ⟨CtH, hCtH, hH⟩ := hhold (max fH fA) (le_max_left _ _) (max kH kA) (le_max_left _ _)
  obtain ⟨CtA, hCtA, hA⟩ := hadj (max fH fA) (le_max_right _ _) (max kH kA) (le_max_right _ _)
  obtain ⟨CtM, hCtM, hM⟩ := ivpre_moments_E d cstar hc (max fH fA) hC1 (max kH kA) hkC
  refine ⟨max CtH (max CtA CtM), hCtH.trans (le_max_left _ _), fun Creg hCreg hreg ↦ ?_⟩
  obtain ⟨cb, Cθ, γθ, hcb, hcb1, hCθ, hγθ, hγθ32, hκ⟩ := Cascade.rateIterateStmt d cstar hc hd Creg hreg
  obtain ⟨hκ0, hκ1, hrate⟩ := hκ
  obtain ⟨γH, hγH, -, hHγ⟩ := hH Creg ((le_max_left _ _).trans hCreg)
  obtain ⟨γA, hγA, -, hAγ⟩ := hA Creg (((le_max_left _ _).trans (le_max_right _ _)).trans hCreg)
  obtain ⟨γM, hγM, -, hcap, hMγ⟩ := hM Creg (((le_max_right _ _).trans (le_max_right _ _)).trans hCreg)
  refine ⟨cb / Real.log 3, min (min (min γθ γH) (min γA γM)) (min (min γU γS) cstar), hκ0,
    lt_min (lt_min (lt_min hγθ hγH) (lt_min hγA hγM)) (lt_min (lt_min hγU hγS) hc), fun γ hγ hle ↦ ?_⟩
  have hl1 : γ ≤ γθ := hle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hl2 : γ ≤ γH := hle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hl3 : γ ≤ γA := hle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hl4 : γ ≤ γM := hle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hl5 : γ ≤ γU := hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hl6 : γ ≤ γS := hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hl7 : γ ≤ cstar := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hα, hq⟩ := hMγ γ hγ hl4
  obtain ⟨B, Cm, hB, hCm, hmom⟩ := hq 1
  obtain ⟨h, w, hw, hrt⟩ := hrate γ hγ hl1
  have hCr : 1 ≤ Creg := hCtH.trans ((le_max_left _ _).trans hCreg)
  have hβ0 : 0 < Creg * Real.sqrt γ := mul_pos (zero_lt_one.trans_le hCr) (Real.sqrt_pos.2 hγ)
  have hβ4 : Creg * Real.sqrt γ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl4) (zero_le_one.trans hCr)).trans hcap
  have hα1 : ivpre_alpha Creg γ < 1 := by unfold ivpre_alpha; linarith only [hβ0]
  have hα0 : 0 < ivpre_alpha Creg γ := by unfold ivpre_alpha; linarith only [hβ4]
  set B' := (B ^ (1 / 16 : ℝ)).toReal
  set Y' := (B ^ (1 / 4 : ℝ)).toReal
  set K' := Cup * Real.sqrt (32 / 7)
  set Fin := (1 + B') * Y' * (1 + K') ^ 2
  set KG := KN / (1 - ivpre_alpha Creg γ)
  set S0 := 8 * Real.sqrt (1 + cstar / γ)
  set Cs := Cθ / (cb * Real.sqrt γ) * (18 * S0) * Fin
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hKG : 0 ≤ KG := by have : 0 < 1 - ivpre_alpha Creg γ := by linarith only [hα1]
                          positivity
  have hFin : 0 ≤ Fin := by positivity
  refine ⟨(4 * (d : ℝ) ^ 6) ^ 2 * CH * (CA + 4 * KG) * Cs + 1, by positivity, fun M hM hrot s₀ hs₀ ν hν n hn z hz ξ χ Cχ
    hCχ hχ hχc hχs hχT ↦ ?_⟩
  have hs₀0 : 0 < s₀ := ν.2.trans_le hν
  have hP' := ivbridge_shellLaw M hM hc
  obtain ⟨hmeas, hfull, -⟩ := ivbridge_regEvent_properties M hM hc
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := (mem_ae_iff_prob_eq_one hmeas).2 hfull
  -- the diffusivity facts (e.inv.shom)
  obtain ⟨s₀', hs₀', hσ'⟩ := hσ γ hγ hl6 M hM
  have : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := by
    rw [comap_neBot_iff_frequently]
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.range (Subtype.val : {v : ℝ // 0 < v} → ℝ) :=
      eventually_nhdsWithin_of_forall fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ ⟨⟨x, hx⟩, rfl⟩
    exact hev.frequently
  have hs₀e : s₀' 0 = s₀ := tendsto_nhds_unique (hs₀' 0).2.1 hs₀
  rw [hs₀e] at hσ'
  set s := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n with hsdef
  have hs : 0 < s := (Annealed.sigmaBar _ _).2
  obtain ⟨hs1, hs2⟩ := (hσ' 0 ν).2.2.1 n hn
  have hσ0 : 1 / 2 ≤ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 :=
    le_trans (by linarith [Real.one_le_sqrt.2 ((one_le_div hγ).2 hl7)]) (hσ' 0 ν).2.2.2.1
  have hs18 : s ≤ 18 * s₀ := by linarith [(hσ' 0 ν).2.2.2.2 hν]
  have hSS : s₀ ≤ S0 := by
    obtain ⟨h1, -⟩ := (hσ' 0 ⟨min s₀ 1, lt_min hs₀0 one_pos⟩).2.2.2.2 (min_le_left _ _)
    have h2 := ((hσ' 0 ⟨min s₀ 1, lt_min hs₀0 one_pos⟩).2.1).2
    have h3 : profile (min s₀ 1) γ cstar 0 ≤ Real.sqrt (1 + cstar / γ) := by
      unfold profile
      refine Real.sqrt_le_sqrt ?_
      simp only [mul_zero, Real.rpow_zero, mul_one, div_eq_mul_inv]
      have hmin : (min s₀ 1) ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (lt_min hs₀0 one_pos).le (min_le_right s₀ 1) 2
      exact add_le_add_left hmin _
    simp only [Int.cast_zero] at h2
    linarith
  have hw4 := ivcell_w hn hs hσ0 hs2 (γ := γ) (β := Creg * Real.sqrt γ) (by linarith [hγθ32.trans' hl1])
  -- reduce to `openCube`
  rw [ivcell_cube_eq_openCube z n]
  replace hz : openCube z ((3 : ℝ) ^ (n + 1)) ⊆ cube (0 : Vec d) 0 := ivcell_cube_eq_openCube z (n + 1) ▸ hz
  replace hχs : tsupport χ ⊆ openCube z ((3 : ℝ) ^ n) := ivcell_cube_eq_openCube z n ▸ hχs
  let hP := ivbridge_shellLaw M hM hc
  let X := ivpre_X M hP ν (max fH fA) (ivpre_alpha Creg γ) (max kH kA)
  obtain ⟨Hm, hHm, hHge, hHq⟩ := hup γ hγ hl5 M hM ν n hn z
  have hHfin : ∀ᵐ ω ∂M.P.toMeasure, Hm ω < ⊤ := by
    refine ae_lt_top hHm ?_
    have := hHq 1 le_rfl
    rw [div_one, ENNReal.rpow_one] at this
    simp only [ENNReal.rpow_one] at this
    exact (this.trans_lt ENNReal.ofReal_lt_top).ne
  have hHol := hHγ γ hγ hl2 M hM ν (ivpre_alpha Creg γ) hα0 le_rfl
  have hAdj := hAγ γ hγ hl3 M hM ν (ivpre_alpha Creg γ) hα0 le_rfl
  have hβ2 : Creg * Real.sqrt γ < 1 / 2 := by linarith only [hβ4]
  have hF : ∀ᵐ ω ∂M.P.toMeasure, ∀ g ∈ {g | IvderivBall d g}, ‖ivcell_pairing hd ξ ν (openCube z ((3 : ℝ) ^ n)) χ g ω‖ₑ ≤
      ENNReal.ofReal ((PairingScaling.pairingTestSize n χ).toReal * (volume (openCube z ((3 : ℝ) ^ n))).toReal * s *
        ((3 : ℝ) ^ (-(Creg * Real.sqrt γ) * (n : ℝ))) ^ 2 * (4 * (d : ℝ) ^ 6) ^ 2 * (CH * vecNorm ξ) * (CA + 4 * KG)) *
      (Pairing.localPairingRandomScore hP Creg n ν z ω * (1 + ivpre_E M ν ω) *
        ENNReal.ofReal ((3 : ℝ) ^ ((1 - ivpre_alpha Creg γ) * (X ω : ℝ))) * (1 + Hm ω) ^ 2) := by
    filter_upwards [hreg, hHol, hAdj, hHfin] with ω hω hu hv hHf g hgb
    obtain ⟨hg, hg1⟩ := hgb
    obtain ⟨hEf, hvg⟩ := hv
    obtain ⟨wu, hwc, hwae, -, hwh⟩ := hu ξ
    obtain ⟨wv, hvc, hvae, -, -, hvh⟩ := hvg g hg hg1
    have hfin : skewSize s n (openCube z ((3 : ℝ) ^ (n + 1))) (fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y) ≠ ⊤ :=
      ne_top_of_le_ne_top hHf.ne (hHge ω)
    have hr : 1 ≤ (3 : ℝ) ^ ((1 - ivpre_alpha Creg γ) * (X ω : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by unfold ivpre_alpha; positivity)
    have hH2 : ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
        euclideanDist (WithLp.ofLp (newtonField 0 1 g x)) (WithLp.ofLp (newtonField 0 1 g y)) ≤
          KG * euclideanDist x y ^ (1 - Creg * Real.sqrt γ) := fun x hx y hy ↦ by
      have := hnewton (ivpre_alpha Creg γ) hα0 hα1 g hg hg1 x (by simpa [ivcell_cube_eq_openCube] using hx) y
        (by simpa [ivcell_cube_eq_openCube] using hy)
      exact this
    have hpt := ivcell_pt hc hγ M hM hd Creg hβ0.le hβ2 ν hn z hz hω hfin ξ hEf.ne (Cu := CH * vecNorm ξ) (Cv := CA)
      (KG := KG) (r := (3 : ℝ) ^ ((1 - ivpre_alpha Creg γ) * (X ω : ℝ) / 2)) (mul_nonneg hCH.le (vecNorm_nonneg ξ)) hCA.le hKG hr hw4
      ⟨wu, hwc, hwae, fun x hx y hy ↦ (hwh x hx y hy).trans_eq (by simp only [X, ivpre_X, ivpre_alpha]; ring)⟩ g hg hg1
      ⟨wv, hvc, hvae, hvh⟩ hH2 χ hχ hχc hχs
    have hrsq : ((3 : ℝ) ^ ((1 - ivpre_alpha Creg γ) * (X ω : ℝ) / 2)) ^ 2 =
        (3 : ℝ) ^ ((1 - ivpre_alpha Creg γ) * (X ω : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    have hc₁ : 0 ≤ (PairingScaling.pairingTestSize n χ).toReal * (volume (openCube z ((3 : ℝ) ^ n))).toReal * s *
        ((3 : ℝ) ^ (-(Creg * Real.sqrt γ) * (n : ℝ))) ^ 2 * (4 * (d : ℝ) ^ 6) ^ 2 * (CH * vecNorm ξ) *
        (CA + 4 * KG) := mul_nonneg (by have := vecNorm_nonneg ξ; positivity) (by positivity)
    have := ivcell_enn (Θ := Pairing.localPairingRandomScore hP Creg n ν z ω) (H := Hm ω)
      (ENNReal.ofReal_toReal (Pairing.localPairingRandomScore_lt_top hP Creg hβ0.le hβ2 n ν z ω).ne).symm
      (ENNReal.ofReal_toReal hEf.ne).symm (by rw [ENNReal.ofReal_toReal hfin]; exact hHge ω)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hc₁ ENNReal.toReal_nonneg hpt
    rwa [hrsq] at this
  have hΘm : Measurable (Pairing.localPairingRandomScore hP Creg n ν z) :=
    (Pairing.measurable_localPairingRandomScore hP Creg hβ0.le hβ2 n ν z).mono
      (Shell.restrictionSigma_le_ambient (Set.Iic n) _) le_rfl
  have hXm : Measurable fun ω ↦ ((X ω : ℕ) : ℝ) :=
    (measurable_from_nat (f := fun m : ℕ ↦ (m : ℝ))).comp
      (ivpre_measurable_X M hP ν (max fH fA) (ivpre_alpha Creg γ) (max kH kA))
  have hYm : Measurable fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ ((1 - ivpre_alpha Creg γ) * (X ω : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.pow (measurable_const.mul hXm))
  have hsum := (hmom M hM hrot ν).1
  -- (2.10): the fourth moment of the SS score
  have hFM : Pairing.localPairingFourthMoment hP Creg n ν ≤
      ENNReal.ofReal (Cθ / (cb * Real.sqrt γ) * (ν.1 / s) ^ (cb / Real.log 3)) := by
    have h1 := hrt M.P hP ν n
    obtain ⟨hV, hb, hq⟩ := h1
    have hq' : ENNReal.ofReal w * Pairing.localPairingFourthMoment hP Creg n ν ≤
        ENNReal.ofReal (Cθ * (ν.1 / s) ^ (cb / Real.log 3)) :=
      (le_add_self.trans hV).trans ((ENNReal.ofReal_le_ofReal (hb.trans hq)).trans le_rfl)
    have hpos : 0 < cb * Real.sqrt γ := mul_pos hcb (Real.sqrt_pos.2 hγ)
    have h2 : ENNReal.ofReal (cb * Real.sqrt γ) * Pairing.localPairingFourthMoment hP Creg n ν ≤
        ENNReal.ofReal (Cθ * (ν.1 / s) ^ (cb / Real.log 3)) :=
      le_trans (by gcongr; exact hw.2.2.1) hq'
    have h3 : Pairing.localPairingFourthMoment hP Creg n ν ≤
        ENNReal.ofReal (Cθ * (ν.1 / s) ^ (cb / Real.log 3)) / ENNReal.ofReal (cb * Real.sqrt γ) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hpos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact h2)
    rwa [← ENNReal.ofReal_div_of_pos hpos, mul_div_right_comm] at h3
  have ha : (∫⁻ ω, Pairing.localPairingRandomScore hP Creg n ν z ω ^ (4 : ℝ) ∂M.P.toMeasure) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (Cθ / (cb * Real.sqrt γ) * (ν.1 / s) ^ (cb / Real.log 3)) := by
    refine le_of_eq_of_le ?_ hFM
    rw [← Pairing.localPairingRandomScore_fourthMoment_eq hP Creg n ν z]
    simp_rw [← ENNReal.rpow_natCast]
    norm_num
  have hB16 : B ^ (1 / 16 : ℝ) = ENNReal.ofReal B' := (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB.ne)).symm
  have hB4 : B ^ (1 / 4 : ℝ) = ENNReal.ofReal Y' := (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB.ne)).symm
  have he : (∫⁻ ω, ivpre_E M ν ω ^ (16 : ℝ) ∂M.P.toMeasure) ^ (1 / 16 : ℝ) ≤ ENNReal.ofReal B' :=
    hB16 ▸ ivcell_lp_le_of_lintegral_le (by norm_num) (le_add_self.trans (le_self_add.trans (le_self_add.trans hsum)))
  have hy : (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ ((1 - ivpre_alpha Creg γ) * (X ω : ℝ))) ^ (4 : ℝ) ∂M.P.toMeasure) ^
      (1 / 4 : ℝ) ≤ ENNReal.ofReal Y' :=
    hB4 ▸ ivcell_lp_three_rpow_le (fun ω ↦ (X ω : ℝ)) (1 - ivpre_alpha Creg γ)
      (le_add_self.trans (le_self_add.trans hsum))
  have hk := hHq (32 / 7) (by norm_num)
  have hres := ivcell_expect_sup_le {g | IvderivBall d g} (fun g ω ↦ ivcell_pairing hd ξ ν (openCube z ((3 : ℝ) ^ n)) χ g ω)
    hΘm.aemeasurable (ivpre_measurable_E M ν).aemeasurable hYm.aemeasurable hHm.aemeasurable _ hF ha he hy hk
  have hKK : 0 ≤ K' := by positivity
  have hB' : 0 ≤ B' := ENNReal.toReal_nonneg
  have hY' : 0 ≤ Y' := ENNReal.toReal_nonneg
  have hν0 : 0 ≤ (ν.1 / s) ^ (cb / Real.log 3) := by have := ν.2; positivity
  have hCs : 0 ≤ Cθ / (cb * Real.sqrt γ) := by positivity
  have ht2 : ((3 : ℝ) ^ (-(Creg * Real.sqrt γ) * (n : ℝ))) ^ 2 = (3 : ℝ) ^ (-2 * (1 - ivpre_alpha Creg γ) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; unfold ivpre_alpha; push_cast; ring
  have hfin := ivcell_final (T := (PairingScaling.pairingTestSize n χ).toReal) (V := (volume (openCube z ((3 : ℝ) ^ n))).toReal)
    (s := s) (R := (ν.1 / s) ^ (cb / Real.log 3)) (R' := (ν.1 / s₀) ^ (cb / Real.log 3))
    (t := (3 : ℝ) ^ (-2 * (1 - ivpre_alpha Creg γ) * (n : ℝ))) (K2 := (4 * (d : ℝ) ^ 6) ^ 2) (CH := CH) (nξ := vecNorm ξ)
    (CAK := CA + 4 * KG) (Cθ := Cθ / (cb * Real.sqrt γ)) (Fn := Fin) (S0 := S0) (Cχ := Cχ)
    (ENNReal.toReal_le_of_le_ofReal hCχ hχT) ENNReal.toReal_nonneg (mul_nonneg hs.le hν0) (ivcell_sRate hs hs₀0 ν.2 hκ0 hκ1 hs18 hSS)
    ENNReal.toReal_nonneg (by positivity) (by positivity) hCH.le (vecNorm_nonneg ξ) (by positivity) hCs hFin
    (by have := ν.2; positivity)
  refine hres.trans (le_of_eq_of_le (ivcell_ofReal_prod ?_ (mul_nonneg hCs hν0) hB' hY' hKK) (ENNReal.ofReal_le_ofReal ?_))
  · refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) hs.le) (sq_nonneg _)) (sq_nonneg _)) (mul_nonneg hCH.le (vecNorm_nonneg ξ))) (by positivity)
  rw [ht2]
  refine le_of_eq_of_le (by simp only [Fin]; ring) hfin |>.trans (le_of_eq ?_)
  simp only [Cs]; ring

end IntermittentField
