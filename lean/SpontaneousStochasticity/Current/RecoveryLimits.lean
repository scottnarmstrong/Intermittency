module

public import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Current.HolderPairing
import SpontaneousStochasticity.Current.LimitTransfer
import SpontaneousStochasticity.Current.Mollification
import SpontaneousStochasticity.Current.StreamTest
import SpontaneousStochasticity.Current.TestPairing
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The prescribed representative on bounded dyadic recovery sequences -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Provider.Homogenization Cellprob Filter Homogenization
open Interfaces.Current MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal Topology

/-- On the bounded dyadic viscosities, the limiting current is given by the
intrinsic mollified pairing. -/
theorem current_bounded_dyadic_pairing_limit {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (reverse : Bool)
    (M : ℕ+) (indices : ℕ → ℕ) {Kbar : ℝ≥0∞}
    (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let Q := SpontaneousStochasticity.triadicCube d M
    let sample := if reverse then killedNegateSample j else j
    ∀ (u w : ScalarL2 (Q : Set (Vec d))) (trial : ℕ → DirichletTrial Q) (B : ℝ≥0∞),
      B < ⊤ →
      Tendsto (fun n => (trial n).1.toH1Function.toScalarL2) atTop (𝓝 u) →
      Tendsto (fun n => (trial n).2.1.2) atTop (𝓝 w) →
      (∀ᶠ n in atTop, currentEnergy hg sample (cellDyadicViscosity (indices n))
        (trial n).1.toH1Function (trial n).2 ≤ B) →
      Tendsto (fun n => eLpNorm (currentResidual hg sample (trial n).1.toH1Function (trial n).2)
        2 (volume.restrict (Q : Set (Vec d)))) atTop (𝓝 0) →
      ∀ (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)), ∃ value : ℝ,
        (∀ (bump : ℝ → ContDiffBump (0 : Vec d)), (∀ eps > 0, (bump eps).rOut = eps) →
          let W := fun x : Vec d => fun k : Fin d => anchoredStream hg sample x i k * psi x
          let Wsmooth := fun (eps : ℝ) (x : Vec d) (k : Fin d) =>
            ∫ y, (bump eps).normed volume y * W (x - y) k
          Tendsto (fun eps => -(∫ x in (Q : Set (Vec d)),
            u x * ∑ k : Fin d, fderiv ℝ (fun y => Wsmooth eps y k) x (basisVec k)))
            (𝓝[>] (0 : ℝ)) (𝓝 value)) ∧
        Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x)
          atTop (𝓝 value) := by
  intro Q sample u w trial B hB hv hw hE hres i psi
  let W := fun x : Vec d => fun k : Fin d => anchoredStream hg sample x i k * psi x
  let beta := 3 * gamma / 4
  let alpha := 7 * gamma / 8
  have hb : 0 ≤ beta := by dsimp only [beta]; linarith only [hg.1]
  have hba : beta < alpha := by dsimp only [beta, alpha]; linarith only [hg.1]
  obtain ⟨hW, hcompact, K, hK, hWbeta⟩ :=
    current_streamTest_holder hg (beta := alpha) (lt_of_le_of_lt hb hba)
      (by dsimp only [alpha]; linarith only [hg.1]) sample i psi
  obtain ⟨C, hC, hholder⟩ := current_exists_gradient_pairing_bound (d := d) hg M (beta := beta)
    (by dsimp only [beta]; linarith only [hg.1])
    (by dsimp only [beta]; linarith only [hg.2])
  let Wsmooth (b : ContDiffBump (0 : Vec d)) :=
    convolutionVec (b.normed volume) W
  let limit (b : ContDiffBump (0 : Vec d)) := -(∫ x in (Q : Set (Vec d)),
    u x * ∑ k : Fin d, fderiv ℝ (fun y => Wsmooth b y k) x (basisVec k))
  let coeff := C * (Real.sqrt Kbar.toReal * Real.sqrt B.toReal + Kbar.toReal * (‖w‖ + 1))
  let err eps := coeff * ((d : ℝ) * K * eps ^ alpha + (d : ℝ) * (2 * K * eps ^ (alpha - beta)))
  have hpow (z : ℝ) (hz : 0 < z) : Tendsto (fun eps : ℝ => eps ^ z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 z (Or.inr hz.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow hz.ne'] using h
  have herr : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [err, mul_zero, add_zero] using
      (((hpow alpha (lt_of_le_of_lt hb hba)).const_mul ((d : ℝ) * K)).add
        ((hpow (alpha - beta) (sub_pos.mpr hba)).const_mul (2 * K) |>.const_mul (d : ℝ))).const_mul coeff
  let P (G : Vec d → Vec d) (n : ℕ) :=
    ∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (G x)
  have happrox (b : ContDiffBump (0 : Vec d)) {eps : ℝ} (heps : 0 < eps)
      (hR : b.rOut = eps) :
      Tendsto (P (Wsmooth b)) atTop (𝓝 (limit b)) ∧
        ∀ᶠ n in atTop, dist (P W n) (P (Wsmooth b) n) ≤ err eps := by
    have hsm (k : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => Wsmooth b x k) ∧
        HasCompactSupport (fun x => Wsmooth b x k) :=
      current_convolutionVec_component_smooth hW hcompact b k
    refine ⟨current_smooth_gradient_pairing_tendsto Q.isOpen.measurableSet hsm hv, ?_⟩
    obtain ⟨hsup, hosc⟩ := current_convolutionVec_holder_error hW hK hb hba hWbeta b
    let D := Wsmooth b - W
    let Aerr := (d : ℝ) * K * eps ^ alpha
    let Herr := (d : ℝ) * (2 * K * eps ^ (alpha - beta))
    have hsup' (x : Vec d) : ‖HilbertVec.ofVec (D x)‖ ≤ Aerr := by
      have hh := hsup x
      rw [hR] at hh
      exact (HilbertVec.norm_ofVec_le_mul_norm _).trans
        (by simpa only [Aerr, ← mul_assoc] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d))
    have hosc' (x y : Vec d) :
        ‖HilbertVec.ofVec (D x - D y)‖ ≤ Herr * ‖HilbertVec.ofVec (x - y)‖ ^ beta := by
      have hh := hosc x (Set.mem_univ _) y (Set.mem_univ _)
      rw [hR] at hh
      refine (HilbertVec.norm_ofVec_le_mul_norm _).trans ?_
      calc
        _ ≤ (d : ℝ) * (2 * K * eps ^ (alpha - beta) * ‖x - y‖ ^ beta) :=
          mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (HilbertVec.norm_le_norm_ofVec _) hb)
            (by positivity)
    have hcont : Continuous D := (continuous_pi fun k => (hsm k).1.continuous).sub hW
    have hnormw : ∀ᶠ n in atTop, ‖(trial n).2.1.2‖ ≤ ‖w‖ + 1 :=
      (hw.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))).mono fun _ hn => hn.le
    have heq (n : ℕ) : dist (P W n) (P (Wsmooth b) n) =
        |∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (D x)| := by
      rw [dist_comm, Real.dist_eq]
      congr 1
      exact current_gradient_pairing_sub (trial n).1.toH1Function _ _
        (fun k => (hsm k).1.continuous.memLp_of_hasCompactSupport (hsm k).2)
        (fun k => ((continuous_apply k).comp hW).memLp_of_hasCompactSupport
          (HasCompactSupport.comp_left (g := fun z : Vec d => z k) hcompact rfl))
    filter_upwards [hE, hnormw] with n hen hwn
    rw [heq]
    let Ki := (cellDyadicFactor hg j (originCube d M.val) (indices n)).toReal
    have hKi : Ki ≤ Kbar.toReal := ENNReal.toReal_mono hKbar.ne (hindices n)
    have hnufin := (hindices n).trans_lt hKbar
    have hnu : (cellDyadicViscosity (indices n)).1 / 2 ≤ (cellDyadicViscosity (indices n)).1 :=
      div_le_self (cellDyadicViscosity (indices n)).2.le (by norm_num)
    have h := hholder j reverse (indices n) hnufin (cellDyadicViscosity (indices n))
      hnu le_rfl (trial n) D hcont.continuousOn Aerr Herr
      (by dsimp only [Aerr]; positivity) (by positivity)
      (fun x _ => hsup' x) (fun x _ y _ => hosc' x y)
    refine h.trans ?_
    change C * (Real.sqrt Ki * Real.sqrt (currentEnergy hg sample
      (cellDyadicViscosity (indices n)) (trial n).1.toH1Function (trial n).2).toReal +
      Ki * ‖(trial n).2.1.2‖) * (Aerr + Herr) ≤ _
    have henergy := ENNReal.toReal_mono hB.ne hen
    have h₁ := mul_le_mul (Real.sqrt_le_sqrt hKi) (Real.sqrt_le_sqrt henergy)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h₂ := mul_le_mul hKi hwn (norm_nonneg _) ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC) (by dsimp only [Aerr, Herr]; positivity)
  obtain ⟨value, hvalue⟩ := current_exists_limit_of_approximating_pairings
    (aSmooth := fun eps => P (Wsmooth (current_bump eps))) (value := fun eps => limit (current_bump eps))
    herr (fun eps heps => happrox (current_bump eps) heps (current_bump_rOut heps))
  refine ⟨value, ?_, ?_⟩
  · intro bump hbump
    have hc : Tendsto (fun eps => limit (bump eps)) (𝓝[>] (0 : ℝ)) (𝓝 value) := by
      refine Metric.tendsto_nhds.mpr fun tol htol => ?_
      filter_upwards [eventually_mem_nhdsWithin, herr.eventually (gt_mem_nhds htol)] with eps heps htol'
      obtain ⟨hs, he⟩ := happrox (bump eps) heps (hbump eps heps)
      rw [dist_comm]
      exact (current_bound_approximating_value hvalue hs he).trans_lt htol'
    simpa only [limit, Wsmooth, current_convolutionVec_apply, W, Function.comp_def] using hc
  · have hzero := current_residual_pairing_tendsto_zero hg sample trial hres i psi
    have ht := hvalue.add hzero
    rw [add_zero] at ht
    refine ht.congr fun n => ?_
    change P W n + (_ - P W n) = _
    ring

/-- On the bounded dyadic viscosities, the limiting current is given by the
intrinsic mollified pairing. -/
theorem current_bounded_dyadic_isCurrentLimit {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (reverse : Bool)
    (M : ℕ+) (indices : ℕ → ℕ) {Kbar : ℝ≥0∞}
    (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let Q := SpontaneousStochasticity.triadicCube d M
    let sample := if reverse then killedNegateSample j else j
    ∀ (u w : ScalarL2 (Q : Set (Vec d))) (trial : ℕ → DirichletTrial Q) (B : ℝ≥0∞),
      B < ⊤ →
      Tendsto (fun n => (trial n).1.toH1Function.toScalarL2) atTop (𝓝 u) →
      Tendsto (fun n => (trial n).2.1.2) atTop (𝓝 w) →
      (∀ᶠ n in atTop, currentEnergy hg sample (cellDyadicViscosity (indices n))
        (trial n).1.toH1Function (trial n).2 ≤ B) →
      Tendsto (fun n => eLpNorm (currentResidual hg sample (trial n).1.toH1Function (trial n).2)
        2 (volume.restrict (Q : Set (Vec d)))) atTop (𝓝 0) →
      ∀ J, isLimitCurrent hg sample u J → IsCurrentLimit trial J := by
  intro Q sample u w trial B hB hv hw hE hres J hJ i psi
  obtain ⟨value, hb, hv'⟩ := current_bounded_dyadic_pairing_limit hg j reverse M indices
    hKbar hindices u w trial B hB hv hw hE hres i psi
  have he := tendsto_nhds_unique
    (hb current_bump (fun eps heps => current_bump_rOut heps))
    (hJ i psi current_bump (fun eps heps => current_bump_rOut heps))
  exact he ▸ hv'


end SpontaneousStochasticity.Current
