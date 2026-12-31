module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Spectra.Brownian.Restart
import MatrixChaos.Spectra.Brownian.WedgeProduct
import MatrixChaos.Spectra.Coordinates
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Lengths.Law.Frames
import MatrixChaos.Lengths.Law.ProductMoments
import MatrixChaos.Lengths.Law.RealLaw
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fixed-time joint law of the QR lengths (Lemma 12.4(i))

For every `θ`, the moments `E exp(θ · L_t)` are multiplicative in `t`, since the increments of `L`
are stationary and independent of the past, and their small-time expansion is that of a product of
real powers of prefix volumes. Hence `θ · L_t` is Gaussian for every `θ`, and `L_t` is a Gaussian
vector (Cramér–Wold); its mean and covariance are read off from the linear forms. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem wedgeNorm_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin n → Fin d → ℝ) :
    wedgeNorm (fun a => c • v a) = c ^ n * wedgeNorm v := by
  have h : (Matrix.of fun a b => (c • v a) ⬝ᵥ (c • v b)) =
      (c ^ 2) • Matrix.of fun a b => v a ⬝ᵥ v b := by
    ext a b
    simp only [of_apply, smul_dotProduct, dotProduct_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [wedgeNorm, h, det_smul, Fintype.card_fin, ← pow_mul, mul_comm 2 n, pow_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc n), wedgeNorm]

/-- `exp (θ · L)` of a scaled matrix as a product of real powers of prefix volumes. -/
private theorem exp_suffixSum_qrLog_smul (p : Fin d → ℝ) (c : ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (hG : (Real.exp c • H).det ≠ 0) :
    Real.exp (suffixSum p ⬝ᵥ qrLog (Real.exp c • H) hG - c * ∑ k : Fin d, p k * ((k : ℕ) + 1)) =
      ∏ k : Fin d, wedgeNorm (fun a : Fin (k + 1) => H.col (Fin.castLE k.isLt a)) ^ p k := by
  have hH : IsUnit H.det := isUnit_iff_ne_zero.mpr fun h => hG (by rw [det_smul, h, mul_zero])
  have hpos (k : Fin d) : 0 < wedgeNorm (fun a : Fin (k + 1) => H.col (Fin.castLE k.isLt a)) := by
    simpa only [mulVec_single_one] using Lengths.wedgeNorm_mulVec_pos hH
      (e := fun a : Fin (k + 1) => Pi.single (Fin.castLE k.isLt a) 1) fun a b => by
        simp only [single_one_dotProduct, Pi.single_apply, (Fin.castLE_injective k.isLt).eq_iff]
  have hlog (k : Fin d) : prefixSum (k + 1) k.isLt (qrLog (Real.exp c • H) hG) =
      ((k : ℕ) + 1) * c + Real.log (wedgeNorm fun a : Fin (k + 1) =>
        H.col (Fin.castLE k.isLt a)) := by
    rw [prefixSum_qrLog_eq_log_wedgeNorm]
    change Real.log (wedgeNorm fun a : Fin (k + 1) =>
      Real.exp c • H.col (Fin.castLE k.isLt a)) = _
    rw [wedgeNorm_smul_of_nonneg (Real.exp_pos c).le,
      Real.log_mul (pow_ne_zero _ (Real.exp_ne_zero c)) (hpos k).ne', Real.log_pow, Real.log_exp]
    push_cast
    rfl
  rw [dotProduct, ← sum_mul_prefixSum, Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hlog, Real.rpow_def_of_pos (hpos k)]
  congr 1
  ring

private theorem prefixSum_qrDrift (hd : 2 ≤ d) (v : ℝ) {n : ℕ} (hn : n ≤ d) :
    prefixSum n hn (qrDrift d hd v) = spectraK d hd v / 2 * (n * ((d : ℝ) - n)) := by
  rw [← sum_castLE_eq_prefixSum]
  simp only [qrDrift, Fin.val_castLE, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (d : ℝ) - 1 - 2 * a)]
  refine congrArg (spectraK d hd v / 2 * ·) ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    push_cast
    ring

private theorem spectraK_energyExponent (hd : 2 ≤ d) :
    spectraK d hd (energyExponent d σS2 β) = β ^ 2 * lambdaS d σS2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (d : ℝ) + 2 ≠ 0 := by positivity
  simp only [spectraK, energyExponent, tensorB, lambdaS]
  field_simp

private theorem measurable_qrLog_identity (hE' : IsSmoothContVersion hX β E')
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    Measurable fun ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x)
      (detOneFlow_det_ne_zero hE' t ω x) := by
  have hm : Measurable (fun ω => E' t ω x) :=
    (hE'.1.2.2.1 t).comp (measurable_id.prodMk measurable_const)
  exact measurable_qrLog (hm.const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2))) _

/-- The exponential moments of linear forms in the QR lengths multiply in time. -/
private theorem lintegral_exp_qrLog_add (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin d → ℝ) (c : ℝ) (s t : ℝ≥0) :
    let F := fun u : ℝ≥0 => ∫⁻ ω, ENNReal.ofReal (Real.exp (θ ⬝ᵥ
      qrLog (detOneFlow σS2 σΩ2 β E' u ω x) (detOneFlow_det_ne_zero hE' u ω x) - u * c)) ∂P
    F (s + t) = F s * F t := by
  intro F
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ orthogonalGroup (Fin d) ℝ :=
    (orthogonalGroup (Fin d) ℝ).one_mem
  let L (u : ℝ≥0) (ω : Ω) := qrLog (detOneFlow σS2 σΩ2 β E' u ω x * 1)
    (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => h1) u ω x)
  let g (u : ℝ≥0) (z : Fin d → ℝ) := ENNReal.ofReal (Real.exp (θ ⬝ᵥ z - u * c))
  have hg (u : ℝ≥0) : Measurable (g u) := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.sub_const ?_ _))
    exact (continuous_const.dotProduct continuous_id).measurable
  have hframe := identDistrib_qrLog_detOneFlow_frame hd hS hΩ hk₀ hk₀1 hE' x h1
  have hF (u : ℝ≥0) : F u = ∫⁻ ω, g u (L u ω) ∂P :=
    ((hframe.comp (measurable_pi_apply u)).comp (hg u)).lintegral_eq.symm
  obtain ⟨hinc, hind⟩ :=
    identDistrib_indep_qrLog_detOneFlow_increment hd hS hΩ hk₀ hk₀1 hE' s x h1
  let D (ω : Ω) := L (s + t) ω - L s ω
  have hFt : F t = ∫⁻ ω, g t (D ω) ∂P :=
    ((hinc.comp (measurable_pi_apply t)).comp (hg t)).lintegral_eq.symm
  have hLs := measurable_qrLog_detOneFlow_past hk₀1 hE' x h1 s
  have hindep : IndepFun (L s) D P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind.symm
      (MeasurableSpace.comap_le_comap_pi (g := fun u ω => L (s + u) ω - L s ω) t)) hLs.comap_le
  have hLsm : AEMeasurable (L s) P := (hframe.comp (measurable_pi_apply s)).aemeasurable_fst
  have hDm : AEMeasurable D P := (hinc.comp (measurable_pi_apply t)).aemeasurable_fst
  rw [hF (s + t), hF s, hFt]
  refine Eq.trans (lintegral_congr fun ω => ?_)
    (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' ((hg s).comp_aemeasurable hLsm)
      ((hg t).comp_aemeasurable hDm) (hindep.comp (hg s) (hg t)))
  change ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [D, dotProduct_sub, NNReal.coe_add]
  ring

/-- The joint exponential moments of the QR lengths at a fixed time. -/
private theorem integral_exp_dot_qrLog (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin d → ℝ) (t : ℝ≥0) :
    let v := energyExponent d σS2 β
    let Z := fun ω => Real.exp (θ ⬝ᵥ
      qrLog (detOneFlow σS2 σΩ2 β E' t ω x) (detOneFlow_det_ne_zero hE' t ω x))
    Integrable Z P ∧ ∫ ω, Z ω ∂P = Real.exp (t * (θ ⬝ᵥ qrDrift d hd v) +
      t * (spectraK d hd v * (∑ i, θ i ^ 2 - (∑ i, θ i) ^ 2 / d)) / 2) := by
  intro v Z
  obtain ⟨p, rfl⟩ := exists_suffixSum_eq θ
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨hG, hsep⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk₀ hk₀1 hX β x
  let c := β ^ 2 * tensorH σS2 σΩ2 / 2 * ∑ k : Fin d, p k * ((k : ℕ) + 1)
  let W := fun (u : ℝ≥0) ω => Real.exp (suffixSum p ⬝ᵥ
    qrLog (detOneFlow σS2 σΩ2 β E' u ω x) (detOneFlow_det_ne_zero hE' u ω x) - u * c)
  have hWm (u : ℝ≥0) : AEMeasurable (W u) P :=
    (Real.measurable_exp.comp (((continuous_const.dotProduct continuous_id).measurable.comp
      (measurable_qrLog_identity hE' x u)).sub_const _)).aemeasurable
  obtain ⟨C, -, hC⟩ := exists_integral_prod_wedge_leftBrownian_le hd hG β p
  have hWH (u : ℝ≥0) : W u =ᵐ[P] fun ω => ∏ k : Fin d, wedgeNorm (fun a : Fin (k + 1) =>
      (leftBrownian hG β u ω).col (Fin.castLE k.isLt a)) ^ p k := by
    filter_upwards [hsep u ▸ hE'.1.2.2.2 u x] with ω hω
    rw [← hω, ← exp_suffixSum_qrLog_smul p (β ^ 2 * tensorH σS2 σΩ2 * u / 2) (E' u ω x)
      (detOneFlow_det_ne_zero hE' u ω x)]
    dsimp only [W, c, detOneFlow]
    congr 2
    ring
  have hW := Lengths.integrable_eq_exp_of_lintegral_mul hWm (fun _ _ => (Real.exp_pos _).le)
    (lintegral_exp_qrLog_add hd hS hΩ hk₀ hk₀1 hE' x (suffixSum p) c)
    (fun u hu => by
      rw [integral_congr_ae (hWH u)]
      exact ⟨(hC u hu).1.congr (hWH u).symm, (hC u hu).2⟩) t
  have hZ : Z = fun ω => Real.exp (t * c) * W t ω := funext fun ω => by
    rw [← Real.exp_add]
    dsimp only [Z]
    congr 1
    ring
  rw [hZ]
  refine ⟨hW.1.const_mul _, ?_⟩
  rw [integral_const_mul, hW.2, ← Real.exp_add, dotProduct, ← sum_mul_prefixSum]
  simp only [prefixSum_qrDrift, v, spectraK_energyExponent, c]
  congr 1
  have hsplit : ∑ k : Fin d, p k * (((k : ℕ) + 1 : ℝ) * ((d : ℝ) - ((k : ℕ) + 1)) / 2 *
        lambdaS d σS2 - ((k : ℕ) + 1 : ℝ) * tensorH σS2 σΩ2 / 2) =
      lambdaS d σS2 / 2 * ∑ k : Fin d, p k * (((k : ℕ) + 1 : ℝ) * ((d : ℝ) - ((k : ℕ) + 1))) -
        tensorH σS2 σΩ2 / 2 * ∑ k : Fin d, p k * ((k : ℕ) + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hdrift : ∑ k : Fin d, p k * (β ^ 2 * lambdaS d σS2 / 2 *
        (((k : ℕ) + 1 : ℕ) * ((d : ℝ) - ((k : ℕ) + 1 : ℕ)))) =
      β ^ 2 * lambdaS d σS2 / 2 *
        ∑ k : Fin d, p k * (((k : ℕ) + 1 : ℝ) * ((d : ℝ) - ((k : ℕ) + 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [hsplit, hdrift]
  ring

/-- Every linear form in the QR lengths at a fixed time is Gaussian. -/
private theorem hasLaw_dot_qrLog (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin d → ℝ) (t : ℝ≥0) :
    let v := energyExponent d σS2 β
    let q := t * (spectraK d hd v * (∑ i, θ i ^ 2 - (∑ i, θ i) ^ 2 / d))
    0 ≤ q ∧ HasLaw (fun ω => θ ⬝ᵥ
      qrLog (detOneFlow σS2 σΩ2 β E' t ω x) (detOneFlow_det_ne_zero hE' t ω x))
      (gaussianReal (t * (θ ⬝ᵥ qrDrift d hd v)) q.toNNReal) P := by
  intro v q
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 ≤ q := by
    have hCS : (∑ i, θ i) ^ 2 / d ≤ ∑ i, θ i ^ 2 := by
      rw [div_le_iff₀ (by linarith), mul_comm]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := θ)
    have hK : 0 ≤ spectraK d hd v := by
      have h₁ : 0 ≤ (d : ℝ) - 1 := by linarith
      rw [spectraK_energyExponent, lambdaS]
      positivity
    exact mul_nonneg t.coe_nonneg (mul_nonneg hK (sub_nonneg.mpr hCS))
  refine ⟨hq, ?_⟩
  let Y := fun ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x) (detOneFlow_det_ne_zero hE' t ω x)
  have hm : Measurable fun ω => Real.exp (θ ⬝ᵥ Y ω) :=
    Real.measurable_exp.comp ((continuous_const.dotProduct continuous_id).measurable.comp
      (measurable_qrLog_identity hE' x t))
  have h := Lengths.hasLaw_log_of_rpow_moments (m := t * (θ ⬝ᵥ qrDrift d hd v))
    (v := q.toNNReal) hm.aemeasurable (ae_of_all _ fun _ => Real.exp_pos _) fun p => by
      have H := integral_exp_dot_qrLog hd hS hΩ hk₀ hk₀1 hE' x (p • θ) t
      have he (ω : Ω) : Real.exp (θ ⬝ᵥ Y ω) ^ p = Real.exp ((p • θ) ⬝ᵥ Y ω) := by
        rw [← Real.exp_mul, smul_dotProduct, smul_eq_mul, mul_comm]
      simp_rw [he]
      refine ⟨H.1, H.2.trans (congrArg Real.exp ?_)⟩
      rw [Real.coe_toNNReal _ hq]
      simp only [Pi.smul_apply, smul_eq_mul, smul_dotProduct, mul_pow, ← Finset.mul_sum, q, v]
      ring
  simpa only [Real.log_exp] using h

/-- Lemma 12.4(i) at a fixed time: in the identity frame the QR lengths at time `t` are a Gaussian
vector with mean `tℓ` and covariance `t k P_𝔞`. -/
theorem hasGaussianLaw_qrLog_detOneFlow (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    let v := energyExponent d σS2 β
    let Y := fun ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x) (detOneFlow_det_ne_zero hE' t ω x)
    HasGaussianLaw Y P ∧ (∀ i, ∫ ω, Y ω i ∂P = t * qrDrift d hd v i) ∧
      ∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; P] =
        t * (spectraK d hd v * projSumZero d (Pi.single j 1) i) := by
  intro v Y
  have hY : Measurable Y := measurable_qrLog_identity hE' x t
  have hlaw (θ : Fin d → ℝ) := hasLaw_dot_qrLog hd hS hΩ hk₀ hk₀1 hE' x θ t
  have hGauss : HasGaussianLaw Y P := by
    refine ⟨hY.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    have hL : (fun ω => L (Y ω)) = fun ω => (fun i => L fun j => if i = j then 1 else 0) ⬝ᵥ Y ω :=
      funext fun ω => by
        rw [dotProduct_comm]
        exact (L : (Fin d → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ (Y ω)
    refine ⟨_, _, (Measure.map_map L.continuous.measurable hY).trans
      ((congrArg (Measure.map · P) hL).trans (hlaw _).2.map_eq)⟩
  have hY₂ (i : Fin d) : MemLp (fun ω => Y ω i) 2 P := (hGauss.eval i).memLp_two
  have hvar (θ : Fin d → ℝ) : Var[fun ω => θ ⬝ᵥ Y ω; P] =
      t * (spectraK d hd v * (∑ i, θ i ^ 2 - (∑ i, θ i) ^ 2 / d)) := by
    rw [(hlaw θ).2.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (hlaw θ).1]
  refine ⟨hGauss, fun i => ?_, fun i j => ?_⟩
  · have h := (hlaw (Pi.single i 1)).2.integral_eq
    simpa only [single_one_dotProduct, integral_id_gaussianReal] using h
  · have hi := hvar (Pi.single i 1)
    have hj := hvar (Pi.single j 1)
    have hij := hvar (Pi.single i 1 + Pi.single j 1)
    simp only [add_dotProduct, single_one_dotProduct] at hi hj hij
    rw [variance_fun_add (hY₂ i) (hY₂ j), hi, hj] at hij
    have hs (a : Fin d) : ∑ b, (Pi.single a (1 : ℝ) : Fin d → ℝ) b = 1 := by
      rw [Finset.sum_pi_single']
      simp
    have hs₂ (a : Fin d) : ∑ b, (Pi.single a (1 : ℝ) : Fin d → ℝ) b ^ 2 = 1 := by
      simp [Pi.single_apply]
    have hm : ∑ b, ((Pi.single i (1 : ℝ) : Fin d → ℝ) b + (Pi.single j (1 : ℝ) : Fin d → ℝ) b) ^ 2 =
        2 + 2 * (Pi.single j (1 : ℝ) : Fin d → ℝ) i := by
      have he (b : Fin d) :
          ((Pi.single i (1 : ℝ) : Fin d → ℝ) b + (Pi.single j (1 : ℝ) : Fin d → ℝ) b) ^ 2 =
          (Pi.single i (1 : ℝ) : Fin d → ℝ) b ^ 2 + (Pi.single j (1 : ℝ) : Fin d → ℝ) b ^ 2 +
            2 * ((Pi.single i (1 : ℝ) : Fin d → ℝ) b * (Pi.single j (1 : ℝ) : Fin d → ℝ) b) := by
        ring
      have hc : ∑ b, (Pi.single i (1 : ℝ) : Fin d → ℝ) b * (Pi.single j (1 : ℝ) : Fin d → ℝ) b =
          (Pi.single j (1 : ℝ) : Fin d → ℝ) i := single_one_dotProduct _ _
      simp only [he, Finset.sum_add_distrib, hs₂, ← Finset.mul_sum, hc]
      ring
    simp only [Pi.add_apply, hm, hs₂, Finset.sum_add_distrib, hs] at hij
    rw [projSumZero, hs]
    linear_combination hij / 2

end MatrixChaos
