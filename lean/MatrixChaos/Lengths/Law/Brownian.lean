module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.chatAExpK
public import MatrixChaos.Frozen.Defs.tensorAExp
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Law.Drivers
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.identDistrib_transpose_brownianSL
import MatrixChaos.Frozen.transpose_brownianSL
import MatrixChaos.Lengths.Gen.Generator
import MatrixChaos.Lengths.Gen.Moments
import MatrixChaos.Lengths.Law.Frames
import MatrixChaos.Lengths.Law.LeftSymmetry
import MatrixChaos.Lengths.Law.ProductMoments
import MatrixChaos.Lengths.Law.RealLaw

/-! # Fixed-time lengths and volumes of Brownian Euler limits -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter TopologicalSpace
open scoped ENNReal NNReal

namespace MatrixChaos.Lengths

variable {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

private theorem ae_isUnit_det_leftBrownian (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2)
    (β : ℝ) (t : ℝ≥0) : ∀ᵐ ω ∂P, IsUnit (leftBrownian hG β t ω).det :=
  (Brownian.ae_det_dyadicLimit hd hG β t (leftBrownian_spec hG β t).1).mono
    fun _ h => isUnit_iff_ne_zero.mpr (h.trans_ne (Real.exp_ne_zero _))

/-- Multiplicativity in time of the `p`-th volume moments of `𝐇` (restart and orthogonal
invariance). -/
theorem lintegral_wedgeNorm_rpow_leftBrownian_add (hd : 2 ≤ d)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (p : ℝ) (s t : ℝ≥0) :
    let F := fun u => ∫⁻ ω, ENNReal.ofReal
      (wedgeNorm (fun a => leftBrownian hG β u ω *ᵥ e a) ^ p) ∂P
    F (s + t) = F s * F t := by
  obtain ⟨hrestart, hind⟩ := leftBrownian_restart hG β s t
  have hIndep : IndepFun (leftBrownian (hG.shift t) β s) (leftBrownian hG β t) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind (le_iSup
      (fun u => MeasurableSpace.comap (leftBrownian (hG.shift t) β u) inferInstance) s))
      (measurable_leftBrownian_augmentedFiltration hG β t).comap_le
  have hshift : IdentDistrib (leftBrownian (hG.shift t) β s) (leftBrownian hG β s) P P :=
    ((hG.shift t).identDistrib_leftBrownian_fdd hG β (fun _ : Fin 1 => s)).comp
      (measurable_pi_apply 0)
  rw [add_comm s t]
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  exact lintegral_wedgeNorm_rpow_restart
    (fun R hR => identDistrib_conj_leftBrownian hd (hG.shift t) β s hR)
    hIndep (ae_isUnit_det_leftBrownian hd hG β t) hrestart hshift
    (leftBrownian hG β t).measurable.aemeasurable hkd he p

/-- An orthonormal frame of size one has Gram volume equal to the Euclidean length. -/
theorem wedgeNorm_fin_one_eq_euclidNorm (e : Fin 1 → Fin d → ℝ) :
    wedgeNorm e = euclidNorm (e 0) := by
  simp only [wedgeNorm, euclidNorm, det_fin_one, of_apply]

/-- Fixed-time length law for any limit of the left-ordered dyadic Euler products. -/
theorem hasLaw_log_norm_leftBrownian_of_tendsto
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {v : Fin d → ℝ}
    (hv : v ⬝ᵥ v = 1) (t : ℝ≥0) {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hL : TendstoInL2 P (fun n : ℕ => eulerProduct G β t (2 ^ n)) atTop L) :
    HasLaw (fun ω => Real.log (euclidNorm (L ω *ᵥ v)))
      (gaussianReal (β ^ 2 * tensorA d σS2 σΩ2 * t)
        (Real.toNNReal (β ^ 2 * tensorB d σS2 * t))) P := by
  let e : Fin 1 → Fin d → ℝ := fun _ => v
  have he (a b : Fin 1) : e a ⬝ᵥ e b = if a = b then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim a b)]
    exact hv
  have hw (M : Matrix (Fin d) (Fin d) ℝ) :
      wedgeNorm (fun a => M *ᵥ e a) = euclidNorm (M *ᵥ v) := wedgeNorm_fin_one_eq_euclidNorm _
  have hB : 0 ≤ β ^ 2 * tensorB d σS2 * (t : ℝ) := by unfold tensorB; positivity
  have hmeas : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => euclidNorm (M *ᵥ v)) := by
    simpa only [hw, Real.rpow_one] using measurable_wedgeNorm_rpow_mulVec e 1
  let X := fun u ω => euclidNorm (leftBrownian hG β u ω *ᵥ v)
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hX (u : ℝ≥0) : Measurable (X u) := hmeas.comp (leftBrownian hG β u).measurable
  have hpos : ∀ᵐ ω ∂P, 0 < X t ω := (ae_isUnit_det_leftBrownian hd hG β t).mono
    fun ω hω => by
      change 0 < euclidNorm (leftBrownian hG β t ω *ᵥ v)
      rw [← hw]
      exact wedgeNorm_mulVec_pos hω he
  refine (hasLaw_log_of_rpow_moments (hX t).aemeasurable hpos ?_).congr ?_
  · intro p
    obtain ⟨C, -, hC⟩ := exists_integral_length_rpow_leftBrownian_generator_le hd hS hΩ hne hG β v hv p
    have H := integrable_eq_exp_of_lintegral_mul (Z := fun u ω => X u ω ^ p)
      (fun u => ((hX u).pow_const p).aemeasurable)
      (fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (fun s u => by
        simpa only [X, hw] using lintegral_wedgeNorm_rpow_leftBrownian_add hd hG β (by omega) he p s u)
      hC t
    refine ⟨H.1, H.2.trans ?_⟩
    rw [Real.coe_toNNReal _ hB, tensorAExp]
    congr 1
    ring
  · exact (hL.ae_eq (leftBrownian_spec hG β t).1).mono fun ω hω => by
      change Real.log (euclidNorm (L ω *ᵥ v)) =
        Real.log (euclidNorm (leftBrownian hG β t ω *ᵥ v))
      rw [hω]

/-- Fixed-time wedge moments and log-volume law for the right Brownian Euler limit.
Transposition transfers multiplicativity from the left product. -/
theorem brownianSL_wedge_fixed_time (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (t : ℝ≥0) :
    HasLaw (fun ω => Real.log (wedgeNorm fun a => brownianSL hG t ω *ᵥ e a))
        (gaussianReal (aK d k * t) (Real.toNNReal (bK d k * t))) P ∧
      ∀ p : ℝ, Integrable (fun ω => wedgeNorm (fun a => brownianSL hG t ω *ᵥ e a) ^ p) P ∧
        ∫ ω, wedgeNorm (fun a => brownianSL hG t ω *ᵥ e a) ^ p ∂P =
          Real.exp (chatAExpK d k p * t) := by
  obtain ⟨hGt, hTr⟩ := transpose_brownianSL hd hG
  have hId (u : ℝ≥0) : IdentDistrib (brownianSL hG u) (leftBrownian hGt 1 u) P P := by
    have h := (identDistrib_transpose_brownianSL hd hG u).symm
    exact h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd (hTr u))
  let X := fun u ω => wedgeNorm (fun a => brownianSL hG u ω *ᵥ e a)
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hX (u : ℝ≥0) : Measurable (X u) := by
    simpa only [X, Function.comp_def, Real.rpow_one] using
      (measurable_wedgeNorm_rpow_mulVec e 1).comp (brownianSL hG u).measurable
  have hM (p : ℝ) : Integrable (fun ω => X t ω ^ p) P ∧
      (∫ ω, X t ω ^ p ∂P) = Real.exp (chatAExpK d k p * t) := by
    obtain ⟨C, -, hC⟩ := exists_integral_wedge_rpow_brownianSL_generator_le hd hG hk hkd e he p
    have hl (u : ℝ≥0) : (∫⁻ ω, ENNReal.ofReal (X u ω ^ p) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (wedgeNorm (fun a => leftBrownian hGt 1 u ω *ᵥ e a) ^ p) ∂P :=
      (((hId u).comp (measurable_wedgeNorm_rpow_mulVec e p)).comp ENNReal.measurable_ofReal).lintegral_eq
    refine integrable_eq_exp_of_lintegral_mul (fun u => ((hX u).pow_const p).aemeasurable)
      (fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) (fun s u => ?_) hC t
    rw [hl (s + u), hl s, hl u]
    exact lintegral_wedgeNorm_rpow_leftBrownian_add hd hGt 1 hkd he p s u
  have hpos : ∀ᵐ ω ∂P, 0 < X t ω := by
    have hdet := ae_isUnit_det_leftBrownian hd hGt 1 t
    have hposTr : ∀ᵐ ω ∂P, IsUnit (brownianSL hG t ω).det := by
      filter_upwards [hdet, hTr t] with ω hω htr
      have hh := congrArg Matrix.det htr
      rw [det_transpose] at hh
      exact hh.symm ▸ hω
    exact hposTr.mono fun _ hω => wedgeNorm_mulVec_pos hω he
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hb : 0 ≤ bK d k * (t : ℝ) := by
    unfold bK
    positivity
  refine ⟨hasLaw_log_of_rpow_moments (hX t).aemeasurable hpos (fun p => ?_), hM⟩
  refine ⟨(hM p).1, (hM p).2.trans ?_⟩
  rw [Real.coe_toNNReal _ hb, chatAExpK]
  congr 1
  ring

end MatrixChaos.Lengths
