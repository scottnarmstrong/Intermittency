module

public import SpontaneousStochasticity.Viscous.Exist.Representative
public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Scale.WeakTransport
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Sobolev.H1.Translation

/-! # Affine covariance of the continuous viscous representatives -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MeasureTheory Set
open scoped Matrix.Norms.Elementwise Pointwise BoundedContinuousFunction

noncomputable section

variable {d : ℕ}

private theorem viscousScalarWeakSolution_smul_solution {Q : Set (Vec d)}
    {A : CoeffField d} {g : Vec d → ℝ} {w : H1Function Q}
    (hu : IsScalarForcedWeakSolution A Q g w) (a : ℝ) :
    IsScalarForcedWeakSolution A Q (fun x => a * g x) (a • w) := by
  refine ⟨hu.1.const_mul a, fun v => ?_⟩
  simp only [H1Function.smul_grad, matVecMul_smul, vecDot_smul_left,
    mul_assoc, integral_const_mul, hu.2 v]

private theorem viscousAffine_mem_imageCube (z c : Vec d) (r : ℝ)
    {s : ℝ} (hs : 0 < s) (y : Vec d) :
    z + s • y ∈ openCube c r ↔ y ∈ openCube (s⁻¹ • (c - z)) (r / s) := by
  rw [Scale.openCube_eq_affine_image z c r hs, mem_translateSet_iff_sub_mem,
    add_comm z (s • y), add_sub_cancel_right]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact (smul_right_injective (Vec d) hs.ne' hxy) ▸ hx
  · intro hy
    exact ⟨y, hy, rfl⟩

private theorem viscousAffine_ae_openCube (z c : Vec d) (r : ℝ) {s : ℝ}
    (hs : 0 < s) {P : Vec d → Prop} (hP : ∀ᵐ x ∂volumeMeasureOn (openCube c r), P x) :
    ∀ᵐ y ∂volumeMeasureOn (openCube (s⁻¹ • (c - z)) (r / s)), P (z + s • y) := by
  let Q := openCube (s⁻¹ • (c - z)) (r / s)
  have he := Scale.openCube_eq_affine_image z c r hs
  have ha : Measure.QuasiMeasurePreserving (s • · : Vec d → Vec d)
      (volumeMeasureOn Q) (volumeMeasureOn (s • Q)) := by
    refine ⟨measurable_const_smul s, ?_⟩
    rw [map_smul_volume_restrict hs Q]
    exact Measure.smul_absolutelyContinuous
  have hadd := measurePreserving_addRight_restrict_translateSet z (s • Q)
  rw [he] at hP
  filter_upwards [(hadd.quasiMeasurePreserving.comp ha).ae hP] with y hy
  exact add_comm (s • y) z ▸ hy

/-- Pull a bounded continuous datum back to the inverse-image cube. -/
def viscousAffineCubeBCF (z c : Vec d) (r : ℝ) {s : ℝ} (hs : 0 < s)
    (f : openCube c r →ᵇ ℝ) :
    openCube (s⁻¹ • (c - z)) (r / s) →ᵇ ℝ :=
  f.compContinuous
    ⟨fun y => ⟨z + s • y.1, (viscousAffine_mem_imageCube z c r hs y.1).2 y.2⟩,
      ((continuous_const.add (continuous_const_smul s)).comp continuous_subtype_val).subtype_mk _⟩

theorem viscousAffineCubeBCF_extend (z c : Vec d) (r : ℝ) {s : ℝ} (hs : 0 < s)
    (f : openCube c r →ᵇ ℝ) (y : Vec d) :
    extendCubeDatum (openCube (s⁻¹ • (c - z)) (r / s)) (viscousAffineCubeBCF z c r hs f) y =
      extendCubeDatum (openCube c r) f (z + s • y) := by
  rw [extendCubeDatum_apply, extendCubeDatum_apply]
  by_cases hy : y ∈ openCube (s⁻¹ • (c - z)) (r / s)
  · rw [dite_eq_left hy, dite_eq_left ((viscousAffine_mem_imageCube z c r hs y).2 hy)]
    unfold viscousAffineCubeBCF
    rfl
  · rw [dite_eq_right hy, dite_eq_right (fun h => hy ((viscousAffine_mem_imageCube z c r hs y).1 h))]


variable [NeZero d]

/-- The canonical ambient representative obeys the shift, viscosity and
forcing rescaling of sections/07-exits.tex:25–37. -/
theorem viscousCubeRep_triadic (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (z : Vec d) (l : ℤ) (c : Vec d) {r : ℝ} (hr : 0 < r)
    {lam : ℝ} (hlam : 0 ≤ lam) (F : Vec d → ℝ) (hF : Measurable F)
    {D : ℝ} (hFD : ∀ x, |F x| ≤ D) :
    let s : ℝ := (3 : ℝ) ^ l
    let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)
    let c' := s⁻¹ • (c - z)
    let r' := r / s
    let hR := div_pos hr (zpow_pos (by norm_num : (0 : ℝ) < 3) l)
    let ht := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ((2 - gamma) * (l : ℝ))
    let nu' : {v : ℝ // 0 < v} := ⟨b * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) nu.2⟩
    let F' := fun y : Vec d => F (z + s • y)
    let hF' : Measurable F' := hF.comp (continuous_const.add (continuous_const_smul s)).measurable
    ∀ y, viscousCubeRep hgamma j nu hd c hr lam hlam F hF hFD (z + s • y) =
      t * viscousCubeRep hgamma j' nu' hd c' (r := r') hR (t * lam)
        (mul_nonneg ht.le hlam) F' hF' (fun y => hFD (z + s • y)) y := by
  intro s b t j' c' r' hR ht nu' F' hF' y
  let V := viscousCubeRep hgamma j nu hd c hr lam hlam F hF hFD
  let Q' := openCube c' r'
  let a' := (viscousAnalyticData hgamma j' nu' hd).a
  let W : C(Vec d, ℝ) := t⁻¹ • V.comp ⟨(fun x => z + s • x),
    continuous_const.add (continuous_const_smul s)⟩
  have hs : 0 < s := zpow_pos (by norm_num) _
  obtain ⟨hV₀, u, hu, hw⟩ := viscousCubeRep_spec hgamma j nu hd c hr lam hlam F hF hFD
  rw [funext (viscousAnalyticData_a hgamma j nu hd)] at hw
  obtain ⟨v, hv, hweak⟩ := Scale.killedWeak_triadic_pullback hgamma j z l c r nu.1 lam F u hw
  let v' : H10Function Q' := t⁻¹ • v
  have hvweak : IsScalarForcedWeakSolution a' Q'
      (fun x => F' x - (t * lam) * v'.toH1Function.toFun x) v'.toH1Function := by
    have hh := viscousScalarWeakSolution_smul_solution hweak t⁻¹
    change IsScalarForcedWeakSolution _ Q'
      (fun x => t⁻¹ * (t * F' x - (t * lam) * v.toH1Function.toFun x)) v'.toH1Function at hh
    have heq : (fun x => t⁻¹ * (t * F' x - (t * lam) * v.toH1Function.toFun x)) =
        fun x => F' x - (t * lam) * v'.toH1Function.toFun x := by
      funext x
      change _ = _ - _ * (t⁻¹ * v.toH1Function.toFun x)
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      ring
    rw [heq] at hh
    exact hh
  have hW : W = viscousCubeRep hgamma j' nu' hd c' (r := r') hR (t * lam) (mul_nonneg ht.le hlam)
      F' hF' (fun x => hFD (z + s • x)) := by
    apply (existsUnique_viscousCubeRep hgamma j' nu' hd c' (r := r') hR (t * lam) (mul_nonneg ht.le hlam)
      F' hF' (fun x => hFD (z + s • x))).unique
    · refine ⟨fun x hx => ?_, v', ?_, hvweak⟩
      · change t⁻¹ * V (z + s • x) = 0
        rw [hV₀ _ (fun h => hx ((viscousAffine_mem_imageCube z c r hs x).1 h)), mul_zero]
      · filter_upwards [viscousAffine_ae_openCube z c r hs hu] with x hx
        change t⁻¹ * v.toH1Function.toFun x = t⁻¹ * V (z + s • x)
        rw [hv, hx]
    · exact viscousCubeRep_spec hgamma j' nu' hd c' hR (t * lam) (mul_nonneg ht.le hlam)
        F' hF' (fun x => hFD (z + s • x))
  rw [← hW]
  change V (z + s • y) = t * (t⁻¹ * V (z + s • y))
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- Scaling the load almost everywhere scales the canonical representative. -/
theorem viscousCubeRep_smul_ae (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ)
    (F G : Vec d → ℝ) (hF : Measurable F) (hG : Measurable G)
    {D E : ℝ} (hFD : ∀ x, |F x| ≤ D) (hGE : ∀ x, |G x| ≤ E)
    (hFG : F =ᵐ[volumeMeasureOn (openCube z r)] fun x => a * G x) :
    viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD =
      a • viscousCubeRep hgamma j nu hd z hr lam hlam G hG hGE := by
  let V := viscousCubeRep hgamma j nu hd z hr lam hlam G hG hGE
  obtain ⟨hV, u, hu, hw⟩ := viscousCubeRep_spec hgamma j nu hd z hr lam hlam G hG hGE
  apply (existsUnique_viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD).unique
  · exact viscousCubeRep_spec hgamma j nu hd z hr lam hlam F hF hFD
  · refine ⟨fun x hx => ?_, a • u, ?_, ?_⟩
    · change a * V x = 0
      rw [hV x hx, mul_zero]
    · filter_upwards [hu] with x hx
      exact congrArg (a * ·) hx
    · refine IsScalarForcedWeakSolution.congr_datum
        (viscousScalarWeakSolution_smul_solution hw a) ?_
      filter_upwards [hFG] with x hx
      change F x - lam * (a * u.toH1Function.toFun x) =
        a * (G x - lam * u.toH1Function.toFun x)
      rw [hx]
      ring

end

end SpontaneousStochasticity.Viscous
