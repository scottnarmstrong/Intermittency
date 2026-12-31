module

public import IntermittentField.Exponents.Replacement.Test
import AnomalousScaling.LocalStability.Meas.Solution

/-!
# The energy identity of Lemma 8.3

Step 2 of the proof of Lemma 8.3 (`sections/08-exponents.tex:133–138`): test the equation of `u` with
`w + η(v - c_v)` and the equation of `v` with `(1 - η) w`, where `w = u - v ∈ H¹₀(D)`, and subtract.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling (IsUniformlyElliptic)

namespace IntermittentField

variable {d : ℕ}

/-- The gradient of a smooth function, as a vector field. -/
@[expose] noncomputable def exreplGrad (η : Vec d → ℝ) (x : Vec d) : Vec d := fun i ↦ fderiv ℝ η x (basisVec i)

/-- Quadratic form of a field with scalar symmetric part. -/
theorem exrepl_quad {A : Mat d} {ν : ℝ} (h : symmPart A = ν • (1 : Mat d)) (z : Vec d) :
    vecDot z (matVecMul A z) = ν * vecDot z z := by
  rw [← vecDot_matVecMul_symmPart, h]
  change vecDot z ((ν • (1 : Mat d)).mulVec z) = ν * vecDot z z
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, vecDot_smul_right]

/-- Polarization of `exrepl_quad`: for a field with scalar symmetric part `ν`,
`x·Ay + y·Ax = 2ν x·y`. -/
theorem exrepl_polar {A : Mat d} {ν : ℝ} (h : symmPart A = ν • (1 : Mat d)) (x y : Vec d) :
    vecDot x (matVecMul A y) + vecDot y (matVecMul A x) = 2 * ν * vecDot x y := by
  have h1 := exrepl_quad h (x + y)
  have h2 := exrepl_quad h x
  have h3 := exrepl_quad h y
  simp only [matVecMul_add, vecDot_add_left, vecDot_add_right] at h1
  rw [vecDot_comm y x] at h1
  linarith

/-- The pointwise algebra of `exrepl_identity_multi`: the cutoff gradient `gη` and the gradients `gψv`, `gψw`
of two smooth correction functions enter linearly. -/
private theorem exrepl_pointwise_psi {A : Mat d} {ν e vv wv : ℝ} (h : symmPart A = ν • (1 : Mat d))
    (gw gv gη gψv gψw : Vec d) :
    vecDot (matVecMul A (gw + gv)) (gw + e • gv + (vv • gη - gψv))
      - vecDot (matVecMul A gv) ((1 - e) • gw - wv • gη) - vecDot (matVecMul A gv) gψw
    = (1 - e) * (ν * vecNormSq gw) + e * (ν * vecNormSq (gw + gv))
      + ((vecDot gη (vv • matVecMul A (gw + gv)) - vecDot gψv (matVecMul A (gw + gv)))
        + (vecDot gη (wv • matVecMul A gv) - vecDot gψw (matVecMul A gv))) := by
  have hw := exrepl_quad h gw
  have hv := exrepl_quad h gv
  have hp := exrepl_polar h gw gv
  change _ = (1 - e) * (ν * vecDot gw gw) + e * (ν * vecDot (gw + gv) (gw + gv)) + _
  rw [vecDot_comm gw (matVecMul A gw)] at hw
  rw [vecDot_comm gv (matVecMul A gv)] at hv
  rw [vecDot_comm gw (matVecMul A gv), vecDot_comm gv (matVecMul A gw)] at hp
  simp only [matVecMul_add, vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_smul_right,
    vecDot_comm gη, vecDot_comm gψv, vecDot_comm gψw, sub_eq_add_neg, vecDot_neg_right, vecDot_comm gv gw]
  linear_combination hw + e * hp + e * hv


/-- The flux of a bounded field applied to an `H¹` gradient is square integrable. -/
theorem exrepl_memLp_flux {D : Set (Vec d)} {a : CoeffField d} (ha : IsUniformlyElliptic D a)
    (u : H1Function D) : MemLp (fun x ↦ matVecMul (a x) (u.grad x)) 2 (volume.restrict D) :=
  MemLp.of_eval fun i ↦ memLp_finsetSum Finset.univ fun j _ ↦
    (ha.1 i j).mul (MemLp.eval u.grad_memVectorL2 j) (r := 2)

/-- The dot product of two square integrable vector fields is integrable. -/
theorem exrepl_integrable_dot {U : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)) :
    Integrable (fun x ↦ vecDot (F x) (G x)) (volume.restrict U) :=
  AnomalousScaling.LocalStability.locMeas_integrable_vecDot hF hG

/-- The dot product of a bounded field with a square integrable scalar times a square integrable field
is integrable. -/
theorem exrepl_integrable_weighted {μ : Measure (Vec d)} {g F : Vec d → Vec d} {s : Vec d → ℝ}
    (hg : MemLp g ⊤ μ) (hs : MemLp s 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun x ↦ vecDot (g x) (s x • F x)) μ :=
  integrable_finsetSum _ fun i _ ↦ by
    have h1 : MemLp (fun x ↦ s x * F x i) 1 μ := hs.mul (hF.eval i) (r := 1)
    exact (hg.eval i).integrable_mul h1

/-- The gradient of a function constant on an open set vanishes there. -/
theorem exreplGrad_eq_zero_of_const {η : Vec d → ℝ} {O : Set (Vec d)} (hO : IsOpen O) {c : ℝ}
    (h : ∀ x ∈ O, η x = c) {x : Vec d} (hx : x ∈ O) : exreplGrad η x = 0 := by
  have : η =ᶠ[nhds x] fun _ ↦ c := Filter.eventually_of_mem (hO.mem_nhds hx) h
  funext i
  simp [exreplGrad, this.fderiv_eq]

/-- The gradient of a function equal to `1` on an open set vanishes there. -/
theorem exreplGrad_eq_zero {η : Vec d → ℝ} {O : Set (Vec d)} (hO : IsOpen O)
    (h : ∀ x ∈ O, η x = 1) {x : Vec d} (hx : x ∈ O) : exreplGrad η x = 0 :=
  exreplGrad_eq_zero_of_const hO h hx

/-- The gradient of a smooth compactly supported function lies in every `Lᵖ`. -/
theorem exreplGrad_memLp {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (p : ENNReal) (μ : Measure (Vec d)) [IsFiniteMeasureOnCompacts μ] : MemLp (exreplGrad η) p μ := by
  refine MemLp.of_eval fun i ↦ ?_
  have hc : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · exact (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · exact hηc.fderiv_apply ℝ (basisVec i)

/-- The gradient of `c • η` is `c` times the gradient of `η`. -/
theorem exreplGrad_const_mul {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (c : ℝ) (x : Vec d) :
    exreplGrad (fun y ↦ c * η y) x = c • exreplGrad η x := by
  have : DifferentiableAt ℝ η x := (hη.differentiable (by simp)) x
  funext i
  simp [exreplGrad, fderiv_const_mul this]

/-- The energy identity of Step 2 in the proof of Lemma 8.3, for several cutoffs at once: `u` and `v`
solve the equations of `a` and `a'` in a bounded convex domain `D`, these agree outside `O`,
`w = u - v ∈ H¹₀(D)`, `η` is a smooth cutoff with compact support in `D` which equals `1` on the open
set `O`, and `ψv`, `ψw` are smooth functions with compact support in `D` (the cutoff times a constant in
`exrepl_identity`, a combination `∑ cₐ ηₐ` of the cutoffs of several cubes in
`exrepl_energy_core_multi`), with `∇ψw = 0` on `O`. -/
theorem exrepl_identity_multi {D O : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D) (hO : IsOpen O)
    {η ψv ψw : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηD : tsupport η ⊆ D) (hψv : ContDiff ℝ (⊤ : ℕ∞) ψv) (hψvc : HasCompactSupport ψv)
    (hψvD : tsupport ψv ⊆ D) (hψw : ContDiff ℝ (⊤ : ℕ∞) ψw) (hψwc : HasCompactSupport ψw)
    (hψwD : tsupport ψw ⊆ D) (hηO : ∀ x ∈ O, η x = 1) (hψO : ∀ x ∈ O, exreplGrad ψw x = 0)
    {a a' : CoeffField d} (ha : IsUniformlyElliptic D a) {ν : ℝ}
    (hsym : ∀ᵐ x ∂volume.restrict D, symmPart (a x) = ν • (1 : Mat d))
    (hag : ∀ᵐ x ∂volume.restrict D, x ∉ O → a x = a' x)
    {u v : H1Function D} (hu : IsDivFormWeakSolutionOn a D u 0)
    (hv : IsDivFormWeakSolutionOn a' D v 0)
    (w : H10Function D) (hw : w.toH1Function = u - v) :
    Integrable (fun x ↦ (1 - η x) * (ν * vecNormSq (w.grad x)) + η x * (ν * vecNormSq (u.grad x)))
        (volume.restrict D) ∧
    ∫ x in D, ((1 - η x) * (ν * vecNormSq (w.grad x)) + η x * (ν * vecNormSq (u.grad x))) =
      -∫ x in D, ((vecDot (exreplGrad η x) (v x • matVecMul (a x) (u.grad x))
          - vecDot (exreplGrad ψv x) (matVecMul (a x) (u.grad x)))
        + (vecDot (exreplGrad η x) (w x • matVecMul (a x) (v.grad x))
          - vecDot (exreplGrad ψw x) (matVecMul (a x) (v.grad x)))) := by
  have hDo : IsOpen D := hD.isOpen
  have : IsFiniteMeasure (volume.restrict D) := hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have : IsFiniteMeasure (volumeMeasureOn D) := ‹IsFiniteMeasure (volume.restrict D)›
  let ψvH : H10Function D := H10Function.ofContDiff hDo hψv hψvc hψvD
  let ψwH : H10Function D := H10Function.ofContDiff hDo hψw hψwc hψwD
  let φ₁ : H1Function D :=
    w.toH1Function + v.mulContDiffHasCompactSupport hη hηc - ψvH.toH1Function
  let φ₂ : H1Function D := w.toH1Function - w.toH1Function.mulContDiffHasCompactSupport hη hηc
  have hφ₁ : MemH10 D φ₁.toFun := by
    have := memH10_sub (memH10_add w.memH10 (memH10_mul_of_contDiff_hasCompactSupport hD hη hηc hηD
      ⟨v, rfl⟩)) ψvH.memH10
    simpa [φ₁, H1Function.add_toFun, H1Function.sub_toFun,
      H1Function.mulContDiffHasCompactSupport_toFun] using this
  have hφ₂ : MemH10 D φ₂.toFun := by
    have := memH10_sub w.memH10 (memH10_mul_of_contDiff_hasCompactSupport hD hη hηc hηD
      ⟨w.toH1Function, rfl⟩)
    simpa [φ₂, H1Function.sub_toFun, H1Function.mulContDiffHasCompactSupport_toFun] using this
  have h₁ := exrepl_weak_test hDo hu φ₁ hφ₁
  have h₂ := exrepl_weak_test hDo hv φ₂ hφ₂
  have h₃ := hv ψwH
  have hgu : ∀ x, u.grad x = w.grad x + v.grad x := fun x ↦ by
    have : w.grad x = u.grad x - v.grad x := by
      rw [hw, H1Function.sub_grad]
    rw [this, sub_add_cancel]
  have hwv : ∀ x, w x = u x - v x := fun x ↦ by
    rw [hw, H1Function.sub_toFun]
  have hφ₁g : ∀ x, φ₁.grad x =
      w.grad x + η x • v.grad x + (v x • exreplGrad η x - exreplGrad ψv x) := fun x ↦ by
    funext i
    simp only [φ₁, ψvH, H1Function.add_grad, H1Function.sub_grad,
      H1Function.mulContDiffHasCompactSupport_grad, exreplGrad, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [show (H10Function.ofContDiff hDo hψv hψvc hψvD).grad x i = (fderiv ℝ ψv x) (basisVec i) from rfl]
    ring
  have hφ₂g : ∀ x, φ₂.grad x = (1 - η x) • w.grad x - w x • exreplGrad η x := fun x ↦ by
    funext i
    simp only [φ₂, H1Function.sub_grad, H1Function.mulContDiffHasCompactSupport_grad, exreplGrad,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- replacing `a'` by `a` where the test gradient lives
  have hrep : ∀ᵐ x ∂volume.restrict D, ∀ g : Vec d, (x ∈ O → g = 0) →
      vecDot (matVecMul (a' x) (v.grad x)) g = vecDot (matVecMul (a x) (v.grad x)) g := by
    filter_upwards [hag] with x hx g hg
    by_cases hxO : x ∈ O
    · rw [hg hxO, vecDot_zero_right, vecDot_zero_right]
    · rw [hx hxO]
  have hη0 : ∀ x ∈ O, exreplGrad η x = 0 := fun x hx ↦ exreplGrad_eq_zero hO hηO hx
  have hmem : ∀ᵐ x ∂volume.restrict D, x ∈ D := ae_restrict_mem hDo.measurableSet
  have h₂' : ∫ x in D, vecDot (matVecMul (a x) (v.grad x)) (φ₂.grad x) = 0 := by
    rw [← h₂]
    refine integral_congr_ae ((hrep.and hmem).mono fun x hx ↦ (hx.1 _ fun hxO ↦ ?_).symm)
    rw [hφ₂g, hηO x hxO, hη0 x hxO]
    simp
  have h₃' : ∫ x in D, vecDot (matVecMul (a x) (v.grad x)) (exreplGrad ψw x) = 0 := by
    have h3 : ∫ x in D, vecDot (matVecMul (a' x) (v.grad x)) (exreplGrad ψw x) = 0 := by
      have h3 := h₃
      simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h3
      exact h3
    rw [← h3]
    exact integral_congr_ae (hrep.mono fun x hx ↦ (hx _ (hψO x)).symm)
  -- integrability
  have hfin : IsFiniteMeasureOnCompacts (volume.restrict D) := inferInstance
  have hη2 : MemLp (exreplGrad η) 2 (volume.restrict D) := exreplGrad_memLp hη hηc 2 _
  have hηt : MemLp (exreplGrad η) ⊤ (volume.restrict D) := exreplGrad_memLp hη hηc ⊤ _
  have hψv2 : MemLp (exreplGrad ψv) 2 (volume.restrict D) := exreplGrad_memLp hψv hψvc 2 _
  have hψw2 : MemLp (exreplGrad ψw) 2 (volume.restrict D) := exreplGrad_memLp hψw hψwc 2 _
  have hfu := exrepl_memLp_flux ha u
  have hfv := exrepl_memLp_flux ha v
  have hvc : MemLp (fun x ↦ v x) 2 (volume.restrict D) := v.memL2
  have hwc : MemLp (fun x ↦ w x) 2 (volume.restrict D) := w.memL2
  have I1 := AnomalousScaling.LocalStability.locMeas_integrable_vecDot hfu φ₁.grad_memVectorL2
  have I2 := AnomalousScaling.LocalStability.locMeas_integrable_vecDot hfv φ₂.grad_memVectorL2
  have I3 := AnomalousScaling.LocalStability.locMeas_integrable_vecDot hfv hψw2
  have IX : Integrable (fun x ↦ (vecDot (exreplGrad η x) (v x • matVecMul (a x) (u.grad x))
          - vecDot (exreplGrad ψv x) (matVecMul (a x) (u.grad x)))
        + (vecDot (exreplGrad η x) (w x • matVecMul (a x) (v.grad x))
          - vecDot (exreplGrad ψw x) (matVecMul (a x) (v.grad x)))) (volume.restrict D) :=
    ((exrepl_integrable_weighted hηt hvc hfu).sub
      (AnomalousScaling.LocalStability.locMeas_integrable_vecDot hψv2 hfu)).add
    ((exrepl_integrable_weighted hηt hwc hfv).sub
      (AnomalousScaling.LocalStability.locMeas_integrable_vecDot hψw2 hfv))
  have I12 : Integrable (fun x ↦ vecDot (matVecMul (a x) (u.grad x)) (φ₁.grad x)
      - vecDot (matVecMul (a x) (v.grad x)) (φ₂.grad x)) (volume.restrict D) := I1.sub I2
  have hsum : ∫ x in D, (vecDot (matVecMul (a x) (u.grad x)) (φ₁.grad x)
      - vecDot (matVecMul (a x) (v.grad x)) (φ₂.grad x)
      - vecDot (matVecMul (a x) (v.grad x)) (exreplGrad ψw x)) = 0 := by
    rw [integral_sub I12 I3, integral_sub I1 I2, h₁, h₂', h₃']
    ring
  have hae : (fun x ↦ vecDot (matVecMul (a x) (u.grad x)) (φ₁.grad x)
      - vecDot (matVecMul (a x) (v.grad x)) (φ₂.grad x)
      - vecDot (matVecMul (a x) (v.grad x)) (exreplGrad ψw x)) =ᵐ[volume.restrict D]
      fun x ↦ ((1 - η x) * (ν * vecNormSq (w.grad x)) + η x * (ν * vecNormSq (u.grad x))) +
        ((vecDot (exreplGrad η x) (v x • matVecMul (a x) (u.grad x))
          - vecDot (exreplGrad ψv x) (matVecMul (a x) (u.grad x)))
        + (vecDot (exreplGrad η x) (w x • matVecMul (a x) (v.grad x))
          - vecDot (exreplGrad ψw x) (matVecMul (a x) (v.grad x)))) := by
    filter_upwards [hsym] with x hx
    rw [hφ₁g, hφ₂g, hgu x, ← exrepl_pointwise_psi hx, ← hgu x, hwv x]
  have hL : Integrable (fun x ↦ (1 - η x) * (ν * vecNormSq (w.grad x)) +
      η x * (ν * vecNormSq (u.grad x))) (volume.restrict D) := by
    have := (I12.sub I3).sub IX
    refine this.congr ?_
    filter_upwards [hae] with x hx
    simp only [Pi.sub_apply]
    rw [hx]
    ring
  rw [integral_congr_ae hae, integral_add hL IX] at hsum
  exact ⟨hL, by linarith⟩

/-- The energy identity of Step 2 in the proof of Lemma 8.3: `u` and `v` solve the equations of `a` and
`a'` in a bounded convex domain `D`, these agree outside `O`, `w = u - v ∈ H¹₀(D)`, and `η` is a smooth
cutoff with compact support in `D` which equals `1` on the open set `O`. -/
theorem exrepl_identity {D O : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D) (hO : IsOpen O)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηD : tsupport η ⊆ D) (hηO : ∀ x ∈ O, η x = 1)
    {a a' : CoeffField d} (ha : IsUniformlyElliptic D a) {ν : ℝ}
    (hsym : ∀ᵐ x ∂volume.restrict D, symmPart (a x) = ν • (1 : Mat d))
    (hag : ∀ᵐ x ∂volume.restrict D, x ∉ O → a x = a' x)
    {u v : H1Function D} (hu : IsDivFormWeakSolutionOn a D u 0)
    (hv : IsDivFormWeakSolutionOn a' D v 0)
    (w : H10Function D) (hw : w.toH1Function = u - v) (cv cw : ℝ) :
    Integrable (fun x ↦ (1 - η x) * (ν * vecNormSq (w.grad x)) + η x * (ν * vecNormSq (u.grad x)))
        (volume.restrict D) ∧
    ∫ x in D, ((1 - η x) * (ν * vecNormSq (w.grad x)) + η x * (ν * vecNormSq (u.grad x))) =
      -∫ x in D, vecDot (exreplGrad η x)
        ((v x - cv) • matVecMul (a x) (u.grad x) + (w x - cw) • matVecMul (a x) (v.grad x)) := by
  have hc : ∀ c : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ c * η y) := fun c ↦ contDiff_const.mul hη
  have hcc : ∀ c : ℝ, HasCompactSupport (fun y ↦ c * η y) := fun c ↦ hηc.mul_left
  have hcD : ∀ c : ℝ, tsupport (fun y ↦ c * η y) ⊆ D := fun c ↦
    (tsupport_mul_subset_right (f := fun _ ↦ c)).trans hηD
  have hg0 : ∀ x ∈ O, exreplGrad (fun y ↦ cw * η y) x = 0 := fun x hx ↦ by
    rw [exreplGrad_const_mul hη, exreplGrad_eq_zero hO hηO hx, smul_zero]
  obtain ⟨hL, hid⟩ := exrepl_identity_multi hD hO hη hηc hηD (hc cv) (hcc cv) (hcD cv) (hc cw) (hcc cw)
    (hcD cw) hηO hg0 ha hsym hag hu hv w hw
  refine ⟨hL, hid.trans (congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)))⟩
  simp only [exreplGrad_const_mul hη, vecDot_smul_right, vecDot_add_right,
    sub_eq_add_neg, vecDot_smul_left]
  simp only [vecDot_comm (exreplGrad η x)]
  ring

end IntermittentField
