module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Book.Ch01.Definitions
import AnomalousScaling.Ext.Statements.DirichletExtension
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet.Transport
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorPrefactor
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliScaleZeroCore
import Homogenization.CoarseGraining.OriginCubeEllipticRecovery.QuadraticMu
import Homogenization.Sobolev.H1.Algebra.Membership

/-!
# The Caccioppoli inequality with a right-hand side and boundary data

ABK26 Lemma 2.12, (2.91), on a rotated cube `Q = R(x + □_l)`, with the boundary condition `u = h` on
`∂Q ∩ R(x + z + □_{l-1})` for a datum `h ∈ H^{1+2t}(Q)` of mean zero. As in ABK26, the solution `v`
of `-∇·a∇v = 0` in `Q`, `v = h` on `∂Q` is subtracted, and the case of zero boundary datum,
`exists_caccioppoli_forced_rotCube`, is applied to `u - v`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

private theorem finite_rotCube (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ) :
    IsFiniteMeasure (volumeMeasureOn (rotCube R x l)) :=
  ⟨by rw [volumeMeasureOn, Measure.restrict_apply_univ]
      exact (rotCube_isDomain hR x l).2.1.measure_lt_top⟩

/-- The average over the core is at most `18^d` times the average over the cube. -/
private theorem core_average_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ)
    {z : Vec d} (hz : z ∈ openCubeSet (originCube d l)) {f : Vec d → ℝ}
    (hf : IntegrableOn f (rotCube R x l)) (hf0 : 0 ≤ᵐ[volume.restrict (rotCube R x l)] f) :
    volumeAverage (rotCube R x l ∩ rotCube R (x + z) (l - 2)) f ≤
      (18 : ℝ) ^ d * volumeAverage (rotCube R x l) f := by
  have hmp : MeasurePreserving (fun y ↦ matVecMul R (y + x)) volume volume :=
    (measurePreserving_matVecMul_orthogonal hR).comp (measurePreserving_add_right volume x)
  have hvol : ∀ V : Set (Vec d), MeasurableSet V →
      volume ((fun y ↦ matVecMul R (y + x)) ⁻¹' V) = volume V := fun V hV ↦
    hmp.measure_preimage hV.nullMeasurableSet
  have hQ := (rotCube_isDomain hR x l).1.measurableSet
  have hS := hQ.inter (rotCube_isDomain hR (x + z) (l - 2)).1.measurableSet
  have hratio := caccioppoliCoreSet_volumeRatio_le_eighteen_pow (originCube d l) hz
  have hpreQ := preimage_rigid_rotCube hR x 0 l
  rw [add_zero, cube_zero_eq] at hpreQ
  rw [← volume_openCubeSet_toReal, ← hpreQ, ← preimage_core hR, hvol _ hS, hvol _ hQ] at hratio
  have hI0 : 0 ≤ ∫ y in rotCube R x l, f y := integral_nonneg_of_ae hf0
  have hv : 0 < (volume (rotCube R x l)).toReal := ENNReal.toReal_pos
    ((rotCube_isDomain hR x l).1.measure_pos _ (rotCube_isDomain hR x l).2.2).ne'
    (rotCube_isDomain hR x l).2.1.measure_lt_top.ne
  have hle := setIntegral_mono_set hf hf0 (s := rotCube R x l ∩ rotCube R (x + z) (l - 2))
    (.of_forall Set.inter_subset_left)
  unfold volumeAverage
  refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ENNReal.toReal_nonneg)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hI0
  rwa [← div_eq_mul_inv, le_div_iff₀ hv]

/-- `q(u) ≤ 2 q(u - v) + 2 q(v)` for a nonnegative quadratic form. -/
private theorem quadratic_le {A : Mat d} (hA : ∀ ζ : Vec d, 0 ≤ vecDot ζ (matVecMul A ζ))
    (p v : Vec d) : vecDot p (matVecMul A p) ≤
      2 * vecDot (p - v) (matVecMul A (p - v)) + 2 * vecDot v (matVecMul A v) := by
  have h := hA (p - v - v)
  have h1 : ∀ a b : Vec d, matVecMul A (a - b) = matVecMul A a - matVecMul A b :=
    fun a b ↦ A.mulVec_sub a b
  have h2 : ∀ a b c : Vec d, vecDot (a - b) c = vecDot a c - vecDot b c := sub_dotProduct
  have h3 : ∀ a b c : Vec d, vecDot a (b - c) = vecDot a b - vecDot a c := dotProduct_sub
  simp only [h1, h2, h3] at h ⊢
  linarith

private theorem average_le_two_mul_add {V : Set (Vec d)} {f g k : Vec d → ℝ}
    (hf : IntegrableOn f V) (hg : IntegrableOn g V) (hk : IntegrableOn k V)
    (h : ∀ᵐ y ∂volume.restrict V, f y ≤ 2 * g y + 2 * k y) :
    volumeAverage V f ≤ 2 * volumeAverage V g + 2 * volumeAverage V k := by
  have h1 := integral_mono_ae hf ((hg.const_mul 2).add (hk.const_mul 2)) h
  have h2 : ∫ y in V, (2 * g y + 2 * k y) = 2 * (∫ y in V, g y) + 2 * ∫ y in V, k y := by
    rw [integral_add (hg.const_mul 2) (hk.const_mul 2), integral_const_mul, integral_const_mul]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans_eq h2)
    (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume V)))
  unfold volumeAverage
  linarith

private theorem energy_integrable (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ}
    {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a)
    (u : H1Function (rotCube R x l)) :
    IntegrableOn (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) (rotCube R x l) := by
  have := finite_rotCube hR x l
  exact integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2
    (compare_memVectorL2_flux ha u.grad_memVectorL2)

private theorem core_energy_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ}
    {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a) {z : Vec d}
    (hz : z ∈ openCubeSet (originCube d l)) (u v : H1Function (rotCube R x l)) :
    volumeAverage (rotCube R x l ∩ rotCube R (x + z) (l - 2))
        (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
      2 * volumeAverage (rotCube R x l ∩ rotCube R (x + z) (l - 2))
        (fun y ↦ vecDot ((u - v).grad y) (matVecMul (a y) ((u - v).grad y))) +
      2 * ((18 : ℝ) ^ d * volumeAverage (rotCube R x l)
        (fun y ↦ vecDot (v.grad y) (matVecMul (a y) (v.grad y)))) := by
  have hnn : ∀ᵐ y ∂volume.restrict (rotCube R x l), ∀ ζ, 0 ≤ vecDot ζ (matVecMul (a y) ζ) := by
    obtain ⟨c, hc, hell⟩ := ha.2
    filter_upwards [hell] with y hy ζ
    exact (mul_nonneg hc.le (vecNormSq_nonneg _)).trans (hy ζ)
  have hsub : rotCube R x l ∩ rotCube R (x + z) (l - 2) ⊆ rotCube R x l := Set.inter_subset_left
  have h1 := core_average_le hR x l hz (energy_integrable hR ha v)
    (hnn.mono fun y hy ↦ hy _)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h1 two_pos.le) _)
  refine average_le_two_mul_add ((energy_integrable hR ha u).mono_set hsub)
    ((energy_integrable hR ha (u - v)).mono_set hsub)
    ((energy_integrable hR ha v).mono_set hsub) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hnn] with y hy
  simp only [H1Function.sub_grad]
  exact quadratic_le hy _ _

private theorem isSolution_sub (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ}
    {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a) {g : Vec d → Vec d}
    {u v : H1Function (rotCube R x l)} (hu : IsDivFormWeakSolutionOn a (rotCube R x l) u g)
    (hv : IsDivFormWeakSolutionOn a (rotCube R x l) v 0) :
    IsDivFormWeakSolutionOn a (rotCube R x l) (u - v) g := fun φ ↦ by
  have := finite_rotCube hR x l
  have hint : ∀ u : H1Function (rotCube R x l), IntegrableOn
      (fun y ↦ vecDot (matVecMul (a y) (u.grad y)) (φ.toH1Function.grad y)) (rotCube R x l) :=
    fun u ↦ integrableOn_vecDot_of_memVectorL2 (compare_memVectorL2_flux ha u.grad_memVectorL2)
      φ.toH1Function.grad_memVectorL2
  have hsplit : ∀ y, vecDot (matVecMul (a y) ((u - v).grad y)) (φ.toH1Function.grad y) =
      vecDot (matVecMul (a y) (u.grad y)) (φ.toH1Function.grad y) -
        vecDot (matVecMul (a y) (v.grad y)) (φ.toH1Function.grad y) := fun y ↦ by
    rw [H1Function.sub_grad]
    exact (congrArg (vecDot · _) ((a y).mulVec_sub _ _)).trans (sub_dotProduct _ _ _)
  have h0 : ∀ y, vecDot ((0 : Vec d → Vec d) y) (φ.toH1Function.grad y) = 0 :=
    fun y ↦ zero_dotProduct _
  have hv' := hv φ
  simp only [h0, integral_zero, neg_zero] at hv'
  simp only [hsplit]
  rw [integral_sub (hint u) (hint v), hu φ, hv', sub_zero]

/-- The average of `(u - v)²`. -/
private theorem average_sub_sq_le {x : Vec d} {l : ℤ}
    (u v : H1Function (rotCube R x l)) :
    volumeAverage (rotCube R x l) (fun y ↦ (u - v).toFun y ^ 2) ≤
      2 * volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2) +
        2 * volumeAverage (rotCube R x l) (fun y ↦ v.toFun y ^ 2) := by
  refine average_le_two_mul_add (u - v).memL2.integrable_sq u.memL2.integrable_sq
    v.memL2.integrable_sq (.of_forall fun y ↦ ?_)
  simp only [H1Function.sub_toFun]
  nlinarith only [sq_nonneg (u.toFun y + v.toFun y)]

private theorem trace_sub {x y : Vec d} {l k : ℤ}
    {u h : H1Function (rotCube R x l)}
    (htr : Ch01.LocalizedZeroTraceFunctionOn (rotCube R x l) (rotCube R y k)
      (fun y ↦ u.toFun y - h.toFun y)) (w : H10Function (rotCube R x l)) :
    Ch01.LocalizedZeroTraceFunctionOn (rotCube R x l) (rotCube R y k)
      (u - (w.toH1Function + h)).toFun := by
  intro η hη hηc hsupp
  have h1 := memH10_sub (htr η hη hηc hsupp) ⟨w.mulContDiffHasCompactSupport hη hηc,
    H10Function.mulContDiffHasCompactSupport_toFun w hη hηc⟩
  have h2 : (fun y ↦ η y * (u - (w.toH1Function + h)).toFun y) =
      fun y ↦ η y * (u.toFun y - h.toFun y) - η y * w.toH1Function.toFun y := funext fun y ↦ by
    simp only [H1Function.sub_toFun, H1Function.add_toFun]
    ring
  exact h2 ▸ h1

private theorem ellipticity_order [NeZero d] (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    0 < lowerEllipticity t (.finite 1) R x l a ∧
    1 ≤ upperEllipticity s (.finite 1) R x l a / lowerEllipticity t (.finite 1) R x l a ∧
    0 ≤ upperEllipticity t (.finite 1) R x l a := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have h1adm : (Ch02.MultiscaleExponent.finite 1).IsAdmissible := le_refl (1 : ℝ)
  have hle : Ch02.lambdaSq (originCube d l) t (.finite 1) F ≤
      Ch02.LambdaSq (originCube d l) s (.finite 1) F :=
    Algsuperdiff.Section4.Provider.ExcessDecay.lambdaS_le_LambdaS (originCube d l) F hs ht
  have hp := Ch02.lambdaSq_pos (originCube d l) F ht h1adm
  rw [lowerEllipticity_eq hF, upperEllipticity_eq hF, upperEllipticity_eq hF]
  exact ⟨hp, (one_le_div hp).2 hle, Ch02.LambdaSq_nonneg _ F ht h1adm⟩

private theorem final_scalar {C D S σ e θ r X Y V U₁ U W F lam n : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hS : 0 ≤ S) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (he : 2 ≤ e) (hθ : 1 ≤ θ) (hr : 0 ≤ r)
    (hln : 0 ≤ lam * n) (hU : 0 ≤ U) (hF : 0 ≤ F) (hW : 0 ≤ W)
    (h1 : X ≤ 2 * Y + 2 * (S * V)) (h2 : Y ≤ (C / σ) ^ e * θ ^ r * (lam * n * U₁ + F))
    (h3 : V ≤ D * W) {Z : ℝ} (h4 : U₁ ≤ 2 * U + 2 * Z) (h5 : lam * n * Z ≤ D * W) :
    X ≤ ((4 + 4 * D + 2 * S * D) * (1 + C) / σ) ^ e * θ ^ r * (lam * n * U + (F + W)) := by
  set M := 4 + 4 * D + 2 * S * D with hM
  have hSD : 0 ≤ S * D := mul_nonneg hS hD.le
  have hM1 : 1 ≤ M := by linarith
  have hc1 : 1 ≤ (1 + C) / σ := by rw [one_le_div hσ]; linarith
  set P := ((1 + C) / σ) ^ e * θ ^ r with hP
  have hθr : 1 ≤ θ ^ r := Real.one_le_rpow hθ hr
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hc1 (by linarith)) hθr
  have hT : 0 ≤ lam * n * U := mul_nonneg hln hU
  have hPM : P * M ≤ (M * (1 + C) / σ) ^ e * θ ^ r := by
    rw [mul_div_assoc, Real.mul_rpow (by linarith) (by positivity), hP, mul_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ e := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hB : lam * n * U₁ + F ≤ 2 * (lam * n * U) + 2 * (D * W) + F := by
    have := mul_le_mul_of_nonneg_left h4 hln
    linarith
  have hB0 : 0 ≤ 2 * (lam * n * U) + 2 * (D * W) + F := by positivity
  have hY : Y ≤ P * (2 * (lam * n * U) + 2 * (D * W) + F) := by
    refine h2.trans ((mul_le_mul_of_nonneg_left hB (by positivity)).trans
      (mul_le_mul_of_nonneg_right ?_ hB0))
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
      (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  have hV : S * V ≤ P * (S * D * W) := by
    refine (mul_le_mul_of_nonneg_left h3 hS).trans ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hSD hW) hP1
  have hsum : 0 ≤ lam * n * U + (F + W) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hPM hsum)
  refine (h1.trans (add_le_add (mul_le_mul_of_nonneg_left hY two_pos.le)
    (mul_le_mul_of_nonneg_left hV two_pos.le))).trans ?_
  have hPnn : 0 ≤ P := zero_le_one.trans hP1
  refine le_trans (le_of_eq (show _ = P * (2 * (2 * (lam * n * U) + 2 * (D * W) + F) +
    2 * (S * D * W)) by ring)) (le_trans (mul_le_mul_of_nonneg_left ?_ hPnn)
      (mul_assoc P M _).ge)
  rw [hM]
  have := mul_nonneg hD.le hT
  have := mul_nonneg hD.le hF
  have := mul_nonneg hSD hT
  have := mul_nonneg hSD hF
  linarith

/-- The two bounds of `exists_dirichletExtension_rotCube` with the same right-hand side `D W`. -/
private theorem exists_extension_same (d : ℕ) [NeZero d] :
    ∃ D : ℝ, 0 < D ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ t : ℝ, 0 < t → t < 1 / 2 → ∀ h : H1Function (rotCube R x l),
        volumeAverage (rotCube R x l) h.toFun = 0 →
        fracSeminorm (2 * t) (rotCube R x l) h.grad ≠ ∞ →
        ∀ W : ℝ, W = (1 - 2 * t)⁻¹ * t ^ (-6 : ℝ) * upperEllipticity t (.finite 1) R x l a *
            ((3 : ℝ) ^ (2 * t * l) * fracFullNorm (2 * t) l (rotCube R x l) h.grad) ^ 2 →
        0 ≤ W ∧ ∃ w : H10Function (rotCube R x l),
          IsDivFormWeakSolutionOn a (rotCube R x l) (w.toH1Function + h) 0 ∧
          volumeAverage (rotCube R x l) (fun y ↦ vecDot ((w.toH1Function + h).grad y)
              (matVecMul (a y) ((w.toH1Function + h).grad y))) ≤ D * W ∧
          lowerEllipticity t (.finite 1) R x l a * (3 : ℝ) ^ (-2 * (l : ℝ)) *
              volumeAverage (rotCube R x l) (fun y ↦ (w.toH1Function + h).toFun y ^ 2) ≤
            D * W := by
  obtain ⟨D, hD, K⟩ := exists_dirichletExtension_rotCube d
  refine ⟨D, hD, fun R hR x l a ha t ht ht2 h hmean hfin W hW ↦ ?_⟩
  obtain ⟨w, hsol, hE, hL⟩ := K R hR x l a ha t ht ht2 h hmean hfin
  have hLam := (ellipticity_order hR ha ht ht).2.2
  have h1t : 0 < 1 - 2 * t := by linarith
  generalize upperEllipticity t (.finite 1) R x l a = Lam at hW hE hL hLam
  generalize (3 : ℝ) ^ (2 * t * l) * fracFullNorm (2 * t) l (rotCube R x l) h.grad = G
    at hW hE hL
  refine ⟨by rw [hW]; positivity, w, hsol, hE.trans ?_, hL.trans_eq (by rw [hW]; ring)⟩
  have h36 : t ^ (-3 : ℝ) ≤ t ^ (-6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht (by linarith) (by norm_num)
  have h37 : t ^ (-3 : ℝ) ≤ (1 - 2 * t)⁻¹ * t ^ (-6 : ℝ) :=
    h36.trans (le_mul_of_one_le_left (by positivity) ((one_le_inv₀ h1t).2 (by linarith)))
  rw [hW, mul_assoc D, mul_assoc D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h37 hLam) (sq_nonneg _)) hD.le

/-- **ABK26 Lemma 2.12, (2.91)**, on `R(x + □_l)`: the Caccioppoli inequality for
`-∇·a∇u = ∇·g` with `u = h` on `∂R(x + □_l) ∩ R(x + z + □_{l-1})`. -/
theorem exists_caccioppoli_boundaryData_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 / 2 → s + t < 1 →
      ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R x l) g →
        fracSeminorm (2 * t) (rotCube R x l) g ≠ ∞ →
      ∀ h : H1Function (rotCube R x l), volumeAverage (rotCube R x l) h.toFun = 0 →
        fracSeminorm (2 * t) (rotCube R x l) h.grad ≠ ∞ →
      ∀ z ∈ openCubeSet (originCube d l), ∀ u : H1Function (rotCube R x l),
        IsDivFormWeakSolutionOn a (rotCube R x l) u g →
        Ch01.LocalizedZeroTraceFunctionOn (rotCube R x l) (rotCube R (x + z) (l - 1))
          (fun y ↦ u.toFun y - h.toFun y) →
        volumeAverage (rotCube R x l ∩ rotCube R (x + z) (l - 2))
            (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
          (C / (1 - s - t)) ^ (2 + 4 * s / (1 - s - t)) *
            (upperEllipticity s (.finite 1) R x l a /
              lowerEllipticity t (.finite 1) R x l a) ^ ((1 - t) / (1 - s - t)) *
            (lowerEllipticity t (.finite 1) R x l a * (3 : ℝ) ^ (-2 * (l : ℝ)) *
                volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2) +
              ((1 - 2 * t)⁻¹ * t ^ (-11 : ℝ) * (lowerEllipticity t (.finite 1) R x l a)⁻¹ *
                ((3 : ℝ) ^ (2 * t * l) *
                  (fracSeminorm (2 * t) (rotCube R x l) g).toReal) ^ 2 +
              (1 - 2 * t)⁻¹ * t ^ (-6 : ℝ) * upperEllipticity t (.finite 1) R x l a *
                ((3 : ℝ) ^ (2 * t * l) *
                  fracFullNorm (2 * t) l (rotCube R x l) h.grad) ^ 2)) := by
  obtain ⟨C, hC, H⟩ := exists_caccioppoli_forced_rotCube d
  obtain ⟨D, hD, K⟩ := exists_extension_same d
  refine ⟨(4 + 4 * D + 2 * (18 : ℝ) ^ d * D) * (1 + C), by positivity,
    fun R hR x l a ha s t hs hs1 ht ht2 hst g hg hgfin h hmean hfin z hz u hu htr ↦ ?_⟩
  obtain ⟨hW, w, hsol, hE, hL⟩ := K R hR x l a ha t ht ht2 h hmean hfin _ rfl
  have h1 := core_energy_le hR ha hz u (w.toH1Function + h)
  have h2 := H R hR x l a ha s t hs hs1 ht ht2 hst g hg hgfin z hz (u - (w.toH1Function + h))
    (isSolution_sub hR ha hu hsol) (trace_sub htr w)
  have h3 := average_sub_sq_le u (w.toH1Function + h)
  obtain ⟨hlam, hθ, -⟩ := ellipticity_order hR ha hs ht
  have hσ : 0 < 1 - s - t := by linarith
  have h1t : 0 ≤ (1 - 2 * t)⁻¹ := inv_nonneg.2 (by linarith)
  have hF : 0 ≤ (1 - 2 * t)⁻¹ * t ^ (-11 : ℝ) * (lowerEllipticity t (.finite 1) R x l a)⁻¹ *
      ((3 : ℝ) ^ (2 * t * l) * (fracSeminorm (2 * t) (rotCube R x l) g).toReal) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg h1t (Real.rpow_nonneg ht.le _)) (inv_nonneg.2 hlam.le))
      (sq_nonneg _)
  exact final_scalar hC hD (pow_nonneg (by norm_num) d) hσ (by linarith)
    (le_add_of_nonneg_right (div_nonneg (by linarith) hσ.le)) hθ
    (div_nonneg (by linarith) hσ.le) (mul_nonneg hlam.le (Real.rpow_nonneg three_pos.le _))
    (volumeAverage_sq_nonneg _ _) hF hW h1 h2 hE h3 hL

end AnomalousScaling
