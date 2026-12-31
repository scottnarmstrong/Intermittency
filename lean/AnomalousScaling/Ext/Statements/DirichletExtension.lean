module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Ext.Statements.EllipticityComparison
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.HomogDet2.ZeroTrace
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section3.Provider.CoarseEllipticity.GridWeights
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorPrefactor
import Homogenization.CoarseGraining.OriginCubeEllipticRecovery.QuadraticMu
import Homogenization.Deterministic.CoarsePoincareRHS.SeminormRecurrence

/-!
# The solution with given boundary values

For `h ∈ H^{1+2t}(Q)` of mean zero, `Q = R(x + □_l)`, the solution `v` of `-∇·a∇v = 0` with `v = h`
on `∂Q` satisfies
`‖𝐬^{1/2}∇v‖² ≤ C t^{-3} Λ_t ‖∇h‖²_{H^{2t}}` and
`λ_t 3^{-2l} ‖v‖² ≤ C (1-2t)^{-1} t^{-6} Λ_t ‖∇h‖²_{H^{2t}}`.
These are the bounds of `∇v` and `v` in the proof of ABK26 Lemma 2.12.
-/

public section

open MeasureTheory Homogenization Homogenization.Book
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

private theorem inv_one_sub_rpow_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (1 - (3 : ℝ) ^ (-s))⁻¹ ≤ 2 * s⁻¹ := by
  have h1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  linarith [Algsuperdiff.Section3.Provider.CoarseEllipticity.one_sub_rpow_neg_inv_le hs]

/-- `[F]_{B^{-s}_{2,2}(Q)} ≤ (1 - 3^{-2s})^{-1/2} 3^{sl} ‖F‖_{L̲²(Q)}`. -/
private theorem besovNegSeminorm_le_average (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {s : ℝ}
    (hs : 0 < s) (x : Vec d) (l : ℤ) {F : Vec d → Vec d} (hF : MemVectorL2 (rotCube R x l) F) :
    besovNegSeminorm s R x l F ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * l) *
      (Real.sqrt ((1 - (3 : ℝ) ^ (-(2 * s)))⁻¹) *
        Real.sqrt (volumeAverage (rotCube R x l) fun y ↦ vecNormSq (F y)))) := by
  have havg : volumeAverage (openCubeSet (originCube d l))
      (fun y ↦ vecNormSq (rigidPullVec R x F y)) =
        volumeAverage (rotCube R x l) fun y ↦ vecNormSq (F y) := by
    have h := volumeAverage_dot_rigidPullVec hR x 0 l F F
    rwa [add_zero, cube_zero_eq] at h
  have h := besovNegSeminorm_sq_le_average hs l (memVectorL2_rigidPullVec hR hF)
  rw [besovNegSeminorm_rigidPullVec hR s x l hF, havg] at h
  have h0 : 0 ≤ (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹ := inv_nonneg.2 (sub_nonneg.2
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
  have hV : 0 ≤ volumeAverage (rotCube R x l) fun y ↦ vecNormSq (F y) :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ vecNormSq_nonneg _)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans_eq ?_)
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, Real.sq_sqrt h0, Real.sq_sqrt hV,
    ← Real.rpow_mul_natCast three_pos.le]
  refine congrArg ENNReal.ofReal ?_
  rw [show s * l * (2 : ℕ) = 2 * s * l by push_cast; ring]
  ring

/-- The triangle inequality for the negative seminorm, with a constant. -/
private theorem besovNegSeminorm_sub_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {s : ℝ}
    {x : Vec d} {l : ℤ} {F G : Vec d → Vec d} (hF : MemVectorL2 (rotCube R x l) F)
    (hG : MemVectorL2 (rotCube R x l) G) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFA : besovNegSeminorm s R x l F ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * l) * A))
    (hGB : besovNegSeminorm s R x l G ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * l) * B)) :
    besovNegSeminorm s R x l (fun y ↦ F y - G y) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s * l) * (2 * (A + B))) := by
  have h3 : 0 < (3 : ℝ) ^ (s * l) := Real.rpow_pos_of_pos three_pos _
  have hpart : ∀ {H : Vec d → Vec d} {D : ℝ}, MemVectorL2 (rotCube R x l) H → 0 ≤ D →
      besovNegSeminorm s R x l H ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * l) * D) → ∀ N,
      cubeBesovNegativeVectorPartialSeminormTwo (originCube d l) s N (rigidPullVec R x H) ≤ D := by
    intro H D hH hD h N
    rw [← besovNegSeminorm_rigidPullVec hR s x l hH] at h
    have h' := (ofReal_partial_le_besovNegSeminorm s l _ N).trans h
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
    exact le_of_mul_le_mul_left h' h3
  have hmem : ∀ {H : Vec d → Vec d}, MemVectorL2 (rotCube R x l) H →
      MemVectorL2 (cubeSet (originCube d l)) (rigidPullVec R x H) := fun hH ↦ by
    have h := memVectorL2_rigidPullVec hR hH
    unfold MemVectorL2 volumeMeasureOn at h ⊢
    rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hsub : rigidPullVec R x (fun y ↦ F y - G y) =
      fun y ↦ rigidPullVec R x F y - rigidPullVec R x G y :=
    funext fun y ↦ (matTranspose R).mulVec_sub _ _
  rw [← besovNegSeminorm_rigidPullVec hR s x l (F := fun y ↦ F y - G y) (hF.sub hG)]
  refine besovNegSeminorm_le_of_partial_le s l _ fun N ↦ ?_
  have h := sq_cubeBesovNegativeVectorPartialSeminormTwo_sub_le_two_mul_add (originCube d l) s
    _ _ (hmem hF) (hmem hG) N
  rw [← hsub] at h
  have hn : ∀ H : Vec d → Vec d,
      0 ≤ cubeBesovNegativeVectorPartialSeminormTwo (originCube d l) s N H :=
    fun H ↦ Real.sqrt_nonneg _
  have h1 := pow_le_pow_left₀ (hn _) (hpart hF hA hFA N) 2
  have h2 := pow_le_pow_left₀ (hn _) (hpart hG hB hGB N) 2
  refine le_of_sq_le_sq (h.trans ?_) (by positivity)
  nlinarith only [h1, h2, mul_nonneg hA hB, sq_nonneg A, sq_nonneg B]

/-- The numerical part of the two estimates; `e = t^{-3/2}`, `κ = (1-2t)^{-1/2}`,
`L = Λ_t^{1/2}`, `m = λ_t^{-1/2}`. -/
private theorem extension_scalar {C₁ C₂ C₃ C₄ e κ L m H N S A B X Y Z : ℝ} (_ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (he : 1 ≤ e) (hκ : 1 ≤ κ) (_ : 0 ≤ L)
    (hm : 0 ≤ m) (hLm : 1 ≤ m * L) (hN : 0 ≤ N) (hNH : N ≤ H)
    (hS : S ≤ C₁ * e * (2 * L) * H) (hA : A = C₂ * e * (2 * m) * S) (hB : B ≤ e ^ 2 * N)
    (hX : X ≤ C₃ * (2 * κ) * (2 * (A + B))) (hY : Y ≤ C₄ * N) (hZ : Z ≤ X + Y) :
    Z ≤ (16 * C₁ * C₂ * C₃ + 4 * C₃ + C₄) * (κ * e ^ 2 * (m * L) * H) := by
  have hH : 0 ≤ H := hN.trans hNH
  have he0 : 0 ≤ e := zero_le_one.trans he
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have he2 : 1 ≤ e ^ 2 := one_le_pow₀ he
  have hA' : A ≤ 4 * C₁ * C₂ * (e ^ 2 * (m * L) * H) := by
    rw [hA]
    refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring)
  have hB' : B ≤ e ^ 2 * (m * L) * H := by
    refine hB.trans ?_
    calc e ^ 2 * N ≤ e ^ 2 * 1 * H := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  have hX' : X ≤ C₃ * (2 * κ) * (2 * ((4 * C₁ * C₂ + 1) * (e ^ 2 * (m * L) * H))) := by
    refine hX.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hY' : Y ≤ C₄ * (κ * e ^ 2 * (m * L) * H) := by
    refine hY.trans (mul_le_mul_of_nonneg_left ?_ hC₄)
    have h1 : 1 ≤ κ * e ^ 2 * (m * L) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ he2) hLm
    exact hNH.trans (le_mul_of_one_le_left hH h1)
  linarith

private theorem extension_final {C₁ C₂ C₃ C₄ lam Lam U M G₀ B₀ e' e κ N G A Z X Y : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hlam : 0 < lam)
    (hle : lam ≤ Lam) (hU : U ≤ 2 * Real.sqrt Lam) (hM : M ≤ 2 * Real.sqrt lam⁻¹) (hU0 : 0 ≤ U)
    (hM0 : 0 ≤ M) (hG₀ : G₀ ≤ 2 * κ) (hB₀ : B₀ ≤ e ^ 2) (hB₀0 : 0 ≤ B₀) (he' : e' ≤ e)
    (he : 1 ≤ e) (hκ : 1 ≤ κ) (he'0 : 0 ≤ e') (hN : 0 ≤ N) (hG : 0 ≤ G)
    (hZ0 : 0 ≤ Z) (h1 : Real.sqrt A ≤ C₁ * e' * U * (N + G))
    (h2 : X ≤ C₃ * G₀ * (2 * (C₂ * e' * M * Real.sqrt A + B₀ * N))) (h3 : Y ≤ C₄ * N)
    (hZ : Z ≤ X + Y) :
    A ≤ (4 * C₁ ^ 2 + (16 * C₁ * C₂ * C₃ + 4 * C₃ + C₄) ^ 2) * e ^ 2 * Lam * (N + G) ^ 2 ∧
    lam * Z ^ 2 ≤ (4 * C₁ ^ 2 + (16 * C₁ * C₂ * C₃ + 4 * C₃ + C₄) ^ 2) * κ ^ 2 * (e ^ 2) ^ 2 *
      Lam * (N + G) ^ 2 := by
  have hLam : 0 ≤ Lam := hlam.le.trans hle
  have hL2 := Real.sq_sqrt hLam
  have hm2 := Real.sq_sqrt (inv_nonneg.2 hlam.le)
  have hL0 := Real.sqrt_nonneg Lam
  have hm0 := Real.sqrt_nonneg lam⁻¹
  have hLm : 1 ≤ Real.sqrt lam⁻¹ * Real.sqrt Lam := by
    rw [← Real.sqrt_mul (inv_nonneg.2 hlam.le)]
    exact Real.one_le_sqrt.2 (by rwa [inv_mul_eq_div, one_le_div hlam])
  set L := Real.sqrt Lam
  set m := Real.sqrt lam⁻¹
  set K := 16 * C₁ * C₂ * C₃ + 4 * C₃ + C₄ with hK
  have he0 : 0 ≤ e := zero_le_one.trans he
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hS : Real.sqrt A ≤ C₁ * e * (2 * L) * (N + G) := h1.trans (by gcongr)
  have hZ' : Z ≤ K * (κ * e ^ 2 * (m * L) * (N + G)) := by
    refine extension_scalar hC₁ hC₂ hC₃ hC₄ he hκ hL0 hm0 hLm hN (le_add_of_nonneg_right hG)
      hS rfl (mul_le_mul_of_nonneg_right hB₀ hN) (h2.trans ?_) h3 hZ
    gcongr
  constructor
  · refine (Real.sqrt_le_iff.1 hS).2.trans ?_
    calc (C₁ * e * (2 * L) * (N + G)) ^ 2 = 4 * C₁ ^ 2 * (e ^ 2 * L ^ 2 * (N + G) ^ 2) := by ring
      _ ≤ (4 * C₁ ^ 2 + K ^ 2) * (e ^ 2 * L ^ 2 * (N + G) ^ 2) := by
          gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by rw [hL2]; ring
  · calc lam * Z ^ 2 ≤ lam * (K * (κ * e ^ 2 * (m * L) * (N + G))) ^ 2 := by gcongr
      _ = K ^ 2 * ((lam * m ^ 2) * (κ ^ 2 * (e ^ 2) ^ 2 * L ^ 2 * (N + G) ^ 2)) := by ring
      _ ≤ (4 * C₁ ^ 2 + K ^ 2) * ((lam * m ^ 2) * (κ ^ 2 * (e ^ 2) ^ 2 * L ^ 2 * (N + G) ^ 2)) := by
          gcongr; exact le_add_of_nonneg_left (by positivity)
      _ = _ := by rw [hL2, hm2, mul_inv_cancel₀ hlam.ne']; ring

private theorem fracSeminorm_zero (s : ℝ) (U : Set (Vec d)) :
    fracSeminorm s U (0 : Vec d → Vec d) = 0 := by
  simp [fracSeminorm, vecNormSq, vecDot]

/-- The solution with boundary values `h`. -/
private theorem exists_extension [NeZero d] (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a)
    (h : H1Function (rotCube R x l)) :
    ∃ w : H10Function (rotCube R x l),
      IsDivFormWeakSolutionOn a (rotCube R x l) (w.toH1Function + h) 0 := by
  obtain ⟨w, hw⟩ := compare_exists_dirichlet (isOpenBoundedConvexDomain_rotCube hR x l)
    (rotCube_isDomain hR x l).2.2 ha (compare_memVectorL2_flux ha h.grad_memVectorL2)
  refine ⟨w, fun φ ↦ ?_⟩
  have hint : ∀ u : H1Function (rotCube R x l), IntegrableOn
      (fun y ↦ vecDot (matVecMul (a y) (u.grad y)) (φ.toH1Function.grad y)) (rotCube R x l) :=
    fun u ↦ integrableOn_vecDot_of_memVectorL2 (compare_memVectorL2_flux ha u.grad_memVectorL2)
      φ.toH1Function.grad_memVectorL2
  have hsplit : ∀ y, vecDot (matVecMul (a y) ((w.toH1Function + h).grad y))
      (φ.toH1Function.grad y) =
      vecDot (matVecMul (a y) (w.toH1Function.grad y)) (φ.toH1Function.grad y) +
        vecDot (matVecMul (a y) (h.grad y)) (φ.toH1Function.grad y) := fun y ↦ by
    rw [H1Function.add_grad]
    exact (congrArg (vecDot · _) ((a y).mulVec_add _ _)).trans (add_dotProduct _ _ _)
  have h0 : ∀ y, vecDot ((0 : Vec d → Vec d) y) (φ.toH1Function.grad y) = 0 :=
    fun y ↦ zero_dotProduct _
  simp only [hsplit, h0, integral_zero, neg_zero]
  rw [integral_add (hint w.toH1Function) (hint h), hw φ, neg_add_cancel]

private theorem vecNorm_average_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (l : ℤ) {F : Vec d → Vec d} (hF : MemVectorL2 (rotCube R x l) F) :
    vecNorm (volumeAverageVec (rotCube R x l) F) ≤
      Real.sqrt (volumeAverage (rotCube R x l) fun y ↦ vecNormSq (F y)) := by
  obtain ⟨hopen, hbdd, hne⟩ := rotCube_isDomain hR x l
  have : IsFiniteMeasure (volumeMeasureOn (rotCube R x l)) :=
    ⟨by rw [volumeMeasureOn, Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [Ch02.vecNorm_sq_eq_vecNormSq]
  exact vecNormSq_volumeAverage_le_volumeAverage_vecNormSq hopen.measurableSet
    (ENNReal.toReal_pos (hopen.measure_pos _ hne).ne' hbdd.measure_lt_top.ne).ne' hF

/-- The ellipticity constants with the exponents one and two on a rotated cube. -/
private theorem ellipticity_facts [NeZero d] (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a) {t : ℝ}
    (ht : 0 < t) :
    0 < lowerEllipticity t (.finite 1) R x l a ∧
    lowerEllipticity t (.finite 1) R x l a ≤ upperEllipticity t (.finite 1) R x l a ∧
    upperEllipticity t (.finite 2) R x l a ^ (1 / 2 : ℝ) ≤
      2 * Real.sqrt (upperEllipticity t (.finite 1) R x l a) ∧
    lowerEllipticity t (.finite 2) R x l a ^ (-(1 / 2) : ℝ) ≤
      2 * Real.sqrt (lowerEllipticity t (.finite 1) R x l a)⁻¹ ∧
    0 ≤ upperEllipticity t (.finite 2) R x l a ∧ 0 ≤ lowerEllipticity t (.finite 2) R x l a := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have h1adm : (Ch02.MultiscaleExponent.finite 1).IsAdmissible := le_refl (1 : ℝ)
  have h2adm : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := one_le_two (α := ℝ)
  have hΛ2 := LambdaSq_two_le_two_mul_one (originCube d l) F ht
  have hlam2 := lambdaSq_one_le_two_mul_two (originCube d l) F ht
  have hle : Ch02.lambdaSq (originCube d l) t (.finite 1) F ≤
      Ch02.LambdaSq (originCube d l) t (.finite 1) F :=
    Algsuperdiff.Section4.Provider.ExcessDecay.lambdaS_le_LambdaS (originCube d l) F ht ht
  have hp1 := Ch02.lambdaSq_pos (originCube d l) F ht h1adm
  have hp2 := Ch02.lambdaSq_pos (originCube d l) F ht h2adm
  rw [lowerEllipticity_eq hF, lowerEllipticity_eq hF, upperEllipticity_eq hF,
    upperEllipticity_eq hF]
  refine ⟨hp1, hle, ?_, ?_, Ch02.LambdaSq_nonneg _ F ht h2adm, hp2.le⟩
  · rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (hp1.le.trans hle)]
    linarith
  · rw [Real.rpow_neg hp2.le, ← Real.inv_rpow hp2.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (inv_nonneg.2 hp1.le),
      inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp2 hp1]
    linarith

/-- The Poincaré inequality for a function of mean zero. -/
private theorem exists_poincare_mean_zero (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (x : Vec d) (l : ℤ)
      (h : H1Function (rotCube R x l)), volumeAverage (rotCube R x l) h.toFun = 0 →
        (3 : ℝ) ^ (-l) * normalizedL2On (rotCube R x l) h.toFun ≤
          C * Real.sqrt (volumeAverage (rotCube R x l) fun y ↦ vecNormSq (h.grad y)) := by
  obtain ⟨C, hC, H⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  refine ⟨C * 2 * 2, by positivity, fun R hR x l h hmean ↦ ?_⟩
  have h1 := H R hR x l (1 / 2) (by norm_num) (by norm_num) h
  have h2 := besovNegSeminorm_le_average hR (s := 1 - 1 / 2) (by norm_num) x l h.grad_memVectorL2
  have h3 := h1.trans (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    cubeOscillation, hmean] at h3
  simp only [sub_zero] at h3
  refine h3.trans ?_
  have h4 : Real.sqrt ((1 - (3 : ℝ) ^ (-(2 * (1 - 1 / 2 : ℝ))))⁻¹) ≤ 2 := by
    rw [Real.sqrt_le_left two_pos.le, show -(2 * (1 - 1 / 2 : ℝ)) = -1 by norm_num,
      Real.rpow_neg_one]
    norm_num
  have h5 : (3 : ℝ) ^ ((1 / 2 - 1 : ℝ) * l) * (3 : ℝ) ^ ((1 - 1 / 2 : ℝ) * l) = 1 := by
    rw [← Real.rpow_add three_pos, ← add_mul]
    norm_num
  set N := Real.sqrt (volumeAverage (rotCube R x l) fun y ↦ vecNormSq (h.grad y))
  calc C * (1 / 2 : ℝ)⁻¹ * (3 : ℝ) ^ ((1 / 2 - 1 : ℝ) * l) * ((3 : ℝ) ^ ((1 - 1 / 2 : ℝ) * l) *
          (Real.sqrt ((1 - (3 : ℝ) ^ (-(2 * (1 - 1 / 2 : ℝ))))⁻¹) * N)) =
        C * 2 * ((3 : ℝ) ^ ((1 / 2 - 1 : ℝ) * l) * (3 : ℝ) ^ ((1 - 1 / 2 : ℝ) * l)) *
          (Real.sqrt ((1 - (3 : ℝ) ^ (-(2 * (1 - 1 / 2 : ℝ))))⁻¹) * N) := by
        rw [one_div, inv_inv]; ring
    _ ≤ C * 2 * 1 * (2 * N) := by
        rw [h5]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _))
          (by positivity)
    _ = _ := by ring

private theorem le_of_ofReal_le_mul {X c r r' D : ℝ} {b : ℝ≥0∞} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hrr : r * r' = 1) (h : ENNReal.ofReal X ≤ ENNReal.ofReal (c * r) * b)
    (hb : b ≤ ENNReal.ofReal (r' * D)) : X ≤ c * D := by
  have h3 := h.trans (mul_le_mul_right hb _)
  have he : c * r * (r' * D) = c * D := by
    rw [mul_assoc, ← mul_assoc r, hrr, one_mul]
  rwa [← ENNReal.ofReal_mul (mul_nonneg hc hr), he,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hD)] at h3

/-- The energy of the solution. -/
private theorem exists_extension_energy (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ t : ℝ, 0 < t → t < 1 / 2 → ∀ h : H1Function (rotCube R x l),
        fracSeminorm (2 * t) (rotCube R x l) h.grad ≠ ∞ →
        ∀ w : H10Function (rotCube R x l), ∀ v : H1Function (rotCube R x l),
          v = w.toH1Function + h → IsDivFormWeakSolutionOn a (rotCube R x l) v 0 →
          Real.sqrt (volumeAverage (rotCube R x l)
              (fun y ↦ vecDot (v.grad y) (matVecMul (a y) (v.grad y)))) ≤
            C * (2 * t) ^ (-(3 / 2) : ℝ) *
              upperEllipticity t (.finite 2) R x l a ^ (1 / 2 : ℝ) *
              (Real.sqrt (volumeAverage (rotCube R x l) fun y ↦ vecNormSq (h.grad y)) +
              (3 : ℝ) ^ (2 * t * l) * (fracSeminorm (2 * t) (rotCube R x l) h.grad).toReal) := by
  obtain ⟨C, hC, H⟩ := exists_energy_forced_rotCube d
  refine ⟨C, hC, fun R hR x l a ha t ht ht2 h hfin w v hv hsol ↦ ?_⟩
  have h2t : 0 < 2 * t := by linarith
  have hfr0 := fracSeminorm_zero (2 * t) (rotCube R x l)
  have hUp := (ellipticity_facts hR ha ht).2.2.2.2.1
  have h1 := (H R hR x l a ha (2 * t) h2t (by linarith) 0 MemLp.zero
    (hfr0 ▸ ENNReal.zero_ne_top)).1 v h hsol hfin
    ⟨w, .of_forall fun y ↦ by simp only [hv, H1Function.add_toFun, add_sub_cancel_right]⟩
  rw [hfr0, ENNReal.toReal_zero, mul_zero, mul_zero, zero_add, show 2 * t / 2 = t by ring] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (vecNorm_average_le hR x l h.grad_memVectorL2) _) (by positivity))

/-- The `L²` norm of `v - h` in terms of the energy of `v`. -/
private theorem exists_extension_l2 (d : ℕ) [NeZero d] :
    ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ t : ℝ, 0 < t → t < 1 / 2 → ∀ h : H1Function (rotCube R x l),
        ∀ w : H10Function (rotCube R x l), ∀ v : H1Function (rotCube R x l),
          v = w.toH1Function + h → IsDivFormWeakSolutionOn a (rotCube R x l) v 0 →
          (3 : ℝ) ^ (-l) * normalizedL2On (rotCube R x l) w.toH1Function.toFun ≤
            C₃ * Real.sqrt ((1 - (3 : ℝ) ^ (-(1 - 2 * t)))⁻¹) *
              (2 * (C₂ * (2 * t) ^ (-(3 / 2) : ℝ) *
                lowerEllipticity t (.finite 2) R x l a ^ (-(1 / 2) : ℝ) *
                Real.sqrt (volumeAverage (rotCube R x l)
                  (fun y ↦ vecDot (v.grad y) (matVecMul (a y) (v.grad y)))) +
                Real.sqrt ((1 - (3 : ℝ) ^ (-(2 * (2 * t))))⁻¹) *
                  Real.sqrt (volumeAverage (rotCube R x l) fun y ↦ vecNormSq (h.grad y)))) := by
  obtain ⟨C₂, hC₂, H₂⟩ := exists_coarsePoincare_forced_rotCube d
  obtain ⟨C₃, hC₃, H₃⟩ := exists_l2_le_besovNegSeminorm_rotCube_of_lt_one d
  refine ⟨C₂, C₃, hC₂, hC₃, fun R hR x l a ha t ht ht2 h w v hv hsol ↦ ?_⟩
  have h2t : 0 < 2 * t := by linarith
  have h2t1 : 2 * t < 1 := by linarith
  have hfr0 := fracSeminorm_zero (2 * t) (rotCube R x l)
  have hLo := (ellipticity_facts hR ha ht).2.2.2.2.2
  have hvb := (H₂ R hR x l a ha (2 * t) h2t h2t1 0 MemLp.zero (hfr0 ▸ ENNReal.zero_ne_top) v
    hsol).1
  rw [hfr0, ENNReal.toReal_zero, mul_zero, mul_zero, add_zero, show 2 * t / 2 = t by ring] at hvb
  have hh := besovNegSeminorm_le_average hR h2t x l h.grad_memVectorL2
  have hgrad : (fun y ↦ v.grad y - h.grad y) = w.toH1Function.grad :=
    funext fun y ↦ by rw [hv, H1Function.add_grad]; exact add_sub_cancel_right _ _
  have h3 := H₃ R hR x l (2 * t) h2t h2t1 w
  set A := C₂ * (2 * t) ^ (-(3 / 2) : ℝ) *
    lowerEllipticity t (.finite 2) R x l a ^ (-(1 / 2) : ℝ) * Real.sqrt _ with hA
  set B := Real.sqrt ((1 - (3 : ℝ) ^ (-(2 * (2 * t))))⁻¹) * Real.sqrt _ with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  clear_value A B
  have hw := besovNegSeminorm_sub_le hR v.grad_memVectorL2 h.grad_memVectorL2 hA0 hB0 hvb hh
  rw [hgrad] at hw
  exact le_of_ofReal_le_mul (by positivity) (by positivity) (Real.rpow_nonneg three_pos.le _)
    (by rw [← Real.rpow_add three_pos, neg_add_cancel, Real.rpow_zero]) h3 hw

private theorem sqrt_factors {t : ℝ} (ht : 0 < t) (ht2 : t < 1 / 2) :
    Real.sqrt ((1 - (3 : ℝ) ^ (-(1 - 2 * t)))⁻¹) ≤ 2 * Real.sqrt (1 - 2 * t)⁻¹ ∧
    Real.sqrt ((1 - (3 : ℝ) ^ (-(2 * (2 * t))))⁻¹) ≤ (t ^ (-(3 / 2) : ℝ)) ^ 2 ∧
    (2 * t) ^ (-(3 / 2) : ℝ) ≤ t ^ (-(3 / 2) : ℝ) ∧ 1 ≤ t ^ (-(3 / 2) : ℝ) ∧
    1 ≤ Real.sqrt (1 - 2 * t)⁻¹ := by
  have h1t : 0 < 1 - 2 * t := by linarith
  have h1 : 0 ≤ (1 - 2 * t)⁻¹ := inv_nonneg.2 h1t.le
  refine ⟨?_, ?_, Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num),
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht (by linarith) (by norm_num),
    Real.one_le_sqrt.2 ((one_le_inv₀ h1t).2 (by linarith))⟩
  · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt h1]
    linarith [inv_one_sub_rpow_le h1t (by linarith)]
  · rw [Real.sqrt_le_left (by positivity), ← pow_mul, ← Real.rpow_mul_natCast ht.le]
    have h2 : (1 - (3 : ℝ) ^ (-(2 * (2 * t))))⁻¹ ≤ (1 - (3 : ℝ) ^ (-(2 * t)))⁻¹ := by
      have h3 : (3 : ℝ) ^ (-(2 * (2 * t))) ≤ (3 : ℝ) ^ (-(2 * t)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h4 : (3 : ℝ) ^ (-(2 * t)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      exact inv_anti₀ (by linarith) (by linarith)
    refine (h2.trans (inv_one_sub_rpow_le (by linarith) (by linarith))).trans ?_
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge ht (by linarith) (by norm_num)

/-- For `h ∈ H^{1+2t}(Q)` of mean zero, `Q = R(x + □_l)`, the solution `v = w + h` of
`-∇·a∇v = 0`, `v = h` on `∂Q`, with the bounds of its energy and of its `L²` norm. -/
theorem exists_dirichletExtension_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ t : ℝ, 0 < t → t < 1 / 2 → ∀ h : H1Function (rotCube R x l),
        volumeAverage (rotCube R x l) h.toFun = 0 →
        fracSeminorm (2 * t) (rotCube R x l) h.grad ≠ ∞ →
        ∃ w : H10Function (rotCube R x l),
          IsDivFormWeakSolutionOn a (rotCube R x l) (w.toH1Function + h) 0 ∧
          volumeAverage (rotCube R x l) (fun y ↦ vecDot ((w.toH1Function + h).grad y)
              (matVecMul (a y) ((w.toH1Function + h).grad y))) ≤
            C * t ^ (-3 : ℝ) * upperEllipticity t (.finite 1) R x l a *
              ((3 : ℝ) ^ (2 * t * l) * fracFullNorm (2 * t) l (rotCube R x l) h.grad) ^ 2 ∧
          lowerEllipticity t (.finite 1) R x l a * (3 : ℝ) ^ (-2 * (l : ℝ)) *
              volumeAverage (rotCube R x l) (fun y ↦ (w.toH1Function + h).toFun y ^ 2) ≤
            C * (1 - 2 * t)⁻¹ * t ^ (-6 : ℝ) * upperEllipticity t (.finite 1) R x l a *
              ((3 : ℝ) ^ (2 * t * l) * fracFullNorm (2 * t) l (rotCube R x l) h.grad) ^ 2 := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_extension_energy d
  obtain ⟨C₂, C₃, hC₂, hC₃, H₂⟩ := exists_extension_l2 d
  obtain ⟨C₄, hC₄, H₄⟩ := exists_poincare_mean_zero d
  refine ⟨4 * C₁ ^ 2 + (16 * C₁ * C₂ * C₃ + 4 * C₃ + C₄) ^ 2, by positivity,
    fun R hR x l a ha t ht ht2 h hmean hfin ↦ ?_⟩
  obtain ⟨w, hsol⟩ := exists_extension hR x l ha h
  refine ⟨w, hsol, ?_⟩
  have h1 := H₁ R hR x l a ha t ht ht2 h hfin w _ rfl hsol
  have h2 := H₂ R hR x l a ha t ht ht2 h w _ rfl hsol
  have h3 := H₄ R hR x l h hmean
  obtain ⟨hlam, hle, hUp, hLo, hUp0, hLo0⟩ := ellipticity_facts hR ha ht
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := sqrt_factors ht ht2
  have hZ : (3 : ℝ) ^ (-l) * normalizedL2On (rotCube R x l) (w.toH1Function + h).toFun ≤
      (3 : ℝ) ^ (-l) * normalizedL2On (rotCube R x l) w.toH1Function.toFun +
        (3 : ℝ) ^ (-l) * normalizedL2On (rotCube R x l) h.toFun := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact normalizedL2On_add_le w.toH1Function.memL2 h.memL2
  have hH : (3 : ℝ) ^ (2 * t * l) * fracFullNorm (2 * t) l (rotCube R x l) h.grad =
      Real.sqrt (volumeAverage (rotCube R x l) fun y ↦ vecNormSq (h.grad y)) +
        (3 : ℝ) ^ (2 * t * l) * (fracSeminorm (2 * t) (rotCube R x l) h.grad).toReal := by
    rw [fracFullNorm, mul_add, ← mul_assoc, ← Real.rpow_add three_pos, add_neg_cancel,
      Real.rpow_zero, one_mul]
  have hZ2 : ((3 : ℝ) ^ (-l) *
      normalizedL2On (rotCube R x l) (w.toH1Function + h).toFun) ^ 2 =
        (3 : ℝ) ^ (-2 * (l : ℝ)) *
          volumeAverage (rotCube R x l) (fun y ↦ (w.toH1Function + h).toFun y ^ 2) := by
    rw [mul_pow, normalizedL2On_sq, ← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le]
    congr 2
    push_cast
    ring
  have hN0 := Real.sqrt_nonneg (volumeAverage (rotCube R x l) fun y ↦ vecNormSq (h.grad y))
  have hG0 : 0 ≤ (3 : ℝ) ^ (2 * t * l) *
      (fracSeminorm (2 * t) (rotCube R x l) h.grad).toReal := by positivity
  have he2 : t ^ (-3 : ℝ) = (t ^ (-(3 / 2) : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast ht.le]; norm_num
  have he4 : t ^ (-6 : ℝ) = ((t ^ (-(3 / 2) : ℝ)) ^ 2) ^ 2 := by
    rw [← pow_mul, ← Real.rpow_mul_natCast ht.le]; norm_num
  have hκ2 : (1 - 2 * t)⁻¹ = Real.sqrt (1 - 2 * t)⁻¹ ^ 2 :=
    (Real.sq_sqrt (inv_nonneg.2 (by linarith))).symm
  rw [mul_assoc (lowerEllipticity _ _ _ _ _ _), ← hZ2, hH, he2, he4, hκ2]
  exact extension_final hC₁.le hC₂.le hC₃.le hC₄.le hlam hle hUp hLo (Real.rpow_nonneg hUp0 _)
    (Real.rpow_nonneg hLo0 _) hf1 hf2 (by positivity) hf3 hf4 hf5 (by positivity) hN0 hG0
    (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)) h1 h2 h3 hZ

end AnomalousScaling
