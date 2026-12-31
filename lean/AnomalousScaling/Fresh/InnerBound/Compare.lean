module

public import AnomalousScaling.Prelim.Defs.CoeffFamily
public import Homogenization.Book.Ch02.HomogenizationError
import AnomalousScaling.Prelim.Defs.Error
import Algsuperdiff.Section3.Provider.ErrorComparison.Monotonicity
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitHarmonic
import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryCaccioppoliDatum
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseGrainingP2
import Homogenization.CoarseGraining.BlockResponse.Foundations.BasicIdentities
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds
import Homogenization.HighContrast.Coupled.WeakForm
import Homogenization.Internal.Ch02.Representatives

/-!
# The mean gradient over the inner cube and the homogenization error

AZ proof of Lemma `l.fr.inner` (`06-fresh.tex:228-242`). For `u = ℓ_ξ + w` the solution in `□_l`,
the Dirichlet comparison of ABK26 (2.121) with `-σΔ`, whose solution with the boundary values of
`u` is `ℓ_ξ`, bounds the negative Besov seminorm of `σ∇w` by `σ^{1/2} 𝓔_{1/8,∞,1}` times the
energy norm of `u`. The inner cube `□_{l-2}` is a triadic subcube of `□_l`, so its mean is one of
the averages entering this seminorm. The energy is bounded by testing `J` with a multiple of `u`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.ErrorComparison
  (rpow_half_normalizedBlockResponseMax_le_homogenizationErrorOnCube_infinity_finite)

namespace AnomalousScaling

variable {d : ℕ}

/-- The energy of the solution with slope `ξ`, `|ξ| = 1`: `⨍ ∇u·a∇u ≤ 2σ(1 + 𝔍(U;a,σ))`. -/
private theorem frInner_energy_le [NeZero d] {U : Set (Vec d)} {a : CoeffField d} {lam Lam σ : ℝ}
    [IsFiniteMeasure (volumeMeasureOn U)] (ha : IsEllipticFieldOn lam Lam U a)
    (hUm : MeasurableSet U) (hvol : (volume U).toReal ≠ 0) (hσ : 0 < σ)
    {ξ : Vec d} (hξ : vecNorm ξ = 1) (u : H1Function U) (w : H10Function U)
    (hugrad : ∀ y, u.grad y = ξ + w.toH1Function.grad y)
    (hsol : ∀ φ : H10Function U,
      ∫ y in U, vecDot (matVecMul (a y) (u.grad y)) (φ.toH1Function.grad y) = 0) :
    volumeAverage U (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
      2 * σ * (1 + coarseJ U a σ) := by
  set s : ℝ := Real.sqrt σ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hσ
  have hss : s * s = σ := Real.mul_self_sqrt hσ.le
  have hξ2 : vecDot ξ ξ = 1 := by
    have h := vecNorm_sq_eq_vecNormSq ξ
    rwa [hξ, one_pow, eq_comm] at h
  -- every response with unit loads is bounded, so `𝔍` is a genuine supremum
  have hbd : ∀ b : CoeffField d, IsEllipticFieldOn lam Lam U b → ∀ e : Vec d, vecNorm e = 1 →
      ResponseJ U (s⁻¹ • e) (s • e) b ≤ |lam⁻¹ * (Lam ^ 2 * (s⁻¹) ^ 2 + s ^ 2)| := by
    intro b hb e he
    have hsq : ∀ c : ℝ, vecNormSq (c • e) = c ^ 2 := fun c ↦ by
      have h : vecNormSq (c • e) = c ^ 2 * vecNormSq e := by
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h, ← vecNorm_sq_eq_vecNormSq, he, one_pow, mul_one]
    refine Real.sSup_le ?_ (abs_nonneg _)
    rintro m ⟨v, rfl⟩
    refine volumeAverage_le_of_le_on hUm
      (scalarResponseIntegrand_integrableOn_of_isEllipticFieldOn hb _ _ v) hvol fun y hy ↦ ?_
    refine (scalarResponseIntegrand_le_plainUpperBound_of_isEllipticFieldOn hb _ _ v y hy).trans ?_
    rw [hsq, hsq]
    exact le_abs_self _
  have hbdd : BddAbove (coarseJValueSet U a σ) := by
    refine ⟨|lam⁻¹ * (Lam ^ 2 * (s⁻¹) ^ 2 + s ^ 2)|, ?_⟩
    rintro m ⟨e, he, rfl⟩
    exact max_le (hbd a ha e he) (hbd _ (isEllipticFieldOn_adjointCoeffField ha) e he)
  -- the competitor `v = -σ^{-1/2} u`
  have hsmul : ∀ y, matVecMul (a y) (((-s⁻¹) • u).grad y) =
      (-s⁻¹) • matVecMul (a y) (u.grad y) := fun y ↦ by
    rw [H1Function.smul_grad]
    exact Matrix.mulVec_smul _ _ _
  let v : AHarmonicFunction a U :=
    { toH1 := (-s⁻¹) • u
      isHarmonic := ⟨⟨_, rfl⟩, fun φ ↦ by
        have h : ∀ y, vecDot (matVecMul (a y) (((-s⁻¹) • u).grad y)) (φ.toH1Function.grad y) =
            (-s⁻¹) * vecDot (matVecMul (a y) (u.grad y)) (φ.toH1Function.grad y) := fun y ↦ by
          rw [hsmul]
          exact smul_dotProduct _ _ _
        simp only [h, integral_const_mul, hsol φ, mul_zero]⟩ }
  have hflux : MemVectorL2 U fun y ↦ matVecMul (a y) (u.grad y) :=
    memVectorL2_matVecMul_of_isEllipticFieldOn ha u.grad_memVectorL2
  have hint : ∀ F G : Vec d → Vec d, MemVectorL2 U F → MemVectorL2 U G →
      Integrable (fun y ↦ vecDot (F y) (G y)) (volume.restrict U) := fun F G hF hG ↦
    integrable_finsetSum _ fun i _ ↦ (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)
  have hξL2 : MemVectorL2 U fun _ ↦ ξ := memLp_const ξ
  have hQ := hint _ _ u.grad_memVectorL2 hflux
  have hξflux := hint _ _ hξL2 hflux
  have hξgrad := hint _ _ hξL2 u.grad_memVectorL2
  -- `⨍ ξ·a∇u = ⨍ ∇u·a∇u` by the equation, and `⨍ ξ·∇u = 1`
  have h1 : ∫ y in U, vecDot ξ (matVecMul (a y) (u.grad y)) =
      ∫ y in U, vecDot (u.grad y) (matVecMul (a y) (u.grad y)) := by
    have h : ∀ y, vecDot ξ (matVecMul (a y) (u.grad y)) =
        vecDot (u.grad y) (matVecMul (a y) (u.grad y)) -
          vecDot (matVecMul (a y) (u.grad y)) (w.toH1Function.grad y) := fun y ↦ by
      rw [vecDot_comm (matVecMul _ _)]
      nth_rewrite 2 [hugrad]
      rw [show vecDot (ξ + w.toH1Function.grad y) (matVecMul (a y) (u.grad y)) =
        vecDot ξ (matVecMul (a y) (u.grad y)) +
          vecDot (w.toH1Function.grad y) (matVecMul (a y) (u.grad y)) from add_dotProduct _ _ _,
        add_sub_cancel_right]
    rw [integral_congr_ae (.of_forall h),
      integral_sub hQ (hint _ _ hflux w.toH1Function.grad_memVectorL2), hsol w, sub_zero]
  have h2 : ∫ y in U, vecDot ξ (u.grad y) = (volume U).toReal := by
    have h : ∀ y, vecDot ξ (u.grad y) = 1 + ∑ i, ξ i * w.toH1Function.grad y i := fun y ↦ by
      rw [hugrad, ← hξ2]
      exact dotProduct_add _ _ _
    have hi : ∀ i, Integrable (fun y ↦ ξ i * w.toH1Function.grad y i) (volume.restrict U) :=
      fun i ↦ ((MemLp.eval w.toH1Function.grad_memVectorL2 i).integrable one_le_two).const_mul _
    rw [integral_congr_ae (.of_forall h), integral_add (integrable_const _)
      (integrable_finsetSum _ fun i _ ↦ hi i), integral_finsetSum _ fun i _ ↦ hi i]
    simp only [integral_const_mul, integral_grad_coord_h10_eq_zero, mul_zero,
      Finset.sum_const_zero, add_zero, integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply_univ]
  have hvalue : volumeAverage U (scalarResponseIntegrand U a (s⁻¹ • ξ) (s • ξ) v) =
      volumeAverage U (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) / (2 * σ) - 1 := by
    have h : ∀ y, scalarResponseIntegrand U a (s⁻¹ • ξ) (s • ξ) v y =
        -(2 * σ)⁻¹ * vecDot (u.grad y) (matVecMul (a y) (u.grad y)) +
          σ⁻¹ * vecDot ξ (matVecMul (a y) (u.grad y)) - vecDot ξ (u.grad y) := fun y ↦ by
      have hg : v.toH1.grad y = (-s⁻¹) • u.grad y := rfl
      have hsymm : ∀ z : Vec d, vecDot z (matVecMul (symmPart (a y)) z) =
          vecDot z (matVecMul (a y) z) := fun z ↦ vecDot_matVecMul_symmPart _ _
      have hm : matVecMul (a y) ((-s⁻¹) • u.grad y) = (-s⁻¹) • matVecMul (a y) (u.grad y) :=
        Matrix.mulVec_smul _ _ _
      have hd : ∀ (c e : ℝ) (p q : Vec d), vecDot (c • p) (e • q) = c * e * vecDot p q :=
        fun c e p q ↦ by
        change dotProduct (c • p) (e • q) = c * e * dotProduct p q
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      unfold scalarResponseIntegrand
      rw [hg, hsymm, hm, hd, hd, hd, ← hss]
      field_simp
      ring
    unfold volumeAverage
    rw [integral_congr_ae (.of_forall h),
      integral_sub (by exact (hQ.const_mul _).add (hξflux.const_mul _)) hξgrad,
      integral_add (hQ.const_mul _) (hξflux.const_mul _), integral_const_mul, integral_const_mul,
      h1, h2]
    field_simp
    ring
  have hJ : volumeAverage U (scalarResponseIntegrand U a (s⁻¹ • ξ) (s • ξ) v) ≤
      coarseJ U a σ :=
    (le_responseJ_of_mem_responseJValueSet_of_isEllipticFieldOn ha hvol _ _ ⟨v, rfl⟩).trans
      ((le_max_left _ _).trans (le_csSup hbdd ⟨ξ, hξ, rfl⟩))
  rw [hvalue, sub_le_iff_le_add, div_le_iff₀ (by positivity)] at hJ
  linarith only [hJ]

/-- The mean over the inner cube `□_{l-2}` is controlled by the negative Besov seminorm. -/
private theorem frInner_abs_average_le_besov {l : ℤ} {G : Vec d → Vec d}
    (hG : MemVectorL2 (openCubeSet (originCube d l)) G) (i : Fin d) :
    |volumeAverageVec (openCubeSet (originCube d (l - 2))) G i| ≤
      3 * 3 ^ d * cubeBesovNegativeVectorSeminormTwo (originCube d l) (1 / 2) G := by
  set Q := originCube d l with hQ
  set R := originCube d (l - 2) with hR
  have hmem : R ∈ descendantsAtDepth Q 2 := by
    have h : R ∈ descendantsAtScale Q (l - 2) := by
      rw [Algsuperdiff.Section4.Provider.Annular.mem_descendantsAtScale_originCube_iff
        (by lia : l - 2 ≤ l)]
      refine ⟨rfl, ?_⟩
      change _ ∈ openCubeSet (originCube d l)
      rw [mem_openCubeSet_originCube_iff]
      intro j
      have : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) l
      simp [Algsuperdiff.Section4.Support.triadicLatticePoint, hR, originCube, this]
    rwa [descendantsAtScale_eq_descendantsAtDepth Q (show l - 2 ≤ Q.scale by
      change l - 2 ≤ l; lia), show Int.toNat (Q.scale - (l - 2)) = 2 by
      change Int.toNat (l - (l - 2)) = 2; simp] at h
  have hav : volumeAverageVec (openCubeSet R) G = cubeAverageVec R G := by
    funext j
    change (volume (openCubeSet R)).toReal⁻¹ * ∫ x in openCubeSet R, G x j = _
    rw [cubeAverageVec, cubeAverage, volume_openCubeSet_toReal,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hLp : MemLp G 2 (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact hG.smul_measure ENNReal.ofReal_ne_top
  have hpartial : cubeBesovNegativeVectorPartialSeminormTwo Q (1 / 2) 2 G ≤
      cubeBesovNegativeVectorSeminormTwo Q (1 / 2) G :=
    le_csSup (cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp Q (by norm_num) G hLp)
      (Set.mem_range_self 2)
  have hdepth : cubeBesovNegativeVectorDepthSeminorm Q (1 / 2) G 2 ≤
      cubeBesovNegativeVectorPartialSeminormTwo Q (1 / 2) 2 G := by
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum
      (f := fun j ↦ cubeBesovNegativeVectorDepthSeminorm Q (1 / 2) G j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 (by norm_num : 2 < 2 + 1))
  have hone : |cubeAverageVec R G i| ≤
      3 ^ d * Real.sqrt (cubeBesovNegativeVectorDepthAverage Q G 2) := by
    rw [show (3 : ℝ) ^ d = Real.sqrt ((3 ^ d) ^ 2) from (Real.sqrt_sq (by positivity)).symm,
      ← Real.sqrt_mul (by positivity)]
    refine Real.abs_le_sqrt ?_
    have h1 : cubeAverageVec R G i ^ 2 ≤ vecNormSq (cubeAverageVec R G) := by
      rw [sq]
      exact Finset.single_le_sum (f := fun j ↦ cubeAverageVec R G j * cubeAverageVec R G j)
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    have h2 : vecNormSq (cubeAverageVec R G) ≤
        ∑ S ∈ descendantsAtDepth Q 2, vecNormSq (cubeAverageVec S G) :=
      Finset.single_le_sum (f := fun S ↦ vecNormSq (cubeAverageVec S G))
        (fun _ _ ↦ vecNormSq_nonneg _) hmem
    refine h1.trans (h2.trans_eq ?_)
    change _ = (3 ^ d) ^ 2 * (((descendantsAtDepth Q 2).card : ℝ)⁻¹ *
      ∑ S ∈ descendantsAtDepth Q 2, vecNormSq (cubeAverageVec S G))
    rw [descendantsAtDepth_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      mul_inv_cancel_left₀ (by positivity)]
  have h3 : cubeBesovNegativeVectorDepthSeminorm Q (1 / 2) G 2 =
      3⁻¹ * Real.sqrt (cubeBesovNegativeVectorDepthAverage Q G 2) := by
    unfold cubeBesovNegativeVectorDepthSeminorm
    rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num]
    exact congrArg (· * _) (Real.rpow_neg_one 3)
  rw [hav]
  refine hone.trans ?_
  have h4 := hdepth.trans hpartial
  rw [h3, inv_mul_le_iff₀ three_pos] at h4
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  ring

/-- **The second bound of Lemma `l.fr.inner`** on `□_l`: there is `C(d)` such that if `ℓ_ξ + w`,
`w ∈ H¹₀(□_l)`, `|ξ| = 1`, solves the equation and `𝓔 = 𝓔_{1/16}(□_l; a, σ) ≤ 1`, then every
component of the mean of `∇w` over `□_{l-2}` is at most `C𝓔`. -/
theorem frInner_exists_compare (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℤ) (a : CoeffField d) (F : TriadicCoeffFamily d), IsFamilyOn F l a →
      ∀ σ : ℝ, 0 < σ → ∀ ξ : Vec d, vecNorm ξ = 1 →
      ∀ w : H10Function (openCubeSet (originCube d l)),
        (∀ φ : H10Function (openCubeSet (originCube d l)),
          ∫ y in openCubeSet (originCube d l),
            vecDot (matVecMul (a y) (ξ + w.toH1Function.grad y)) (φ.toH1Function.grad y) = 0) →
        HomogenizationErrorOnCube (originCube d l) (1 / 16) .infinity (.finite 2) F
            (σ • (1 : Mat d)) ≤ 1 →
        ∀ i, |volumeAverageVec (openCubeSet (originCube d (l - 2))) w.toH1Function.grad i| ≤
          C * HomogenizationErrorOnCube (originCube d l) (1 / 16) .infinity (.finite 2) F
            (σ • (1 : Mat d)) := by
  set K : ℝ := (1 / 2 : ℝ)⁻¹ * ((1 / 8 : ℝ)⁻¹) ^ 2 * ((1 / 2 : ℝ) - 1 / 8)⁻¹ *
    (coarseGrainingP2Const d * (1 / 8 : ℝ)⁻¹) with hK
  have hK0 : 0 < K := by
    have := coarseGrainingP2Const_pos d
    rw [hK, show ((1 / 2 : ℝ) - 1 / 8) = 3 / 8 by norm_num]
    positivity
  refine ⟨3 * 3 ^ d * K * 2, by positivity, fun l a F hF σ hσ ξ hξ w hw hE i ↦ ?_⟩
  let Q := originCube d l
  let E := HomogenizationErrorOnCube Q (1 / 16) .infinity (.finite 2) F (σ • (1 : Mat d))
  let c := F.coeffOn Q
  change E ≤ 1 at hE
  change _ ≤ _ * E
  have hca : c.toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] a := hF
  have hJE : coarseJ (openCubeSet Q) c.toCoeffField σ ≤ E ^ 2 ∧ 0 ≤ E := by
    have h : Real.rpow (normalizedBlockResponseMax Q F (σ • (1 : Mat d))) (1 / 2) ≤ E :=
      rpow_half_normalizedBlockResponseMax_le_homogenizationErrorOnCube_infinity_finite
        Q F (σ • (1 : Mat d)) (by norm_num) one_le_two
    rw [normalizedBlockResponseMax_eq_coarseJ F Q hσ] at h
    change coarseJ (openCubeSet Q) c.toCoeffField σ ^ (1 / 2 : ℝ) ≤ E at h
    rw [← Real.sqrt_eq_rpow] at h
    have h0 := coarseJ_nonneg (openCubeSet Q) c.toCoeffField σ
    refine ⟨?_, (Real.sqrt_nonneg _).trans h⟩
    exact (Real.sq_sqrt h0).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  let v : H1Function (openCubeSet Q) := affineH1 l ξ
  let u : H1Function (openCubeSet Q) := v + w.toH1Function
  have hvgrad : ∀ y, v.grad y = ξ := fun y ↦ congrFun (affineH1_grad l ξ) y
  have hugrad : ∀ y, u.grad y = ξ + w.toH1Function.grad y := fun y ↦
    congrArg (· + w.toH1Function.grad y) (hvgrad y)
  have huv : ∀ y, u.grad y - v.grad y = w.toH1Function.grad y := fun y ↦ by
    rw [hugrad, hvgrad, add_sub_cancel_left]
  have : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    isFiniteMeasure_restrict.2 (isBounded_openCubeSet _).measure_lt_top.ne
  -- the energy
  have henergy : Ch03.h1EnergyNormOnCube Q F u ^ 2 ≤ 2 * σ * (1 + E ^ 2) := by
    set b := Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField (cubeDomain Q) c with hb
    have hbc : b =ᵐ[volume.restrict (openCubeSet Q)] c.toCoeffField :=
      Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq (cubeDomain Q) c
    have hell : IsEllipticFieldOn c.lam c.Lam (openCubeSet Q) b :=
      Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_isEllipticFieldOn (cubeDomain Q) c
    have hvol : (volume (openCubeSet Q)).toReal ≠ 0 := by
      rw [volume_openCubeSet_toReal]
      exact (pow_pos (zpow_pos (by norm_num) _) d).ne'
    have h := frInner_energy_le hell (measurableSet_openCubeSet _) hvol hσ hξ u w hugrad
      fun φ ↦ by
        refine Eq.trans (integral_congr_ae ?_) (hw φ)
        filter_upwards [hbc.trans hca] with y hy
        rw [hy, hugrad]
    rw [coarseJ_congr_ae hbc] at h
    have hval : Ch03.localizedCoeffEnergyValue (openCubeSet Q) c u =
        volumeAverage (openCubeSet Q) (fun y ↦ vecDot (u.grad y)
          (matVecMul (b y) (u.grad y))) := by
      unfold Ch03.localizedCoeffEnergyValue Ch03.normalizedSetAverage volumeAverage
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [hbc] with y hy
      rw [vecDot_matVecMul_symmPart, hy]
    have h' : Ch03.localizedCoeffEnergyValue (openCubeSet Q) c u ≤ 2 * σ * (1 + E ^ 2) :=
      hval.trans_le (h.trans (mul_le_mul_of_nonneg_left (by linarith only [hJE.1])
        (by positivity)))
    change Real.sqrt (Ch03.localizedCoeffEnergyValue (openCubeSet Q) c u) ^ 2 ≤ _
    rcases le_total 0 (Ch03.localizedCoeffEnergyValue (openCubeSet Q) c u) with h0 | h0
    · rwa [Real.sq_sqrt h0]
    · rw [Real.sqrt_eq_zero_of_nonpos h0, zero_pow two_ne_zero]
      positivity
  have henergy' : Ch03.h1EnergyNormOnCube Q F u ≤ 2 * Real.sqrt σ := by
    have h0 : 0 ≤ Ch03.h1EnergyNormOnCube Q F u := Real.sqrt_nonneg _
    refine (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 (henergy.trans ?_)
    rw [mul_pow, Real.sq_sqrt hσ.le]
    have : E ^ 2 ≤ 1 := pow_le_one₀ hJE.2 hE
    linarith only [mul_le_mul_of_nonneg_left this hσ.le]
  -- the comparison with `-σΔ`
  let a0 := scalarComparator (d := d) hσ
  have ha0 : a0 = scalarComparator (d := d) hσ := rfl
  have huweak : Ch03.IsForcedEquation Q F u (fun _ ↦ 0) := fun φ ↦ by
    have h0 : ∫ y in openCubeSet Q, vecDot (0 : Vec d) (φ.toH1Function.grad y) = 0 := by
      simp [vecDot]
    refine Eq.trans ?_ h0.symm
    refine Eq.trans (integral_congr_ae ?_) (hw φ)
    change ∀ᵐ y ∂volume.restrict (openCubeSet Q), _
    filter_upwards [hca] with y hy
    change vecDot (matVecMul (c.toCoeffField y) (u.grad y)) _ = _
    rw [hy, hugrad]
  have hvweak : Ch03.IsConstantCoeffForcedEquation Q a0 v (fun _ ↦ 0) := fun φ ↦ by
    have h0 : ∫ y in openCubeSet Q, vecDot (0 : Vec d) (φ.toH1Function.grad y) = 0 := by
      simp [vecDot]
    refine Eq.trans ?_ h0.symm
    have h : ∀ y, vecDot (matVecMul a0.matrix (v.grad y)) (φ.toH1Function.grad y) =
        ∑ j, σ * ξ j * φ.toH1Function.grad y j := fun y ↦ by
      rw [ha0, scalarComparator_matrix, hvgrad, matVecMul_scalarMatrix]
      rfl
    change ∫ y in openCubeSet Q, vecDot (matVecMul a0.matrix (v.grad y))
      (φ.toH1Function.grad y) = 0
    refine (integral_congr_ae (.of_forall h)).trans <| (integral_finsetSum _ fun j _ ↦
      ((MemLp.eval φ.toH1Function.grad_memVectorL2 j).integrable one_le_two).const_mul _).trans <|
      Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (integral_grad_coord_h10_eq_zero φ j)
  let datum : Ch03.CoarseGrainingComparisonDatum Q F a0 (fun _ ↦ 0) :=
    { u := u
      v := v
      uWeakSolution := huweak
      vWeakSolution := hvweak
      zeroTraceDifference := ⟨w, .of_forall fun y ↦
        (add_sub_cancel_left (v.toFun y) (w.toH1Function.toFun y)).symm⟩ }
  have hcmp := coarseGrainingP2_estimate (a0 := a0) (scalarComparator_isPositiveScalarMatrix hσ)
    (s := 1 / 2) (r := 1 / 8) (r₂ := 1 / 8) (j := 0) datum (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (forceBesovRegularity_zero Q (1 / 8))
  have hforce : Ch03.scaleNormalizedPositiveBesovVectorSeminormTwo Q (1 / 8)
      (fun _ ↦ (0 : Vec d)) = 0 := by
    have h : ∀ N, cubeBesovPositiveVectorPartialSeminormTwo Q (1 / 8) N
        (fun _ ↦ (0 : Vec d)) = 0 := fun N ↦ cubeBesovPositiveVectorPartialSeminormTwo_zero ..
    unfold Ch03.scaleNormalizedPositiveBesovVectorSeminormTwo cubeBesovPositiveVectorSeminormTwo
    simp only [h, Set.range_const, csSup_singleton]
  have herr : Ch03.coarseGrainingHomogenizationErrorAtDepth Q F a0 (1 / 8) 0 ≤ E := by
    refine (coarseGrainingHomogenizationErrorAtDepth_le Q F a0 (r := 1 / 8) (t := 1 / 16) 0
      (by norm_num) (by norm_num)).trans_eq ?_
    rw [Nat.cast_zero, mul_zero]
    change (3 : ℝ) ^ (0 : ℝ) * _ = _
    rw [Real.rpow_zero, one_mul]
    rfl
  have hrhs : Ch03.generalCoarseGrainingL2TwoExponentRHS (coarseGrainingP2Const d) Q F a0
      (1 / 2) (1 / 8) (1 / 8) 0 (fun _ ↦ 0) u =
        K * (Real.sqrt σ * Ch03.coarseGrainingHomogenizationErrorAtDepth Q F a0 (1 / 8) 0 *
          Ch03.h1EnergyNormOnCube Q F u) := by
    have hhalf : Ch03.constantCoeffMatrixNormHalf a0 = Real.sqrt σ := by
      rw [ha0, constantCoeffMatrixNormHalf_scalarComparator, Real.sqrt_eq_rpow]
      rfl
    unfold Ch03.generalCoarseGrainingL2TwoExponentRHS
      Ch03.generalCoarseGrainingL2TwoExponentFluxDefectRHS
    rw [hforce, hhalf, hK]
    ring
  have hbesov : cubeBesovNegativeVectorSeminormTwo Q (1 / 2)
      (fun y ↦ σ • w.toH1Function.grad y) ≤ K * (Real.sqrt σ * E * (2 * Real.sqrt σ)) := by
    have hfield : Ch03.homogenizationComparisonConstantGradientField a0 u v =
        fun y ↦ σ • w.toH1Function.grad y := funext fun y ↦ by
      change matVecMul a0.matrix (u.grad y - v.grad y) = _
      rw [ha0, scalarComparator_matrix, matVecMul_scalarMatrix, huv]
    have h := (constantGradientSeminorm_le_comparisonLHS Q F a0 (1 / 2) u v).trans hcmp
    rw [hfield] at h
    refine h.trans (hrhs.trans_le ?_)
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg _)) henergy'
      (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hJE.2)
  have hav := frInner_abs_average_le_besov (G := fun y ↦ σ • w.toH1Function.grad y)
    (l := l) (w.toH1Function.grad_memVectorL2.const_smul σ) i
  have hscale : volumeAverageVec (openCubeSet (originCube d (l - 2)))
        (fun y ↦ σ • w.toH1Function.grad y) i =
      σ * volumeAverageVec (openCubeSet (originCube d (l - 2))) w.toH1Function.grad i := by
    simp only [volumeAverageVec, volumeAverage, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring
  rw [hscale, abs_mul, abs_of_pos hσ] at hav
  refine le_of_mul_le_mul_left (hav.trans ?_) hσ
  refine (mul_le_mul_of_nonneg_left hbesov (by positivity)).trans_eq ?_
  have hss : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
  linear_combination (3 * 3 ^ d * K * E * 2) * hss

end AnomalousScaling
