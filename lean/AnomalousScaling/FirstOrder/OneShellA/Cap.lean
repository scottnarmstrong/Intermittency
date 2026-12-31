module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# The cap

The deterministic bound `(e.fo.cap)` of `sections/13-first-order.tex` on the slope of `u - v`,
valid without a good event: it is exponential in the number `m - L'` of scales and polynomial in
the errors of the two domains. It gives the integrability of the slopes and controls them off the
good event.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg matrixOperatorNorm)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `∇ℓ(ℓ_ξ, U) = ξ`. -/
theorem osa_affineSlope_vecDot {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (ξ : Vec d)
    (hℓ : MemLp (fun y ↦ vecDot ξ y) 2 (volume.restrict U)) :
    affineSlope U hU (hℓ.toLp _) = ξ := by
  refine ((eq_affineSlope_iff U hU _ ξ).2 ⟨0, ?_⟩).symm
  have h0 : affineDistOn U (hℓ.toLp _) 0 ξ = 0 := by
    have h : ∫ y in U, ((hℓ.toLp _ : Vec d → ℝ) y - affineEval 0 ξ y) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae (hℓ.coeFn_toLp.mono fun y hy ↦ ?_)
      simp [hy, affineEval]
    unfold affineDistOn normalizedL2On volumeAverage
    rw [h, mul_zero, Real.sqrt_zero]
  refine le_antisymm ?_ (affineExcessRaw_le_affineDistOn U _ 0 ξ)
  rw [h0]
  exact le_csInf (affineDistSet_nonempty U _) (by
    rintro _ ⟨p, rfl⟩
    exact normalizedL2On_nonneg _ _)

/-- **`(e.fo.cap)`**: `|∇ℓ(u - v, z' + □_{L'})|` is at most
`C 3^{(1+d/2)(m-L')} ((1+ε(V))² + (1+ε(W))² (1+|T|)) |ξ|`. -/
theorem osa_cap (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L' L m : ℤ), L' ≤ L → L ≤ m → ∀ x z z' : Vec d,
      cube z' L' ⊆ cube z L → cube z L ⊆ cube x m → ∀ ηV ηW : CoeffField d,
      IsUniformlyElliptic (cube x m) ηV → IsUniformlyElliptic (cube z L) ηW →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ y ∂volume.restrict (cube x m), symmPart (ηV y) = ν • (1 : Mat d)) →
      (∀ᵐ y ∂volume.restrict (cube z L), symmPart (ηW y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ (T : Mat d) (ξ : Vec d) (u : H1Function (cube x m))
        (v : H1Function (cube z L)),
      IsDivFormWeakSolutionOn ηV (cube x m) u 0 →
      (∃ w : H10Function (cube x m), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube x m)] fun y ↦ u.toFun y - vecDot ξ y) →
      IsDivFormWeakSolutionOn ηW (cube z L) v 0 →
      (∃ w : H10Function (cube z L), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube z L)]
          fun y ↦ v.toFun y - vecDot (matVecMul (1 + T) ξ) y) →
      ∀ hF : MemLp (fun y ↦ u.toFun y - v.toFun y) 2 (volume.restrict (cube z' L')),
        vecNorm (affineSlope (cube z' L') (AnomalousScaling.TwoLevel.isBox_cube z' L').affineDomain
            (hF.toLp _)) ≤
          C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((m : ℝ) - L')) *
            ((1 + foError (s / 8) σ x m ηV) ^ 2 +
              (1 + foError (s / 8) σ z L ηW) ^ 2 * (1 + matrixOperatorNorm T)) * vecNorm ξ := by
  obtain ⟨Cd, hCd, Hd⟩ := osa_oscillation_affine d hd
  refine ⟨28 * Cd + 1, by positivity, fun L' L m hL hLm x z z' h₁ h₂ ηV ηW hηV hηW ν hν hsV hsW
    σ hσ T ξ u v hu hubc hv hvbc hF ↦ ?_⟩
  have h8 : 0 < s / 8 := by linarith only [hs]
  set P : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((m : ℝ) - L')) with hP
  have hP1 : 1 ≤ P := by
    have : (L' : ℝ) ≤ m := by exact_mod_cast hL.trans hLm
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.2 this))
  -- the oscillation of the difference from the datum, in one domain
  have hone : ∀ (y : Vec d) (l : ℤ) (η : CoeffField d), L' ≤ l → l ≤ m →
      cube z' L' ⊆ cube y l → IsUniformlyElliptic (cube y l) η →
      (∀ᵐ p ∂volume.restrict (cube y l), symmPart (η p) = ν • (1 : Mat d)) →
      ∀ (ζ : Vec d) (w : H1Function (cube y l)), IsDivFormWeakSolutionOn η (cube y l) w 0 →
      (∃ q : H10Function (cube y l), q.toH1Function.toFun
        =ᵐ[volume.restrict (cube y l)] fun p ↦ w.toFun p - vecDot ζ p) →
      ∃ hm : MemLp (fun p ↦ w.toFun p - vecDot ζ p) 2 (volume.restrict (cube z' L')),
        cubeOscillation (cube z' L') L' (fun p ↦ w.toFun p - vecDot ζ p) ≤
          P * (2 * Cd * (1 + foError (s / 8) σ y l η) ^ 2 * vecNorm ζ) := by
    intro y l η hl hlm hsub hη hsymm ζ w hw hbc
    obtain ⟨hmem, hosc⟩ := Hd y l η hη ν hν hsymm σ hσ ζ w hw hbc
    refine ⟨hmem.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
    have hn : l ≤ L' + ((l - L').toNat : ℕ) := by omega
    refine (foGood_oscillation_le hsub hn hmem).trans (mul_le_mul ?_ ?_ ?_ (by positivity))
    · refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h : (((l - L').toNat : ℕ) : ℤ) ≤ m - L' := by omega
      exact_mod_cast h
    · have hen := fo_affine hη hν.le hsymm hσ hs ζ w hw hbc
      have hflat : foError (1 / 16) σ y l η ≤ foError (s / 8) σ y l η :=
        foError_antitone h8 (by linarith only [hs2]) ..
      have he0 : 0 ≤ foError (s / 8) σ y l η := foError_nonneg h8 ..
      have hz : 0 ≤ vecNorm ζ := vecNorm_nonneg ζ
      refine hosc.trans ?_
      generalize foError (s / 8) σ y l η = e at hen hflat he0 ⊢
      have h := mul_le_mul hflat hen (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))) he0
      refine (mul_le_mul_of_nonneg_left h hCd.le).trans ?_
      have h' : 0 ≤ Cd * vecNorm ζ * (2 + 3 * e) :=
        mul_nonneg (mul_nonneg hCd.le hz) (by linarith only [he0])
      linear_combination h'
    · exact mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  obtain ⟨hm1, ho1⟩ := hone x m ηV (hL.trans hLm) le_rfl (h₁.trans h₂) hηV hsV ξ u hu hubc
  obtain ⟨hm2, ho2⟩ := hone z L ηW hL hLm h₁ hηW hsW _ v hv hvbc
  -- `u - v = (u - ℓ_ξ) - (v - ℓ_{(I+T)ξ}) - ℓ_{Tξ}`
  have hbox := (AnomalousScaling.TwoLevel.isBox_cube z' L').affineDomain
  have : IsFiniteMeasure (volume.restrict (cube z' L')) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain z' L').2.2.1
  have hℓ : MemLp (fun y ↦ vecDot (matVecMul T ξ) y) 2 (volume.restrict (cube z' L')) := by
    have hc : Continuous fun y : Vec d ↦ vecDot (matVecMul T ξ) y := by
      unfold vecDot
      fun_prop
    obtain ⟨C, hC⟩ := hbox.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C (ae_restrict_of_ae_restrict_of_subset
      subset_closure (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
  have hsplit : hF.toLp _ = (1 : ℝ) • hm1.toLp _ +
      ((-1 : ℝ) • hm2.toLp _ + (-1 : ℝ) • hℓ.toLp _) := by
    refine Lp.ext ?_
    filter_upwards [hF.coeFn_toLp, hm1.coeFn_toLp, hm2.coeFn_toLp, hℓ.coeFn_toLp,
      Lp.coeFn_add ((1 : ℝ) • hm1.toLp _) ((-1 : ℝ) • hm2.toLp _ + (-1 : ℝ) • hℓ.toLp _),
      Lp.coeFn_add ((-1 : ℝ) • hm2.toLp _) ((-1 : ℝ) • hℓ.toLp _),
      Lp.coeFn_smul (1 : ℝ) (hm1.toLp _), Lp.coeFn_smul (-1 : ℝ) (hm2.toLp _),
      Lp.coeFn_smul (-1 : ℝ) (hℓ.toLp _)] with y h0 h1 h2 h3 h4 h5 h6 h7 h8'
    rw [h0, h4, Pi.add_apply, h5, Pi.add_apply, h6, h7, h8', Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, h1, h2, h3]
    have hd' : vecDot (matVecMul (1 + T) ξ) y = vecDot ξ y + vecDot (matVecMul T ξ) y := by
      have h : matVecMul (1 + T) ξ = ξ + matVecMul T ξ :=
        (Matrix.add_mulVec _ _ _).trans (congrArg (· + _) (Matrix.one_mulVec _))
      rw [h]
      simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hd']
    simp only [smul_eq_mul]
    ring
  have hlin : affineSlope (cube z' L') hbox (hF.toLp _) =
      affineSlope (cube z' L') hbox (hm1.toLp _) -
        affineSlope (cube z' L') hbox (hm2.toLp _) - matVecMul T ξ := by
    set S := (osa_isLinearMap_affineSlope hbox).mk' _ with hS
    change S (hF.toLp _) = S (hm1.toLp _) - S (hm2.toLp _) - matVecMul T ξ
    have hℓS : S (hℓ.toLp _) = matVecMul T ξ := osa_affineSlope_vecDot hbox _ hℓ
    rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, hℓS]
    module
  have htri : ∀ a b : Vec d, vecNorm (a - b) ≤ vecNorm a + vecNorm b := fun a b ↦
    norm_sub_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  have hTξ : vecNorm (matVecMul T ξ) ≤ matrixOperatorNorm T * vecNorm ξ :=
    Book.Ch02.vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm T ξ
  have hdat : vecNorm (matVecMul (1 + T) ξ) ≤ (1 + matrixOperatorNorm T) * vecNorm ξ := by
    have h : matVecMul (1 + T) ξ = ξ + matVecMul T ξ :=
      (Matrix.add_mulVec _ _ _).trans (congrArg (· + _) (Matrix.one_mulVec _))
    rw [h, add_mul, one_mul]
    exact (norm_add_le (WithLp.toLp 2 ξ) (WithLp.toLp 2 (matVecMul T ξ))).trans
      (add_le_add le_rfl hTξ)
  have hs1 := (osa_vecNorm_affineSlope_le z' L' hm1).trans
    (mul_le_mul_of_nonneg_left ho1 (by norm_num))
  have hs2' := (osa_vecNorm_affineSlope_le z' L' hm2).trans
    (mul_le_mul_of_nonneg_left (ho2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdat (by positivity)) (by positivity))) (by norm_num))
  rw [hlin]
  refine (htri _ _).trans ((add_le_add ((htri _ _).trans (add_le_add hs1 hs2')) hTξ).trans ?_)
  have ht0 : 0 ≤ matrixOperatorNorm T := Book.Ch02.matrixOperatorNorm_nonneg T
  have hξ0 : 0 ≤ vecNorm ξ := vecNorm_nonneg ξ
  have heV : 0 ≤ foError (s / 8) σ x m ηV := foError_nonneg h8 ..
  have heW : 0 ≤ foError (s / 8) σ z L ηW := foError_nonneg h8 ..
  have key : ∀ a b t P n : ℝ, 0 ≤ a → 1 ≤ b → 0 ≤ t → 1 ≤ P → 0 ≤ n →
      14 * (P * (2 * Cd * a * n)) + 14 * (P * (2 * Cd * b * ((1 + t) * n))) + t * n ≤
        (28 * Cd + 1) * P * (a + b * (1 + t)) * n := by
    intro a b t P n ha hb ht hP hn
    have h1 : t ≤ P * (b * (1 + t)) := by
      have h : t ≤ b * (1 + t) :=
        (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by linarith) hb)
      exact h.trans (le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) hP)
    have h2 := mul_le_mul_of_nonneg_right h1 hn
    have h3 : 0 ≤ P * a * n := mul_nonneg (mul_nonneg (by linarith) ha) hn
    linear_combination h2 + h3
  exact key _ _ _ _ _ (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right heW)) ht0 hP1 hξ0

end AnomalousScaling.FirstOrder
