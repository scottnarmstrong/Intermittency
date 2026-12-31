module

public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Local.OneCube.Adjoint
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Deterministic.CoarsePoincare.Setup.UniformBounds
import Homogenization.Ambient.BlockMatrix
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity
import Homogenization.PDE.DirichletRHS

/-! # The negative Besov bound for harmonic flux -/

public section

open MeasureTheory Homogenization AZCondensed.DirichletMap
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

theorem translated_openCubeSet_eq_cube (z : Vec d) (R : TriadicCube d) :
    translateSet z (openCubeSet R) = cube (triadicCubeShift R + z) R.scale := by
  rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, cube]
  ext w
  simp only [mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [show w - z - triadicCubeShift R = -(triadicCubeShift R + z) + w by abel]

theorem translated_cubeAverage_eq (z : Vec d) (R : TriadicCube d) (f : Vec d → ℝ) :
    cubeAverage R (fun x ↦ f (x + z)) = volumeAverage (cube (triadicCubeShift R + z) R.scale) f := by
  rw [← translated_openCubeSet_eq_cube, Homogenization.Book.Ch01.volumeAverage_translateSet_eq_comp_addRight,
    ← volumeAverage_cubeSet_eq_cubeAverage]
  unfold volumeAverage
  rw [volume_openCubeSet_eq_volume_cubeSet, setIntegral_cubeSet_eq_setIntegral_openCubeSet]

/-- The squared negative Besov norm at order minus one quarter, with the
parent-scale weight canceled. -/
theorem scaled_besovNegNorm_sq (z : Vec d) (n : ℤ) (F : Vec d → Vec d) :
    ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 2)) * AZCondensed.Prelim.besovNegNorm (1 / 4) z n F ^ (2 : ℕ) =
      ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ) / 2)) *
        ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage (originCube d n)
          (fun x ↦ F (x + z)) j) := by
  unfold AZCondensed.Prelim.besovNegNorm
  rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    show -(n : ℝ) / 2 + 1 / 4 * (n : ℝ) * (2 : ℕ) = 0 by push_cast; ring,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num
  congr 1
  funext j
  rw [show -(1 / 2 * (j : ℝ)) = -(j : ℝ) / 2 by ring]

/-- Equation (3.40). The flux defect of a harmonic function is bounded in the scaled negative Besov
norm by its gradient energy and the multiscale coefficient error. -/
theorem _root_.AZCondensed.harmonic_flux_besov_bound_of_inputs (d : ℕ) [NeZero d]
    (e_J_var : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (b : CoeffField d), (b = a ∨ b = fun x ↦ matTranspose (a x)) →
      ∀ f : AHarmonicFunction b (cube z n),
      vecNormSq (volumeAverageVec (cube z n) (fun x ↦
        matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
        2 * σ * ν * homogenizationAtom (cube z n) a σ *
          volumeAverage (cube z n) (fun x ↦ vecNormSq (f.toH1.grad x)))
    (e_app_error : ∀ (y : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube y n) a →
      ∀ ν σ t : ℝ, 0 < ν → 0 < σ → 0 < t →
      (∀ᵐ x ∂volume.restrict (cube y n), symmPart (a x) = ν • (1 : Mat d)) →
      HasSum (fun j : ℕ ↦ (1 - (3 : ℝ) ^ (-2 * t)) *
        (3 : ℝ) ^ (-2 * t * (j : ℝ)) *
          ⨆ i : {i // i ∈ cellIndex d (n - (j : ℤ)) n},
            homogenizationAtom
              (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun k ↦ (i.1 k : ℝ))
                (n - (j : ℤ))) a σ)
        (homogenizationError y n t a σ ^ 2)) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (y : Vec d) (n : ℤ) (ν : ℝ), 0 < ν →
    ∀ a b : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    (b = a ∨ b = fun x ↦ matTranspose (a x)) →
    ∀ f : H1Function (cube y n), IsDivFormWeakSolutionOn b (cube y n) f 0 →
    let S := ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ) / 2) *
      ⨆ k : {k // k ∈ cellIndex d (n - (j : ℤ)) n},
        homogenizationAtom
          (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun i ↦ (k.1 i : ℝ)) (n - (j : ℤ))) a 1)
    let B := ENNReal.ofReal (2 * ν * vectorNormalizedL2On (cube y n) f.grad ^ 2) * S
    ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 2)) *
      Prelim.besovNegNorm (1 / 4) y n (fun x ↦ matVecMul (b x - 1) (f.grad x)) ^ (2 : ℕ) ≤ B ∧
    B ≤ ENNReal.ofReal (C * homogenizationError y n (1 / 16) a 1 ^ 2 *
        ν * vectorNormalizedL2On (cube y n) f.grad ^ 2) := by
  let c : ℝ := 1 - (3 : ℝ) ^ (-(1 / 8 : ℝ))
  have hc : 0 < c := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  refine ⟨2 / c, by positivity, ?_⟩
  intro y n ν hν a b ha hs hab f hf S B
  let Q := originCube d n
  let U := cube y n
  let G := fun x ↦ vecNormSq (f.grad x)
  let F := fun x ↦ matVecMul (b x - 1) (f.grad x)
  let A := volumeAverage U G
  let J := fun j : ℕ ↦ ⨆ k : {k // k ∈ cellIndex d (n - (j : ℤ)) n},
    homogenizationAtom
      (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun i ↦ (k.1 i : ℝ)) (n - (j : ℤ))) a 1
  have haSym : ∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    rw [symmPart_eq_smul_add_transpose, hx, smul_smul]
    congr 1
    ring
  have ha' : IsUniformlyElliptic U a := by
    refine ⟨ha, ν, hν, ?_⟩
    filter_upwards [haSym] with x hx ξ
    rw [← vecDot_matVecMul_symmPart, hx, smul_matVecMul,
      show matVecMul (1 : Mat d) ξ = ξ from Matrix.one_mulVec ξ, vecDot_smul_right]
    rfl
  have hb : IsUniformlyElliptic U b := by
    rcases hab with rfl | rfl
    · exact ha'
    · exact isUniformlyElliptic_transpose ha'
  let u : AHarmonicFunction b U := ⟨f, f.isPotentialOn, fun φ ↦ by
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hf φ⟩
  have hU : U = translateSet y (openCubeSet Q) := by
    ext x
    simp [U, Q, cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, sub_eq_neg_add]
  have hGo : IntegrableOn (fun x ↦ G (x + y)) (openCubeSet Q) := by
    have hg : IntegrableOn G U := integrableOn_vecNormSq_h1Grad f
    rw [hU, IntegrableOn,
      ← (measurePreserving_addRight_restrict_translateSet y (openCubeSet Q)).map_eq] at hg
    exact hg.comp_aemeasurable (measurable_add_const y).aemeasurable
  have hG : IntegrableOn (fun x ↦ G (x + y)) (cubeSet Q) := by
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact hGo
  have hn : vectorNormalizedL2On U f.grad ^ 2 = A := by
    rw [vectorNormalizedL2On, normalizedL2On]
    simp only [euclideanNorm_sq]
    exact Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun x ↦ vecNormSq_nonneg _))
  have hA : 0 ≤ A := hn ▸ sq_nonneg _
  have hJ (j : ℕ) : 0 ≤ J j := by
    apply Real.sSup_nonneg
    rintro r ⟨i, rfl⟩
    apply Real.sSup_nonneg
    rintro s ⟨b', _, e, _, rfl⟩
    exact responseJ_nonneg _ _ _ _
  have hdepth (j : ℕ) :
      cubeBesovNegativeVectorDepthAverage Q (fun x ↦ F (x + y)) j ≤
        (2 * ν * A) * J j := by
    let l := n - (j : ℤ)
    have hln : l ≤ n := by dsimp [l]; omega
    have hAt : descendantsAtScale Q l = descendantsAtDepth Q j := by
      rw [descendantsAtScale_eq_descendantsAtDepth Q (show l ≤ Q.scale from hln)]
      congr 1
      change (n - (n - (j : ℤ))).toNat = j
      omega
    have hlocal (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) :
        vecNormSq (cubeAverageVec R (fun x ↦ F (x + y))) ≤
          (2 * ν * J j) * cubeAverage R (fun x ↦ G (x + y)) := by
      have hRs := (mem_descendantsAtScale_originCube_iff hln R).1 (hAt.symm ▸ hR)
      have hidx : R.index ∈ cellIndex d l n := hRs.2
      let z := triadicCubeShift R + y
      let V := cube z l
      have hV : V = translateSet y (openCubeSet R) := by
        rw [translated_openCubeSet_eq_cube, hRs.1]
      have hVU : V ⊆ U := by
        rw [hV, hU]
        rintro x ⟨w, hw, rfl⟩
        exact ⟨w, openCubeSet_subset_of_mem_descendantsAtDepth hR hw, rfl⟩
      have hVo : IsOpen V := (AZCondensed.Model.cube_isDomain z l).1
      have hUo : IsOpen U := (AZCondensed.Model.cube_isDomain y n).1
      have hμ : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hVU le_rfl
      let : IsFiniteMeasure (volumeMeasureOn V) :=
        isFiniteMeasure_restrict.2 (AZCondensed.Model.cube_isDomain z l).2.1.measure_lt_top.ne
      let uR := u.restrictOfMemVectorL2 hUo hVo hVU
        ((memVectorL2_coeff_mul hb f.grad_memVectorL2).mono_measure hμ)
      obtain ⟨lam, hlam, hx⟩ := ha'.2
      have haV : IsUniformlyElliptic V a :=
        ⟨fun i j ↦ (ha i j).mono_measure hμ, lam, hlam, ae_mono hμ hx⟩
      have hvar := e_J_var z l a haV ν 1 hν one_pos (ae_mono hμ haSym) b hab uR
      simp only [one_smul] at hvar
      change vecNormSq (volumeAverageVec V F) ≤
        2 * 1 * ν * homogenizationAtom V a 1 * volumeAverage V G at hvar
      have hvec : cubeAverageVec R (fun x ↦ F (x + y)) = volumeAverageVec V F := by
        ext i
        change cubeAverage R (fun x ↦ F (x + y) i) = volumeAverage V (fun x ↦ F x i)
        rw [translated_cubeAverage_eq y R (fun x ↦ F x i), hRs.1]
      rw [hvec, translated_cubeAverage_eq, hRs.1]
      have hcen : z = y + (3 : ℝ) ^ l • fun i ↦ (R.index i : ℝ) := by
        rw [show z = triadicCubeShift R + y from rfl, add_comm]
        congr 1
        ext i
        simp [triadicCubeShift, cubeScaleFactor, hRs.1, mul_comm]
      have hm : homogenizationAtom V a 1 ≤ J j := by
        let I := {i // i ∈ cellIndex d l n}
        let : Finite I := (Set.finite_of_ncard_ne_zero
          (by rw [AZCondensed.Prelim.ncard_cellIndex hln]; positivity :
            (cellIndex d l n).ncard ≠ 0)).to_subtype
        rw [show V = cube z l from rfl, hcen]
        let fJ : I → ℝ := fun i ↦
          homogenizationAtom (cube (y + (3 : ℝ) ^ l • fun k ↦ (i.1 k : ℝ)) l) a 1
        exact le_ciSup (Set.finite_range fJ).bddAbove (⟨R.index, hidx⟩ : I)
      exact (by simpa only [mul_one] using hvar : _ ≤ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
          (mul_nonneg (by positivity) (integral_nonneg fun x ↦ vecNormSq_nonneg _)))
    have hparent : cubeAverage Q (fun x ↦ G (x + y)) = A := by
      rw [translated_cubeAverage_eq]
      have hz : triadicCubeShift Q = 0 := by
        ext i
        simp [Q, triadicCubeShift, originCube]
      rw [hz, zero_add]
      rfl
    rw [cubeBesovNegativeVectorDepthAverage, show 2 * ν * A * J j = 2 * ν * J j * A by ring,
      ← hparent, cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j _ hG,
      ← descendantsAverage_mul_left]
    exact descendantsAverage_le_descendantsAverage _ _ hlocal
  change ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 2)) *
    AZCondensed.Prelim.besovNegNorm (1 / 4) y n F ^ (2 : ℕ) ≤ B ∧ _
  have hsdef : S = ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ) / 2) * J j) := rfl
  have hbdef : B = ENNReal.ofReal (2 * ν * A) * S := by dsimp only [B]; rw [hn]
  refine ⟨?_, ?_⟩
  · rw [scaled_besovNegNorm_sq, hbdef, hsdef, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro j
    calc
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ) / 2)) *
          ENNReal.ofReal ((2 * ν * A) * J j) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hdepth j))
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ν * A),
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        ac_rfl
  · let h := e_app_error y n a ha' ν 1 (1 / 16) hν one_pos (by norm_num) haSym
    have heq : HasSum (fun j : ℕ ↦ c * ((3 : ℝ) ^ (-((j : ℝ) / 8)) * J j))
        (homogenizationError y n (1 / 16) a 1 ^ 2) := by
      convert h using 2
      dsimp only [c, J]
      ring_nf
    let T := fun j : ℕ ↦ c * ((3 : ℝ) ^ (-((j : ℝ) / 8)) * J j)
    have hT (j : ℕ) : 0 ≤ T j := mul_nonneg hc.le (mul_nonneg (by positivity) (hJ j))
    have hS : ENNReal.ofReal c * S ≤ ENNReal.ofReal (homogenizationError y n (1 / 16) a 1 ^ 2) := by
      rw [hsdef, ← ENNReal.tsum_mul_left, ← heq.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg hT heq.summable]
      apply ENNReal.tsum_le_tsum
      intro j
      rw [← ENNReal.ofReal_mul hc.le]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hJ j)) hc.le
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) j])
    have hS' := mul_le_mul' (le_refl (ENNReal.ofReal c⁻¹)) hS
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)] at hS'
    rw [hbdef, hn]
    apply (mul_le_mul' le_rfl hS').trans_eq
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end AZCondensed.Local.OneCube
