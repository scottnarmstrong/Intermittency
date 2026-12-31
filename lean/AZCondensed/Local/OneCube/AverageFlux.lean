module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.PDE.Harmonic
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import AZCondensed.Local.OneCube.SubcubeFlux
import AZCondensed.Local.OneCube.HarmonicFlux
import AZCondensed.Prelim.Fractional.Restriction
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.PDE.DirichletRHS

/-! # Averaging the squared flux defect over a cube partition -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

private theorem ofReal_descendant_average (Q : TriadicCube d) (j : ℕ)
    (F : TriadicCube d → ℝ) (hF : ∀ R ∈ descendantsAtDepth Q j, 0 ≤ F R) :
    ENNReal.ofReal (descendantsAverage Q j F) =
      descendantsENNAverage Q j (fun R ↦ ENNReal.ofReal (F R)) := by
  have hc : (0 : ℝ) < (descendantsAtDepth Q j).card :=
    Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty _ _))
  rw [descendantsAverage, descendantsENNAverage, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg hF]

variable [NeZero d]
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
        (homogenizationError y n t a σ ^ 2))
    (e_full_pair : ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F φ : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F → MemVectorL2 (cube z k) φ →
        fracSeminorm (1 / 4) (cube z k) φ ≠ ∞ →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal |volumeAverage (cube z k) (fun x ↦ vecDot (v.grad x) (φ x))| ≤
          ENNReal.ofReal C * fracFullNorm L (cube z k) (fun x ↦ φ x - volumeAverageVec (cube z k) φ) *
            (descendantsENNAverage (originCube d k) (k - L).toNat (fun R ↦
              (ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
                besovNegNorm (1 / 4) (triadicCubeShift R + z) L F) ^ 2)) ^ (1 / 2 : ℝ))
    (e_atom_partition : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a → ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (I : Type) [Countable I] (P : I → Set (Vec d)),
        (∀ i, ∃ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
          0 < r ∧ P i = matVecMul R.1 '' axisCube x r) →
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
        (⋃ i, P i) =ᵐ[volume] cube z n →
        homogenizationAtom (cube z n) a σ ≤ ∑' i,
          (volume (P i)).toReal / (volume (cube z n)).toReal * homogenizationAtom (P i) a σ)
    (e_local_inherit : ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
      (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
      (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
      (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
      (_hs : 0 < s) (_hst : s ≤ t)
      (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
      let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
      Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
        homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
        homogenizationError y l s a σ ≤
          (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)

include e_J_var e_app_error e_full_pair e_atom_partition e_local_inherit in
/-- Equation (3.49). The mean of the squared subcube fluxes is bounded by the maximum atom times the
parent gradient energy and by the square of the weighted forcing error. -/
theorem exists_average_squared_forced_flux_le_of_inputs :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (n c l : ℤ) (hc : c ≤ n) (_hl : l ≤ n)
      (a : CoeffField d) (ν : ℝ), 0 < ν →
      IsUniformlyElliptic (cube z n) a →
      (∀ᵐ x ∂volume.restrict (cube z n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u : H1Function (cube z n)) (g : Vec d → Vec d),
        MemVectorL2 (cube z n) g → fracSeminorm (1 / 4) (cube z n) g ≠ ∞ →
        volumeAverageVec (cube z n) g = 0 →
        IsDivFormWeakSolutionOn a (cube z n) u g →
        let Q := originCube d n
        let j := (n - l).toNat
        let B := partitionErrorMax z n c hc a 1
        let J := ⨆ i : cellIndex d l n,
          homogenizationAtom (cube (z + triadicLatticePoint l i.1) l) a 1
        descendantsAverage Q j (fun R ↦
          vecNormSq (volumeAverageVec (cube (triadicCubeShift R + z) l)
            (fun x ↦ matVecMul (a x - 1) (u.grad x)))) ≤
            C * ν * J * vectorNormalizedL2On (cube z n) u.grad ^ 2 +
            C * (3 : ℝ) ^ ((max (c-l) 0 : ℤ) / (4 : ℝ)) * B ^ 2 * (1+B) ^ 2 *
              (fracFullNorm c (cube z n) g).toReal ^ 2 := by
  obtain ⟨C, hC, hflux⟩ := exists_subcube_mean_forced_flux_le_of_inputs (d := d)
    e_J_var e_app_error e_full_pair e_atom_partition e_local_inherit
  let D := max 4 (2 * C ^ 2)
  have hD : 0 < D := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  refine ⟨D, hD, ?_⟩
  intro z n c l hc hl a ν hν ha hs u g hg hgf hmean hu Q j B J
  let U := cube z n
  let V := fun R : TriadicCube d ↦ cube (triadicCubeShift R + z) l
  let F := fun R : TriadicCube d ↦ vecNormSq (volumeAverageVec (V R)
    (fun x ↦ matVecMul (a x - 1) (u.grad x)))
  let A := fun x ↦ vecNormSq (u.grad x)
  let N := fun R : TriadicCube d ↦ fracFullNorm (min c l) (V R)
    (fun x ↦ g x - volumeAverageVec (V R) g)
  let N₀ := fracFullNorm c U g
  let T := (3 : ℝ) ^ ((max (c-l) 0 : ℤ) / (8 : ℝ))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hB : 0 ≤ B := by
    have hcard : (cellIndex d c n).ncard ≠ 0 := by rw [ncard_cellIndex hc]; positivity
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hcard
    exact (Real.sqrt_nonneg _).trans (partitionError_ge hc z a 1 i hi)
  have hJ : 0 ≤ J := by
    apply Real.sSup_nonneg
    rintro r ⟨i, rfl⟩
    apply Real.sSup_nonneg
    rintro s ⟨b, _, e, _, rfl⟩
    exact responseJ_nonneg _ _ _ _
  have hcl : descendantsAtScale Q l = descendantsAtDepth Q j :=
    descendantsAtScale_eq_descendantsAtDepth Q hl
  have hscale (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) : R.scale = l :=
    ((mem_descendantsAtScale_originCube_iff hl R).1 (hcl.symm ▸ hR)).1
  have hcell (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) : R.index ∈ cellIndex d l n :=
    ((mem_descendantsAtScale_originCube_iff hl R).1 (hcl.symm ▸ hR)).2
  have hcen (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) :
      triadicCubeShift R + z = z + triadicLatticePoint l R.index := by
    rw [add_comm]
    congr 1
    ext i
    simp [triadicCubeShift, triadicLatticePoint, cubeScaleFactor, hscale R hR, mul_comm]
  have hlocal (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) :
      F R ≤ (4 * ν * J) * cubeAverage R (fun x ↦ A (x + z)) +
        (2 * C ^ 2 * T ^ 2 * B ^ 2 * (1+B) ^ 2) * (N R).toReal ^ 2 := by
    have h := hflux z n c l hc hl R.index (hcell R hR) a ν hν ha hs u g hg hgf hu
    dsimp only at h
    rw [← hcen R hR] at h
    change Real.sqrt (F R) ≤ Real.sqrt (2 * ν * homogenizationAtom (V R) a 1) *
      vectorNormalizedL2On (V R) u.grad + C * T * B * (1+B) * (N R).toReal at h
    have hJr : 0 ≤ homogenizationAtom (V R) a 1 := by
      apply Real.sSup_nonneg
      rintro s ⟨b, _, e, _, rfl⟩
      exact responseJ_nonneg _ _ _ _
    have hcap : homogenizationAtom (V R) a 1 ≤ J := by
      let I := cellIndex d l n
      let : Finite I := (Set.finite_of_ncard_ne_zero
        (by rw [ncard_cellIndex hl]; positivity : I.ncard ≠ 0)).to_subtype
      let fJ : I → ℝ := fun i ↦ homogenizationAtom (cube (z + triadicLatticePoint l i.1) l) a 1
      change homogenizationAtom (cube (triadicCubeShift R + z) l) a 1 ≤ J
      rw [hcen R hR]
      exact le_ciSup (Set.finite_range fJ).bddAbove ⟨R.index, hcell R hR⟩
    have havg : vectorNormalizedL2On (V R) u.grad ^ 2 = cubeAverage R (fun x ↦ A (x + z)) := by
      rw [translated_cubeAverage_eq z R A, hscale R hR, vectorNormalizedL2On, normalizedL2On]
      simp only [euclideanNorm_sq]
      exact Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun x ↦ vecNormSq_nonneg _))
    let X := Real.sqrt (2 * ν * homogenizationAtom (V R) a 1) * vectorNormalizedL2On (V R) u.grad
    let Y := C * T * B * (1+B) * (N R).toReal
    change Real.sqrt (F R) ≤ X + Y at h
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h (2 : ℕ)
    rw [Real.sq_sqrt (vecNormSq_nonneg _)] at hh
    refine hh.trans ((show (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 by
      nlinarith only [sq_nonneg (X-Y)]).trans ?_)
    dsimp only [X, Y]
    rw [mul_pow, Real.sq_sqrt (by positivity), havg]
    have hJcap := mul_le_mul_of_nonneg_right hcap
      (cubeAverage_nonneg_of_nonneg_on (Q := R) (f := fun x ↦ A (x + z))
        (fun x _ ↦ vecNormSq_nonneg (u.grad (x+z))))
    nlinarith only [mul_le_mul_of_nonneg_left hJcap (by positivity : 0 ≤ 4 * ν)]
  have hG : IntegrableOn (fun x ↦ A (x + z)) (cubeSet Q) := by
    have hU : U = translateSet z (openCubeSet Q) := by
      ext x
      simp [U, Q, cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add, sub_eq_neg_add]
    have hA : IntegrableOn A U := integrableOn_vecNormSq_h1Grad u
    rw [hU, IntegrableOn,
      ← (measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)).map_eq] at hA
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact hA.comp_aemeasurable (measurable_add_const z).aemeasurable
  have hpart : (descendantsAverage Q j fun R ↦ cubeAverage R (fun x ↦ A (x + z))) =
      vectorNormalizedL2On U u.grad ^ 2 := by
    rw [← cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn _ _ _ hG,
      translated_cubeAverage_eq z Q A]
    have hz : triadicCubeShift Q = 0 := by ext i; simp [Q, triadicCubeShift, originCube]
    rw [hz, zero_add, vectorNormalizedL2On, normalizedL2On]
    simp only [euclideanNorm_sq]
    exact (Real.sq_sqrt (mul_nonneg (by positivity)
      (integral_nonneg fun x ↦ vecNormSq_nonneg _))).symm
  have hNfinite : N₀ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgf⟩
  have hforce : descendantsAverage Q j (fun R ↦ (N R).toReal ^ 2) ≤ N₀.toReal ^ 2 := by
    have h := fracFullNorm_restriction z n c l hc hl g hg hmean
    have hh : descendantsENNAverage Q j (fun R ↦ N R ^ 2) ^ (1 / 2 : ℝ) ≤ N₀ := by
      refine le_trans (le_of_eq ?_) h
      congr 1
      unfold descendantsENNAverage
      congr 1
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      dsimp [N, V]
      rw [translated_openCubeSet_eq_cube, hscale R hR]
    have hquad := ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_toReal hNfinite,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at hquad
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1
    rw [ofReal_descendant_average Q j _ (fun R _ ↦ sq_nonneg _)]
    refine le_trans ?_ hquad
    unfold descendantsENNAverage
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun R _ ↦ ?_)
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le _
  have hsum := descendantsAverage_le_descendantsAverage Q j hlocal
  unfold descendantsAverage at hsum
  dsimp only at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
    mul_left_comm ((↑(descendantsAtDepth Q j).card : ℝ)⁻¹) (4 * ν * J),
    mul_left_comm ((↑(descendantsAtDepth Q j).card : ℝ)⁻¹) (2 * C ^ 2 * T ^ 2 * B ^ 2 * (1+B) ^ 2)] at hsum
  change descendantsAverage Q j F ≤
    (4 * ν * J) * descendantsAverage Q j (fun R ↦ cubeAverage R (fun x ↦ A (x + z))) +
    (2 * C ^ 2 * T ^ 2 * B ^ 2 * (1+B) ^ 2) *
      descendantsAverage Q j (fun R ↦ (N R).toReal ^ 2) at hsum
  rw [hpart] at hsum
  have hpow : T ^ 2 = (3 : ℝ) ^ ((max (c-l) 0 : ℤ) / (4 : ℝ)) := by
    dsimp [T]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    norm_num
    ring
  refine hsum.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hν.le) hJ)
      (sq_nonneg _)
  · rw [← hpow]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
      hforce (descendantsAverage_nonneg _ _ _ (fun R _ ↦ sq_nonneg _)) (by positivity)

end AZCondensed.Local.OneCube
