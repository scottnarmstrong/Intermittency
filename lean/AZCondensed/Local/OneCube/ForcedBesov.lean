module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.PDE.Harmonic
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import AZCondensed.Local.OneCube.AverageFlux
import AZCondensed.Local.OneCube.HarmonicFlux
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice

/-! # The negative Besov flux of a forced solution -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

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
/-- Equation (3.50). The scaled negative Besov norm squared of the forced flux is controlled by the
gradient energy and the contribution of the mixed forcing norm. -/
theorem exists_forced_flux_besov_le_of_inputs :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (n c : ℤ) (hc : c ≤ n)
      (a : CoeffField d) (ν : ℝ), 0 < ν →
      IsUniformlyElliptic (cube z n) a →
      (∀ᵐ x ∂volume.restrict (cube z n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u : H1Function (cube z n)) (g : Vec d → Vec d),
        MemVectorL2 (cube z n) g → fracSeminorm (1 / 4) (cube z n) g ≠ ∞ →
        volumeAverageVec (cube z n) g = 0 →
        IsDivFormWeakSolutionOn a (cube z n) u g →
        let B := partitionErrorMax z n c hc a 1
        ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 2)) *
          besovNegNorm (1 / 4) z n (fun x ↦ matVecMul (a x - 1) (u.grad x)) ^ (2 : ℕ) ≤
          ENNReal.ofReal (C * homogenizationError z n (1 / 16) a 1 ^ 2 *
            ν * vectorNormalizedL2On (cube z n) u.grad ^ 2 +
            C * B ^ 2 * (1+B) ^ 2 * (fracFullNorm c (cube z n) g).toReal ^ 2) := by
  obtain ⟨C, hC, hflux⟩ := exists_average_squared_forced_flux_le_of_inputs (d := d)
    e_J_var e_app_error e_full_pair e_atom_partition e_local_inherit
  let k := 1 - (3 : ℝ) ^ (-(1 / 8 : ℝ))
  let r := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have hk : 0 < k := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let D := C * (k⁻¹ + (1 - r)⁻¹)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro z n c hc a ν hν ha hs u g hg hgf hmean hu B
  let Q := originCube d n
  let U := cube z n
  let F := fun x ↦ matVecMul (a x - 1) (u.grad x)
  let E := homogenizationError z n (1 / 16) a 1
  let X := ν * vectorNormalizedL2On U u.grad ^ 2
  let Y := B ^ 2 * (1+B) ^ 2 * (fracFullNorm c U g).toReal ^ 2
  let J := fun j : ℕ ↦ ⨆ i : cellIndex d (n - (j : ℤ)) n,
    homogenizationAtom (cube (z + triadicLatticePoint (n - (j : ℤ)) i.1) (n - (j : ℤ))) a 1
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hJ (j : ℕ) : 0 ≤ J j := by
    apply Real.sSup_nonneg
    rintro r ⟨i, rfl⟩
    apply Real.sSup_nonneg
    rintro s ⟨b, _, e, _, rfl⟩
    exact responseJ_nonneg _ _ _ _
  have hs' : ∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    rw [symmPart_eq_smul_add_transpose, hx, smul_smul]
    congr 1
    ring
  have hweights : HasSum (fun j : ℕ ↦ k * ((3 : ℝ) ^ (-(j : ℝ) / 8) * J j)) (E ^ 2) := by
    have h := e_app_error z n a ha ν 1 (1 / 16) hν one_pos (by norm_num) hs'
    convert h using 2
    have hpoint (l : ℤ) (i : Fin d → ℤ) :
        triadicLatticePoint l i = (3 : ℝ)^l • (fun j ↦ (i j : ℝ)) := rfl
    dsimp only [k, J]
    simp_rw [hpoint]
    ring_nf
  have hdepth (j : ℕ) :
      (3 : ℝ) ^ (-(j : ℝ) / 2) *
          cubeBesovNegativeVectorDepthAverage Q (fun x ↦ F (x + z)) j ≤
        C * X * ((3 : ℝ) ^ (-(j : ℝ) / 8) * J j) + C * Y * r ^ j := by
    let l := n - (j : ℤ)
    have hl : l ≤ n := by dsimp [l]; omega
    have hj : (n - l).toNat = j := by dsimp [l]; omega
    have h := hflux z n c l hc hl a ν hν ha hs u g hg hgf hmean hu
    dsimp only at h
    rw [hj] at h
    have heq : cubeBesovNegativeVectorDepthAverage Q (fun x ↦ F (x + z)) j =
        descendantsAverage Q j (fun R ↦
          vecNormSq (volumeAverageVec (cube (triadicCubeShift R + z) l) F)) := by
      unfold cubeBesovNegativeVectorDepthAverage descendantsAverage
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      congr 1
      ext i
      change cubeAverage R (fun x ↦ F (x + z) i) =
        volumeAverage (cube (triadicCubeShift R + z) l) (fun x ↦ F x i)
      rw [translated_cubeAverage_eq z R (fun x ↦ F x i)]
      have hscale : R ∈ descendantsAtScale Q l := by
        rw [descendantsAtScale_eq_descendantsAtDepth Q hl]
        change R ∈ descendantsAtDepth Q (n - l).toNat
        rwa [hj]
      have hs := scale_eq_of_mem_descendantsAtScale_originCube hl hscale
      rw [hs]
    change _ ≤ C * ν * J j * vectorNormalizedL2On U u.grad ^ 2 +
      C * (3 : ℝ) ^ ((max (c-l) 0 : ℤ) / (4 : ℝ)) * B ^ 2 * (1+B) ^ 2 *
        (fracFullNorm c U g).toReal ^ 2 at h
    rw [heq]
    have h₁ : (3 : ℝ) ^ (-(j : ℝ) / 2) ≤ (3 : ℝ) ^ (-(j : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) j])
    have h₂ : (3 : ℝ) ^ (-(j : ℝ) / 2) * (3 : ℝ) ^ ((max (c-l) 0 : ℤ) / (4 : ℝ)) ≤ r ^ j := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), show r = _ from rfl,
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      have hb : (max (c-l) 0 : ℤ) ≤ j := max_le (by dsimp [l]; omega) (by omega)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hbr : ((max (c-l) 0 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hb
        linarith)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (3 : ℝ) ^ (-(j : ℝ) / 2))
    have h₁' := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (mul_nonneg hC.le hX) (hJ j))
    have h₂' := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hC.le hY)
    dsimp only [X, Y] at h₁' h₂' ⊢
    nlinarith only [h', h₁', h₂']
  have hsumR := summable_geometric_of_lt_one hr₀ hr₁
  have hjS :
      (∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ) / 8) * J j)) =
        ENNReal.ofReal (k⁻¹ * E ^ 2) := by
    have h := hweights.mul_left k⁻¹
    have he (j : ℕ) : k⁻¹ * (k * ((3 : ℝ) ^ (-(j : ℝ) / 8) * J j)) =
        (3 : ℝ) ^ (-(j : ℝ) / 8) * J j := by
      rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
    simp_rw [he] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (by positivity) (hJ j)) h.summable,
      h.tsum_eq]
  have hrS : (∑' j : ℕ, ENNReal.ofReal (r ^ j)) = ENNReal.ofReal ((1-r)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg hr₀ _) hsumR,
      tsum_geometric_of_lt_one hr₀ hr₁]
  change ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 2)) * besovNegNorm (1 / 4) z n F ^ 2 ≤ _
  rw [scaled_besovNegNorm_sq]
  calc
    _ ≤ ∑' j : ℕ, (ENNReal.ofReal (C * X * ((3 : ℝ) ^ (-(j : ℝ) / 8) * J j)) +
          ENNReal.ofReal (C * Y * r ^ j)) := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg hC.le hX) (mul_nonneg (by positivity) (hJ j))) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hdepth j)
    _ = ENNReal.ofReal (C * X) * ENNReal.ofReal (k⁻¹ * E ^ 2) +
        ENNReal.ofReal (C * Y) * ENNReal.ofReal ((1-r)⁻¹) := by
      rw [ENNReal.tsum_add]
      simp_rw [ENNReal.ofReal_mul (mul_nonneg hC.le hX), ENNReal.ofReal_mul (mul_nonneg hC.le hY)]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hjS, hrS]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hC.le hX), ← ENNReal.ofReal_mul (mul_nonneg hC.le hY),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change C * X * (k⁻¹ * E ^ 2) + C * Y * (1-r)⁻¹ ≤
        D * E ^ 2 * ν * vectorNormalizedL2On U u.grad ^ 2 +
          D * B ^ 2 * (1+B) ^ 2 * (fracFullNorm c U g).toReal ^ 2
      have h₁ := mul_nonneg (by positivity : 0 ≤ C * (1-r)⁻¹) (mul_nonneg (sq_nonneg E) hX)
      have h₂ := mul_nonneg (by positivity : 0 ≤ C * k⁻¹) hY
      dsimp only [D, X, Y] at *
      nlinarith only [h₁, h₂]

end AZCondensed.Local.OneCube
