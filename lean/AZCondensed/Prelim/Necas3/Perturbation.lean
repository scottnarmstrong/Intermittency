module

public import AZCondensed.Prelim.Necas3.AtomTransport
public import AZCondensed.Prelim.Necas3.SkewRescale
import AZCondensed.Prelim.Necas3.UnitAtom
import Algsuperdiff.Section24.Sensitivity.Provider.Path.Densities
import Algsuperdiff.Section24.Sensitivity.Provider.Path.PointwiseExpansion
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The subcube and multiscale bounds for smooth skew perturbations. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.Path (perturbCoeffOn_toCoeffField_apply symmPart_add)
open scoped ENNReal

namespace AZCondensed.Necas

variable {d : ℕ}

private theorem skew_add_isUniformlyElliptic {U : Set (Vec d)} {a H : CoeffField d}
    (ha : IsUniformlyElliptic U a)
    (hH : ∀ i j, MemLp (fun x ↦ H x i j) ⊤ (volumeMeasureOn U))
    (hsk : ∀ᵐ x ∂volumeMeasureOn U, symmPart (H x) = 0) :
    IsUniformlyElliptic U (fun x ↦ a x + H x) := by
  obtain ⟨hm, lam, hlam, hco⟩ := ha
  refine ⟨fun i j ↦ (hm i j).add (hH i j), lam, hlam, ?_⟩
  filter_upwards [hsk, hco] with x hx hxa
  intro v
  rw [← vecDot_matVecMul_symmPart, symmPart_add, hx, add_zero, vecDot_matVecMul_symmPart]
  exact hxa v

private theorem skew_scale_factor (m l : ℤ) {J : ℝ} (hl : l ≤ m) (hJ : 0 < J) :
    1 ≤ (3 : ℝ) ^ (((m - l : ℤ) : ℝ) / J) :=
  Real.one_le_rpow (by norm_num) (div_nonneg (by exact_mod_cast sub_nonneg.mpr hl) hJ.le)

private theorem atom_rescaled_polynomial (m l : ℤ) {J t : ℝ} (hl : l ≤ m) (hJ : 0 < J) (ht : 0 ≤ t) :
    let b := (3 : ℝ) ^ (((m - l : ℤ) : ℝ) / J) * t
    b ^ 2 * (1 + b) ^ 4 ≤ (3 : ℝ) ^ (6 * ((m - l : ℤ) : ℝ) / J) * t ^ 2 * (1 + t) ^ 4 := by
  intro b
  let r := (3 : ℝ) ^ (((m - l : ℤ) : ℝ) / J)
  have hr : 1 ≤ r := skew_scale_factor m l hl hJ
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have h : 1 + b ≤ r * (1 + t) := by
    change 1 + r * t ≤ r * (1 + t)
    linarith only [hr]
  calc
    b ^ 2 * (1 + b) ^ 4 ≤ b ^ 2 * (r * (1 + t)) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [b]; positivity) h 4) (sq_nonneg _)
    _ = r ^ 6 * t ^ 2 * (1 + t) ^ 4 := by dsimp [b, r]; ring
    _ = _ := by
      have hp : r ^ 6 = (3 : ℝ) ^ (6 * ((m - l : ℤ) : ℝ) / J) := by
        dsimp only [r]
        rw [← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        ring
      rw [hp]

/-- Equation (3.15) (rescaled atom). The perturbed response atom of a subcube is controlled by its
inherited budget and by the corresponding discounted budget on the parent. -/
theorem exists_rescaled_skew_atom_le_of_inputs [NeZero d] (hDim : 2 ≤ d)
    (hInherit : (z : Vec d) → (m l : ℤ) → (hlm : l ≤ m) →
        (i : Fin d → ℤ) → (hi : i ∈ cellIndex d l m) →
        (a : CoeffField d) → (ha : IsUniformlyElliptic (cube z m) a) →
        (ν σ s t : ℝ) → (hν : 0 < ν) → (hσ : 0 < σ) →
        (hs : 0 < s) → (hst : s ≤ t) →
        (haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
        let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
        Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
          homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
          homogenizationError y l s a σ ≤
            (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (m : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z m) a → ∀ (ν : ℝ), 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (J σ : ℝ), 64 ≤ J → 0 < σ →
      ∀ (H : CoeffField d) (D : Vec d → Vec d →L[ℝ] Mat d)
        (T : Vec d → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)),
        IsSkewW2InfinityOn (cube z m) H D T →
        let t := homogenizationError z m (1 / J) a σ + σ⁻¹ * skewW2ScaleNorm (cube z m) m H D T
        ∀ (l : ℤ), l ≤ m → ∀ i ∈ cellIndex d l m,
          let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
          let b := (3 : ℝ) ^ (((m - l : ℤ) : ℝ) / J) * t
          homogenizationAtom (cube y l) (fun x ↦ a x + H x) σ ≤ C * b ^ 2 * (1 + b) ^ 4 ∧
          C * b ^ 2 * (1 + b) ^ 4 ≤
            C * (3 : ℝ) ^ (6 * ((m - l : ℤ) : ℝ) / J) * t ^ 2 * (1 + t) ^ 4 := by
  obtain ⟨C, hC, hunit⟩ := exists_unit_atom_perturb_le hDim
  refine ⟨C, hC, ?_⟩
  intro z m a ha ν hν hSym J σ hJ hσ H D T hH t l hl i hi y b
  have hJ₀ : 0 < J := by linarith only [hJ]
  have hsub : cube y l ⊆ cube z m := atom_subcube_subset z hl hi
  have hm := Measure.restrict_mono_set volume hsub
  have hs : ∀ᵐ x ∂volumeMeasureOn (cube y l), symmPart (a x) = scalarMatrix ν :=
    ae_restrict_of_ae_restrict_of_subset hsub hSym
  have haP : IsUniformlyElliptic (cube y l) a := by
    obtain ⟨haI, lam, hlam, hco⟩ := ha
    exact ⟨fun i j ↦ (haI i j).mono_measure hm, lam, hlam, ae_restrict_of_ae_restrict_of_subset hsub hco⟩
  have hsk := ae_restrict_of_ae_restrict_of_subset hsub hH.1
  have hSym' : ∀ᵐ x ∂volumeMeasureOn (cube y l), symmPart (a x + H x) = scalarMatrix ν := by
    filter_upwards [hs, hsk] with x hx hy
    rw [symmPart_add, hx, hy, add_zero]
  have haP' := skew_add_isUniformlyElliptic haP (fun i j ↦ (hH.2.1 i j).mono_measure hm) hsk
  obtain ⟨u, hu, _, hEu⟩ := exists_unit_rescaled_coeff y l a haP hν hs
  obtain ⟨u', hu', hJu', _⟩ := exists_unit_rescaled_coeff y l (fun x ↦ a x + H x) haP' hν hSym'
  obtain ⟨h, hf, hD, hV⟩ := exists_unit_rescaled_skew z y m l hl hsub H D T hH
  let uPert := perturbCoeffOn _ u h.toLInfSkewMatrixFieldOn 1
  have heu : u'.toCoeffField =ᵐ[volumeMeasureOn (openCubeSet (originCube d 0))] uPert.toCoeffField := by
    filter_upwards [hu, hu'] with x hx hx'
    rw [hx', show uPert.toCoeffField x = _ from perturbCoeffOn_toCoeffField_apply .., one_smul, hx, hf]
  have hSk : 0 ≤ skewW2ScaleNorm (cube z m) m H D T := by unfold skewW2ScaleNorm; positivity
  have ht : 0 ≤ t := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (inv_nonneg.2 hσ.le) hSk)
  have hbt : t ≤ b := le_mul_of_one_le_left ht (skew_scale_factor m l hl hJ₀)
  have hs₀ : 0 < 1 / J := one_div_pos.mpr hJ₀
  have hs₁ : 1 / J ≤ 1 / 8 := (div_le_iff₀ hJ₀).mpr (by linarith only [hJ])
  have hB := hInherit z m l hl i hi a ha ν σ (1 / J) (1 / 8) hν hσ hs₀ hs₁ hSym
  have hEu' : unitCubeHomogenizationError (1 / 8) .infinity (.finite 2) u (scalarMatrix σ) ≤ b := by
    rw [← hEu _ _ (by norm_num) hσ]
    refine (hB.2.1.trans hB.2.2).trans ?_
    have hEt : homogenizationError z m (1 / J) a σ ≤ t :=
      le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hσ.le) hSk)
    rw [one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_left hEt (by positivity)
  have hSize : σ⁻¹ * skewW2ScaleNorm (cube z m) m H D T ≤ t :=
    le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hDu := (mul_le_mul_of_nonneg_left hD (inv_nonneg.2 hσ.le)).trans (hSize.trans hbt)
  have hVu := (mul_le_mul_of_nonneg_left hV (inv_nonneg.2 hσ.le)).trans (hSize.trans hbt)
  refine ⟨?_, ?_⟩
  · rw [hJu', homogenizationAtom_congr_ae heu]
    exact hunit u h σ b hσ (ht.trans hbt) hEu' hDu hVu
  · have hpoly := mul_le_mul_of_nonneg_left (atom_rescaled_polynomial m l hl hJ₀ ht) hC.le
    change C * (b ^ 2 * (1 + b) ^ 4) ≤ _ at hpoly
    convert hpoly using 1 <;> ring

/-- Equation (3.15). Summation of the subcube bounds gives the faster discounted error estimate for
the perturbed coefficient. -/
theorem exists_homogenizationError_add_skew_le_of_inputs [NeZero d] (hDim : 2 ≤ d)
    (hInherit : (z : Vec d) → (m l : ℤ) → (hlm : l ≤ m) →
        (i : Fin d → ℤ) → (hi : i ∈ cellIndex d l m) →
        (a : CoeffField d) → (ha : IsUniformlyElliptic (cube z m) a) →
        (ν σ s t : ℝ) → (hν : 0 < ν) → (hσ : 0 < σ) →
        (hs : 0 < s) → (hst : s ≤ t) →
        (haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
        let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
        Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
          homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
          homogenizationError y l s a σ ≤
            (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)
    (hError : ∀ (z : Vec d) (m : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube z m) a →
        ∀ ν σ t : ℝ, 0 < ν → 0 < σ → 0 < t →
        (∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
        homogenizationError z m t a σ ^ 2 =
          (1 - (3 : ℝ) ^ (-2 * t)) *
            ∑' n : ℕ, (3 : ℝ) ^ (-2 * t * (n : ℝ)) *
              ⨆ i : {i // i ∈ cellIndex d (m - (n : ℤ)) m},
                homogenizationAtom
                  (cube (z + (3 : ℝ) ^ (m - (n : ℤ)) • fun j ↦ (i.1 j : ℝ)) (m - (n : ℤ))) a σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (m : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z m) a → ∀ (ν : ℝ), 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (J σ : ℝ), 64 ≤ J → 0 < σ →
      ∀ (H : CoeffField d) (D : Vec d → Vec d →L[ℝ] Mat d)
        (T : Vec d → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)),
        IsSkewW2InfinityOn (cube z m) H D T →
        let t := homogenizationError z m (1 / J) a σ + σ⁻¹ * skewW2ScaleNorm (cube z m) m H D T
        homogenizationError z m (1 / 16) (fun x ↦ a x + H x) σ ≤ C * t * (1 + t) ^ 2 := by
  obtain ⟨C, hC, hAtom⟩ := exists_rescaled_skew_atom_le_of_inputs hDim hInherit
  let ρ := (3 : ℝ) ^ (-(1 / 32 : ℝ))
  have hρ₀ : 0 ≤ ρ := by positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let R := (1 - ρ)⁻¹
  have hR : 0 < R := inv_pos.mpr (sub_pos.mpr hρ₁)
  refine ⟨Real.sqrt (C * R), Real.sqrt_pos.2 (mul_pos hC hR), ?_⟩
  intro z m a ha ν hν hsym J σ hJ hσ H D T hH t
  let a' : CoeffField d := fun x ↦ a x + H x
  have ha' := skew_add_isUniformlyElliptic ha hH.2.1 hH.1
  have hsym' : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a' x) = ν • (1 : Mat d) := by
    filter_upwards [hsym, hH.1] with x hx hy
    change symmPart (a x + H x) = _
    rw [symmPart_add, hx, hy, add_zero]
  have ht : 0 ≤ t := by
    have hs : 0 ≤ skewW2ScaleNorm (cube z m) m H D T := by unfold skewW2ScaleNorm; positivity
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (inv_nonneg.2 hσ.le) hs)
  let A (n : ℕ) := ⨆ i : {i // i ∈ cellIndex d (m - (n : ℤ)) m},
    homogenizationAtom (cube (z + (3 : ℝ) ^ (m - (n : ℤ)) • fun j ↦ (i.1 j : ℝ)) (m - (n : ℤ))) a' σ
  have hA₀ (n : ℕ) : 0 ≤ A n := by
    have hn (i : {i // i ∈ cellIndex d (m - (n : ℤ)) m}) :
        0 ≤ homogenizationAtom (cube (z + (3 : ℝ) ^ (m - (n : ℤ)) • fun j ↦ (i.1 j : ℝ)) (m - (n : ℤ))) a' σ :=
      Real.sSup_nonneg (by rintro r ⟨a₀, _, e, _, rfl⟩; exact Homogenization.responseJ_nonneg _ _ _ a₀)
    exact Real.iSup_nonneg hn
  have hA (n : ℕ) : A n ≤ C * (3 : ℝ) ^ (6 * (n : ℝ) / J) * t ^ 2 * (1 + t) ^ 4 := by
    have hi₀ : (0 : Fin d → ℤ) ∈ cellIndex d (m - (n : ℤ)) m := by
      rw [cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff]
      intro i
      simp only [Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul, mul_zero]
      exact ⟨mul_neg_of_neg_of_pos (by norm_num) (by positivity), by positivity⟩
    let _ : Nonempty {i // i ∈ cellIndex d (m - (n : ℤ)) m} := ⟨⟨0, hi₀⟩⟩
    apply ciSup_le
    intro i
    have h := hAtom z m a ha ν hν hsym J σ hJ hσ H D T hH (m - (n : ℤ))
      (by omega) i.1 i.2
    simpa only [sub_sub_cancel, Int.cast_natCast] using h.1.trans h.2
  have hJ₀ : 0 < J := by linarith only [hJ]
  have hgap : (1 / 32 : ℝ) ≤ 1 / 8 - 6 / J := by
    have h : 6 / J ≤ 3 / 32 := (div_le_iff₀ hJ₀).mpr (by linarith only [hJ])
    linarith only [h]
  let S := C * t ^ 2 * (1 + t) ^ 4
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hterm (n : ℕ) : (3 : ℝ) ^ (-(1 / 8 : ℝ) * n) * A n ≤ S * ρ ^ n := by
    calc
      _ ≤ (3 : ℝ) ^ (-(1 / 8 : ℝ) * n) *
          (C * (3 : ℝ) ^ (6 * (n : ℝ) / J) * t ^ 2 * (1 + t) ^ 4) :=
        mul_le_mul_of_nonneg_left (hA n) (by positivity)
      _ = S * (3 : ℝ) ^ (-(1 / 8 - 6 / J) * (n : ℝ)) := by
        have hp : (3 : ℝ) ^ (-(1 / 8 : ℝ) * n) * (3 : ℝ) ^ (6 * (n : ℝ) / J) =
            (3 : ℝ) ^ (-(1 / 8 - 6 / J) * (n : ℝ)) := by rw [← Real.rpow_add three_pos]; congr 1; ring
        dsimp only [S]
        linear_combination C * t ^ 2 * (1 + t) ^ 4 * hp
      _ ≤ _ := by
        dsimp only [ρ]
        rw [← Real.rpow_mul_natCast (by norm_num)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (neg_le_neg hgap) (Nat.cast_nonneg _))) hS
  have hsumUpper := (hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_left S
  have hsumLower := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hA₀ n)) hterm hsumUpper.summable
  have hc : (1 - (3 : ℝ) ^ (-(1 / 8 : ℝ))) ≤ 1 := sub_le_self _ (Real.rpow_nonneg (by norm_num) _)
  have hc₀ : 0 ≤ (1 - (3 : ℝ) ^ (-(1 / 8 : ℝ))) :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).le
  have hsq : homogenizationError z m (1 / 16) a' σ ^ 2 ≤ S * R := by
    rw [hError z m a' ha' ν σ (1 / 16) hν hσ (by norm_num) hsym',
      show -2 * (1 / 16 : ℝ) = -(1 / 8 : ℝ) by norm_num]
    change (1 - (3 : ℝ) ^ (-(1 / 8 : ℝ))) * (∑' n : ℕ, (3 : ℝ) ^ (-(1 / 8 : ℝ) * n) * A n) ≤ _
    exact (mul_le_mul_of_nonneg_left ((hsumLower.tsum_le_tsum hterm hsumUpper.summable).trans_eq
      hsumUpper.tsum_eq) hc₀).trans (mul_le_of_le_one_left (mul_nonneg hS hR.le) hc)
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  calc
    _ ≤ S * R := hsq
    _ = (Real.sqrt (C * R) * t * (1 + t) ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hC.le hR.le)]
      dsimp only [S]
      ring

end AZCondensed.Necas
