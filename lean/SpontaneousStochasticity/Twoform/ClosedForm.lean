module

public import SpontaneousStochasticity.Twoform.FormGraph
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Closedness and quadratic identities for the extended form -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent TopologicalSpace
open ZeroTraceSobolev Interfaces.Twoform
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Opens (Vec d)}

local notation "P" => LoadPair (Q : Set (Vec d))

/-- Lower semicontinuity follows from the supremum of continuous functions
in the real quadratic conjugate. -/
theorem twoform_loadsForm_lowerSemicontinuous
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) :
    LowerSemicontinuous (fun X : P => loadsForm hg j nu lam X) := by
  let K := twoform_streamMultiplier hg j hQ
  let B : P →L[ℝ] P := twoform_energyOperator hQ K nu lam hlam
  have he (X : P) : (loadsForm hg j nu lam X : EReal) = twoLoadConjugate B X :=
    twoform_loadsForm_conjugate hg j hQ nu lam hlam X
  have hc : LowerSemicontinuous (twoLoadConjugate B) := by
    unfold twoLoadConjugate
    apply lowerSemicontinuous_iSup
    intro F
    apply Continuous.lowerSemicontinuous
    apply EReal.continuous_coe_iff.mpr
    exact (continuous_const.mul (continuous_const.inner continuous_id)).sub continuous_const
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  have hset : (fun X : P => loadsForm hg j nu lam X) ⁻¹' Set.Ioi y =
      twoLoadConjugate B ⁻¹' Set.Ioi (y : EReal) := by
    ext X
    change y < loadsForm hg j nu lam X ↔ (y : EReal) < twoLoadConjugate B X
    rw [← he, EReal.coe_ennreal_lt_coe_ennreal_iff]
  rw [hset]
  exact hc.isOpen_preimage _

/-- Homogeneity of the extended form, including zero scaling and infinite energy. -/
theorem twoform_loadsForm_smul
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (a : ℝ) (X : P) :
    loadsForm hg j nu lam (a • X) = ENNReal.ofReal (a ^ 2) * loadsForm hg j nu lam X := by
  let K := twoform_streamMultiplier hg j hQ
  let J := twoform_energyInclusion hQ K nu lam
  by_cases hx : X ∈ Set.range J
  · obtain ⟨Y, rfl⟩ := hx
    change loadsForm hg j nu lam (a • J Y) = ENNReal.ofReal (a ^ 2) * loadsForm hg j nu lam (J Y)
    rw [← map_smul J, twoform_loadsForm_energyInclusion hg j hQ nu lam hlam,
      twoform_loadsForm_energyInclusion hg j hQ nu lam hlam, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
  · by_cases ha : a = 0
    · subst a
      rw [zero_smul, ← map_zero J, twoform_loadsForm_energyInclusion hg j hQ nu lam hlam]
      simp
    · have hax : a • X ∉ Set.range J := by
        rintro ⟨Y, hY⟩
        apply hx
        refine ⟨a⁻¹ • Y, ?_⟩
        rw [map_smul, hY, smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [twoform_loadsForm_off_domain hg j nu lam _ (fun h => hax
          ((twoform_mem_range_energyInclusion_iff hQ K nu lam hlam _).2 h)),
        twoform_loadsForm_off_domain hg j nu lam _ (fun h => hx
          ((twoform_mem_range_energyInclusion_iff hQ K nu lam hlam _).2 h))]
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero ha)).ne']

private theorem twoform_parallelogram_ofReal {A : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] (Y Z : A) :
    ENNReal.ofReal (‖Y + Z‖ ^ 2) + ENNReal.ofReal (‖Y - Z‖ ^ 2) =
      2 * ENNReal.ofReal (‖Y‖ ^ 2) + 2 * ENNReal.ofReal (‖Z‖ ^ 2) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), parallelogram_law_with_norm ℝ,
    mul_add, ENNReal.ofReal_add (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem twoform_parallelogram_on_range
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) :
    let K := twoform_streamMultiplier hg j hQ
    let J := twoform_energyInclusion hQ K nu lam
    let f := fun T : P => loadsForm hg j nu lam T
    ∀ A B : twoform_energySpace hQ K nu lam,
      f (J A + J B) + f (J A - J B) = 2 * f (J A) + 2 * f (J B) := by
  intro K J f A B
  have hf (Z : twoform_energySpace hQ K nu lam) : f (J Z) = ENNReal.ofReal (‖Z‖ ^ 2) :=
    twoform_loadsForm_energyInclusion hg j hQ nu lam hlam Z
  rw [← map_add J, ← map_sub J, hf (A + B), hf (A - B), hf A, hf B]
  exact twoform_parallelogram_ofReal A B

/-- The parallelogram identity holds as an equality of extended energies. -/
theorem twoform_loadsForm_parallelogram
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (X Y : P) :
    loadsForm hg j nu lam (X + Y) + loadsForm hg j nu lam (X - Y) =
      2 * loadsForm hg j nu lam X + 2 * loadsForm hg j nu lam Y := by
  let K := twoform_streamMultiplier hg j hQ
  let J := twoform_energyInclusion hQ K nu lam
  let f := fun T : P => loadsForm hg j nu lam T
  have htop (T : P) (hT : T ∉ Set.range J) : f T = ⊤ :=
    twoform_loadsForm_off_domain hg j nu lam T fun h =>
      hT ((twoform_mem_range_energyInclusion_iff hQ K nu lam hlam T).2 h)
  have hsum (ha : X + Y ∈ Set.range J) (hb : X - Y ∈ Set.range J) :
      X ∈ Set.range J ∧ Y ∈ Set.range J := by
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    constructor
    · refine ⟨(1 / 2 : ℝ) • (A + B), ?_⟩
      rw [map_smul, map_add, hA, hB, show X + Y + (X - Y) = (2 : ℝ) • X by rw [two_smul]; abel,
        smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    · refine ⟨(1 / 2 : ℝ) • (A - B), ?_⟩
      rw [map_smul, map_sub, hA, hB, show X + Y - (X - Y) = (2 : ℝ) • Y by rw [two_smul]; abel,
        smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  change f (X + Y) + f (X - Y) = 2 * f X + 2 * f Y
  by_cases hx : X ∈ Set.range J
  · by_cases hy : Y ∈ Set.range J
    · obtain ⟨A, rfl⟩ := hx
      obtain ⟨B, rfl⟩ := hy
      exact twoform_parallelogram_on_range hg j hQ nu lam hlam A B
    · rw [htop Y hy]
      by_cases ha : X + Y ∈ Set.range J
      · rw [htop _ (fun hb => hy (hsum ha hb).2)]
        simp
      · rw [htop _ ha]
        simp
  · rw [htop X hx]
    by_cases ha : X + Y ∈ Set.range J
    · rw [htop _ (fun hb => hx (hsum ha hb).1)]
      simp
    · rw [htop _ ha]
      simp

end SpontaneousStochasticity.Twoform
