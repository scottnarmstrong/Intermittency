module

public import SpontaneousStochasticity.Defect.EllipticityTail
import SpontaneousStochasticity.Defect.ExceptionalLp
import SpontaneousStochasticity.Defect.TailPrefactor
import SpontaneousStochasticity.Tiling.Ellipticity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Uniform ellipticity moments above the cutoff -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open CoarseObservables (relativeCoarseEllipticity)
open scoped ENNReal

private theorem finiteCutoff_finsetSupReal_le_sum {I : Type*} (T : Finset I)
    (hT : T.Nonempty) (f : I → ℝ) (hf : ∀ i ∈ T, 0 ≤ f i) :
    finsetSupReal T f ≤ ∑ i ∈ T, f i :=
  finsetSupReal_le T hT (fun _ hi => Finset.single_le_sum (fun j hj => hf j hj) hi)

/-- Step 1. The probability of the bad ellipticity event and the uniform
Lp norms have constants chosen before the field, its cutoff and its cube. -/
theorem finiteCutoff_ellipticity_control {d : ℕ} [NeZero d] {A₀ ι : ℝ}
    (hA : 1 ≤ A₀) (hι : 1 ≤ ι) :
    ∃ M C c : ℝ, 0 < M ∧ 0 < C ∧ 0 < c ∧
      ∃ Cₚ : ℝ → ℝ, (∀ p, 1 ≤ p → 0 < Cₚ p) ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
      {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
      (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (ν : {v : ℝ // 0 < v}) (s₀ : {v : ℝ // 0 < v})
      (_hm : ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
          (finiteRangeCoeffFamily hκ ν ω) (1 / 64) s₀) (ENNReal.ofReal p) P.toMeasure ≤
            ENNReal.ofReal (A₀ * p ^ ι))
      (Q : TriadicCube d) (n : ℕ), Q.scale - (n : ℤ) = r →
      let Z := fun ω => relativeCoarseEllipticity Q (finiteRangeCoeffFamily hκ ν ω) (1 / 48) s₀
      P.toMeasure.real {ω | M < Z ω} ≤ C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ))) ∧
        ∀ p : ℝ, 1 ≤ p → eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cₚ p) := by
  obtain ⟨M, C, c, hM, hC, hc, htail⟩ := finiteCutoff_ellipticity_tail (d := d) hA hι
  obtain ⟨L, hL, htile⟩ := Tiling.tiling_part_iii (s := 1 / 48) (s' := 1 / 64)
    (by norm_num) (by norm_num) (by norm_num)
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hab (p : ℝ) (hp : 1 ≤ p) :=
    finiteCutoff_absorb_geometric_prefactor hd hc (div_pos hc (by linarith : 0 < 2 * p))
  choose B hB hAbs using hab
  classical
  let G (p : ℝ) := 2 * L * (A₀ * (2 * p) ^ ι)
  let Cₚ (p : ℝ) := if hp : 1 ≤ p then M + G p * C ^ (1 / (2 * p)) * B p hp else M
  refine ⟨M, C, c, hM, hC, hc, Cₚ, ?_, ?_⟩
  · intro p hp
    have hg : 0 ≤ G p := by
      exact mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans hA)
        (Real.rpow_nonneg (by linarith) _))
    simpa only [Cₚ, dite_eq_left hp] using
      add_pos_of_pos_of_nonneg hM (mul_nonneg (mul_nonneg hg (Real.rpow_nonneg hC.le _)) (hB p hp).le)
  intro γ cstar P hP κ r hκ ν s₀ hm Q n hr Z
  let F := finiteRangeCoeffFamily hκ ν
  let T := descendantsAtDepth Q n
  let W := fun R ω => relativeCoarseEllipticity R (F ω) (1 / 64) s₀
  let Y := fun ω => (2 * L) * ∑ R ∈ T, W R ω
  let ε := C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ)))
  have hprob := htail hP hκ ν s₀ hm Q n hr
  refine ⟨hprob, ?_⟩
  intro p hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr₁ : (1 : ℝ) ≤ 2 * p := by linarith
  have hW (R : TriadicCube d) (ω : ShellSequence d) : 0 ≤ W R ω := by
    obtain ⟨h, hle, _, _⟩ := finiteCutoff_scaled_blocks_le_ellipticity R (F ω) s₀
      (s := 1 / 64) (by norm_num)
    exact h.trans hle
  have hZ (ω : ShellSequence d) : 0 ≤ Z ω := by
    obtain ⟨h, hle, _, _⟩ := finiteCutoff_scaled_blocks_le_ellipticity Q (F ω) s₀
      (s := 1 / 48) (by norm_num)
    exact h.trans hle
  have hZa := finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q
    (s := 1 / 48) (by norm_num) s₀
  have hWa (R : TriadicCube d) : AEStronglyMeasurable (W R) P.toMeasure :=
    finiteCutoff_ellipticity_aestronglyMeasurable hκ ν R (by norm_num) s₀
  have hYa : AEStronglyMeasurable Y P.toMeasure := by
    simpa only [Y, Finset.sum_apply] using
      (Finset.aestronglyMeasurable_sum T (fun R _ => hWa R)).const_mul (2 * L)
  have hdom (ω : ShellSequence d) : ‖Z ω‖ ≤ Y ω := by
    rw [Real.norm_of_nonneg (hZ ω)]
    have h := (htile Q n (F ω)).2.2 s₀
    have hdepth : descendantsAtScale Q (Q.scale - (n : ℤ)) = T := by
      rw [descendantsAtScale_eq_descendantsAtDepth Q (by omega), show
        (Q.scale - (Q.scale - (n : ℤ))).toNat = n by omega]
    rw [hdepth] at h
    exact h.trans (mul_le_mul_of_nonneg_left (finiteCutoff_finsetSupReal_le_sum T
      (descendantsAtDepth_nonempty Q n) _ (fun R _ => hW R ω)) (by positivity))
  let J := A₀ * (2 * p) ^ ι
  have hJ : 0 ≤ J := mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg (by positivity) _)
  have hG : 0 ≤ G p := mul_nonneg (by positivity) hJ
  have hpower : 0 ≤ (3 : ℝ) ^ ((d : ℝ) * (n : ℝ)) := by positivity
  have hbig : eLpNorm Y (ENNReal.ofReal (2 * p)) P.toMeasure ≤
      ENNReal.ofReal (G p * (3 : ℝ) ^ ((d : ℝ) * (n : ℝ))) := by
    have hR (R : TriadicCube d) (hR : R ∈ T) :
        eLpNorm (W R) (ENNReal.ofReal (2 * p)) P.toMeasure ≤ ENNReal.ofReal J := by
      have hRr := (scale_eq_sub_of_mem_descendantsAtDepth hR).trans hr
      change eLpNorm (fun ω => relativeCoarseEllipticity R (F ω) (1 / 64) s₀) _ _ ≤ _
      rw [finiteCutoff_ellipticity_eLpNorm_eq_origin hP hκ ν R (by norm_num), hRr]
      exact hm (2 * p) hr₁
    have hsum : eLpNorm (∑ R ∈ T, W R) (ENNReal.ofReal (2 * p)) P.toMeasure ≤
        (T.card : ℝ≥0∞) * ENNReal.ofReal J := by
      have hh : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * p) := by
        simpa using ENNReal.ofReal_le_ofReal hr₁
      refine (eLpNorm_sum_le hh).trans ((Finset.sum_le_sum hR).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have he : Y = (2 * L) • ∑ R ∈ T, W R := by
      funext ω
      rw [Pi.smul_apply, Finset.sum_apply]
      rfl
    rw [he, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * L)]
    refine (mul_le_mul' (le_refl _) hsum).trans_eq ?_
    have hcard : (T.card : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (n : ℝ))) := by
      rw [← finiteCutoff_descendants_card_rpow Q n, ENNReal.ofReal_natCast]
    rw [hcard, ← ENNReal.ofReal_mul hpower, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * L)]
    congr 1
    dsimp only [G, J]
    ring
  have hp₂ : 0 < (1 / (2 * p) : ℝ) := by positivity
  have hsplit := finiteCutoff_good_bad_eLpNorm hZa hYa {ω | M < Z ω} hp hM.le
    (mul_nonneg hG hpower) (show 0 ≤ ε by dsimp only [ε]; positivity)
    (fun ω hw => by rw [Real.norm_of_nonneg (hZ ω)]; exact le_of_not_gt hw) hdom hbig hprob
  refine hsplit.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show Cₚ p = M + G p * C ^ (1 / (2 * p)) * B p hp by simp only [Cₚ, dite_eq_left hp]]
  gcongr M + ?_
  have hε : ε ^ (1 / (2 * p)) = C ^ (1 / (2 * p)) *
      Real.exp (-(c / (2 * p)) * (3 : ℝ) ^ (c * (n : ℝ))) := by
    dsimp only [ε]
    rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  rw [hε]
  calc
    _ = (G p * C ^ (1 / (2 * p))) *
        ((3 : ℝ) ^ ((d : ℝ) * (n : ℝ)) *
          Real.exp (-(c / (2 * p)) * (3 : ℝ) ^ (c * (n : ℝ)))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hG (Real.rpow_nonneg hC.le _))
      exact (hAbs p hp n).trans (mul_le_of_le_one_right (hB p hp).le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity : 0 ≤ c / (2 * p) / 2)) (by positivity))))

end SpontaneousStochasticity.Defect
