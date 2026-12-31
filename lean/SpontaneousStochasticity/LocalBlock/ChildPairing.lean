module

public import SpontaneousStochasticity.LocalBlock.CellNeighbors
public import SpontaneousStochasticity.PairingScaling.Normalize
import all SpontaneousStochasticity.PairingScaling.Normalize
import all SpontaneousStochasticity.LocalBlock.CrudeLocalization
import SpontaneousStochasticity.LocalBlock.TestProduct
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.SmoothLoad

/-! # The signed gradient product after fine localization of a child -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Dirmean Pairing PairingScaling
open scoped ENNReal

/-- After inserting the fine partition, a signed cutoff pairing on the
child is bounded by the sum of its fine scores and the actual two fine
pair norms. The gradient representatives can be replaced almost
everywhere separately on each fine window. -/
theorem localBlock_childPairing_le {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
    (Creg : ℝ) (m k : ℤ) (_hk : 2 ≤ k) (z : Vec d)
    (Cχ : ℝ) (χ t : Vec d → ℝ) (hχ : isDirichletCellBump m Cχ χ)
    (ht : ContDiff ℝ 1 t) (htc : HasCompactSupport t) :
    let Q := openCube z ((3 : ℝ) ^ (m + k))
    let W := openCube z ((3 : ℝ) ^ (m + k + 2))
    let s := (effectiveDiffusivity P hP m ν).1
    let β := Creg * Real.sqrt γ
    let κ := cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω)
    let S := localBlock_fineNeighbors m k z
    let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
    tsupport t ⊆ Q → 0 ≤ β → β < 1 / 2 →
    ∀ (u v : H1Function W) (B D : (Fin d → ℤ) → ℝ),
      (∀ l ∈ S, let V := openCube (y l) ((3 : ℝ) ^ (m + 1))
        ∃ (u' v' : H1Function V) (F G : Vec d → Vec d),
          u'.grad = u.grad ∧ v'.grad = v.grad ∧
          ContinuousOn u'.toFun (closure V) ∧ ContinuousOn v'.toFun (closure V) ∧
          ContinuousOn F (closure V) ∧ ContinuousOn G (closure V) ∧
          IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + κ x) V u' F ∧
          IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + -κ x) V v' G ∧
          0 ≤ B l ∧ 0 ≤ D l ∧
          holderPairNorm m β s V u'.toFun F ≤ ENNReal.ofReal (B l) ∧
          holderPairNorm m β s V v'.toFun G ≤ ENNReal.ofReal (D l)) →
      |(ν.1 / s) * volumeAverage Q (fun x => t x * vecDot (u.grad x) (v.grad x))| ≤
        ((volume (openCube z ((3 : ℝ) ^ m))).toReal / (volume Q).toReal) *
          max Cχ 0 * (pairingTestSize m t).toReal *
          ∑ l ∈ S, B l * D l * (localPairingRandomScore hP Creg m ν (y l) ω.1).toReal := by
  intro Q W s β κ S y htQ hβ hβ₁ u v B D hsol
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have hvQ : 0 < (volume Q).toReal := by
    dsimp only [Q]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  let a := (3 : ℝ) ^ m
  let q := (volume (openCube z a)).toReal
  have hq : 0 < q := by
    dsimp only [q, a]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hQW : Q ⊆ W := by
    dsimp only [Q, W]
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  let f (x : Vec d) := t x * vecDot (u.grad x) (v.grad x)
  obtain ⟨K, hK⟩ := htc.exists_bound_of_continuous ht.continuous
  have hf : IntegrableOn f Q :=
    ((integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).mono_set hQW).bdd_mul
      ht.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hK)
  obtain ⟨I, hI, hsum⟩ := localBlock_partitionIntegral m Cχ χ hχ z (by positivity) f hf
  have hIS : I = S := Finset.ext fun l => (hI l).trans (localBlock_mem_fineNeighbors m k z l).symm
  subst I
  have hExt : Q.indicator f = f := by
    funext x
    by_cases hx : x ∈ Q
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx]
      have ht₀ : t x = 0 := by
        by_contra hn
        exact hx (htQ (subset_tsupport _ hn))
      simp [f, ht₀]
  rw [hExt] at hsum
  let χl (l : Fin d → ℤ) (x : Vec d) := χ (x - y l)
  let J (l : Fin d → ℤ) := ∫ x in openCube (y l) a,
    (χl l x * t x) * vecDot (u.grad x) (v.grad x)
  have he : (∫ x in Q, f x) = ∑ l ∈ S, J l := by
    rw [hsum]
    apply Finset.sum_congr rfl
    intro l _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp only [f, J, χl]; ring
  have hχl (l : Fin d → ℤ) : ContDiff ℝ 1 (χl l) :=
    (hχ.1.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hχsize (l : Fin d → ℤ) : pairingTestSize m (χl l) ≤ ENNReal.ofReal Cχ := by
    rw [localBlock_pairingTestSize_translate m χ (hχ.1.of_le (by simp)) (y l)]
    simpa only [pairingTestSize, euclideanNorm_eq_norm_ofVec] using hχ.2.2.2.2.2
  have htSize : pairingTestSize m t < ⊤ := pairingTestSize_lt_top m ht htc
  have hpiece (l : Fin d → ℤ) (hl : l ∈ S) :
      |ν.1 * q⁻¹ * J l| ≤ max Cχ 0 * (pairingTestSize m t).toReal * s *
        (B l * D l * (localPairingRandomScore hP Creg m ν (y l) ω.1).toReal) := by
    obtain ⟨u', v', F, G, hu, hv, hCu, hCv, hCF, hCG, hAu, hAv, hB, hD, hNu, hNv⟩ := hsol l hl
    let ψ := χl l * t
    have hsupp : tsupport ψ ⊆ openCube (y l) a :=
      (tsupport_mul_subset_left (f := χl l) (g := t)).trans
        (localBlock_translateBump_support m Cχ χ hχ (y l))
    have hsize := (localBlock_pairingTestSize_mul m _ _ (hχl l) ht).trans (mul_le_mul' (hχsize l) le_rfl)
    have hsize' := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htSize).ne hsize
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at hsize'
    have hpair := abs_cutoff_pairing_le hP Creg hβ hβ₁ ν m (y l) ω u' v' F G ψ
      hCu hCv hCF hCG hAu hAv ((hχl l).mul ht) (HasCompactSupport.mul_left htc) hsupp
      (hNu.trans_lt ENNReal.ofReal_lt_top) (hNv.trans_lt ENNReal.ofReal_lt_top)
    have hq' : (volume (openCube (y l) a)).toReal = q := by
      dsimp only [q]
      rw [Classical.volume_openCube_side _ (by dsimp only [a]; positivity),
        Classical.volume_openCube_side _ (by dsimp only [a]; positivity)]
    rw [hu, hv, hq'] at hpair
    have hNu' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNu
    have hNv' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNv
    rw [ENNReal.toReal_ofReal hB] at hNu'
    rw [ENNReal.toReal_ofReal hD] at hNv'
    refine hpair.trans ?_
    have hmain := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right hsize' hs.le) hNu' ENNReal.toReal_nonneg (by positivity))
      hNv' ENNReal.toReal_nonneg (by positivity)
    exact (mul_le_mul_of_nonneg_right hmain ENNReal.toReal_nonneg).trans_eq (by ring)
  unfold volumeAverage
  rw [he, abs_mul, abs_mul, abs_of_nonneg (div_nonneg ν.2.le hs.le),
    abs_of_nonneg (inv_nonneg.mpr hvQ.le)]
  calc
    _ = (q / (volume Q).toReal / s) * |∑ l ∈ S, ν.1 * q⁻¹ * J l| := by
      rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (mul_nonneg ν.2.le (inv_nonneg.mpr hq.le))]
      field_simp
    _ ≤ (q / (volume Q).toReal / s) * ∑ l ∈ S, |ν.1 * q⁻¹ * J l| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpiece) (by positivity)).trans_eq ?_
      rw [← Finset.mul_sum]
      field_simp
      dsimp only [q, a]
      ring

end SpontaneousStochasticity.LocalBlock
