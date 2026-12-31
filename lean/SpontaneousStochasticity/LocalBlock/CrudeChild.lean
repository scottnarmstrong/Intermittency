module

public import SpontaneousStochasticity.LocalBlock.CrudePiece
public import SpontaneousStochasticity.LocalBlock.CellNeighbors
public import Algsuperdiff.Section3.Cutoff.Finite
import all SpontaneousStochasticity.LocalBlock.CrudeLocalization
import all SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.LocalBlock.TestProduct
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.SmoothLoad

/-! # Crude child estimate with the top-scale witnesses -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Blocksetup Pairing PairingScaling
open scoped ENNReal

private theorem localBlock_crudeChild_partition {d : ℕ} (m k : ℤ)
    (z : Vec d) (V : Set (Vec d)) (hV : MeasurableSet V) (u v : H1Function V)
    (Cχ : ℝ) (χ t : Vec d → ℝ) (hχ : isDirichletCellBump m Cχ χ)
    (ht : Continuous t) (htc : HasCompactSupport t)
    (hVt : tsupport t ⊆ V) (hQt : tsupport t ⊆ openCube z ((3 : ℝ) ^ (m + k))) :
    let Q := openCube z ((3 : ℝ) ^ (m + k))
    let S := localBlock_fineNeighbors m k z
    let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
    (∫ x in Q, t x * vecDot (u.grad x) (v.grad x)) =
      ∑ l ∈ S, ∫ x in openCube (y l) ((3 : ℝ) ^ m),
        (χ (x - y l) * t x) * vecDot (u.grad x) (v.grad x) := by
  intro Q S y
  let f (x : Vec d) := t x * vecDot (u.grad x) (v.grad x)
  obtain ⟨D, hD⟩ := htc.exists_bound_of_continuous ht
  have hfV : IntegrableOn f V :=
    (integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).bdd_mul
      ht.aestronglyMeasurable (Filter.Eventually.of_forall hD)
  have he (W : Set (Vec d)) (hW : tsupport t ⊆ W) : W.indicator f = f := by
    funext x
    by_cases hx : x ∈ W
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx]
      have h₀ : t x = 0 := by
        by_contra hn
        exact hx (hW (subset_tsupport _ hn))
      simp only [f, h₀, zero_mul]
  have hfi : Integrable f volume := by
    have hh := hfV.integrable_indicator hV
    rwa [he V hVt] at hh
  obtain ⟨I, hI, hsum⟩ := localBlock_partitionIntegral m Cχ χ hχ z (show 0 < (3 : ℝ) ^ (m + k) by positivity) f hfi.integrableOn
  have hIS : I = S := Finset.ext fun l => (hI l).trans (localBlock_mem_fineNeighbors ..).symm
  subst I
  change (∫ x in Q, f x) = _
  rw [he Q hQt] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro l _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by dsimp only [f]; ring

private theorem localBlock_crudeChild_sum {ι : Type*}
    (S : Finset ι) (I R : ι → ℝ) (n s q Q L B : ℝ)
    (hn : 0 < n) (hs : 0 < s) (hq : 0 < q) (hQ : 0 < Q) (_hL : 0 ≤ L)
    (hpiece : ∀ l ∈ S, |n * q⁻¹ * I l| ≤ (L * s * B ^ 2) * R l) :
    |(n / s) * (Q⁻¹ * ∑ l ∈ S, I l)| ≤ q / Q * L * B ^ 2 * ∑ l ∈ S, R l := by
  calc
    _ = (q / Q / s) * |∑ l ∈ S, n * q⁻¹ * I l| := by
      rw [← Finset.mul_sum, abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hn.le hs.le),
        abs_of_nonneg (inv_nonneg.mpr hQ.le), abs_of_nonneg (mul_nonneg hn.le (inv_nonneg.mpr hq.le))]
      field_simp
    _ ≤ (q / Q / s) * ∑ l ∈ S, |n * q⁻¹ * I l| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (q / Q / s) * ∑ l ∈ S, (L * s * B ^ 2) * R l :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpiece) (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum]
      field_simp

/-- A child pairing of the top witnesses is controlled by its fine
scores on every sample where the relevant upper-band gauges are bounded.
Fine cubes disjoint from the support of the child test contribute zero,
which also permits child cubes that extend through the top boundary. -/
theorem localBlock_crudeChild_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (Creg : ℝ) (m h k : ℤ) (_hh : 0 ≤ h) (z : Vec d)
      (Cχ : ℝ) (χ t : Vec d → ℝ) (_hχ : isDirichletCellBump m Cχ χ)
      (_ht : ContDiff ℝ 1 t) (_htc : HasCompactSupport t),
      let Q := openCube z ((3 : ℝ) ^ (m + k))
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
      let β := Creg * Real.sqrt γ
      let s := (effectiveDiffusivity P hP m ν).1
      let st := (effectiveDiffusivity P hP (m + h) ν).1
      let K := pairingLocalCutoffField (m + h) 0 ω.1
      let H : CoeffField d := finiteShellIncrement ω.1 m (m + h)
      let S := localBlock_fineNeighbors m k z
      let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
      tsupport t ⊆ Q → tsupport t ⊆ V →
      0 ≤ β → β ≤ 1 / 4 → β + γ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      st ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s →
      ∀ B : ℝ, 0 ≤ B →
      (∀ l ∈ S, let U := openCube (y l) ((3 : ℝ) ^ (m + 1))
        (openCube (y l) ((3 : ℝ) ^ m) ∩ tsupport t).Nonempty →
        U ⊆ V ∧
          (3 + ENNReal.ofReal C * forcingHolderGauge m s U H).toReal ≤ B ∧
          (3 + ENNReal.ofReal C * forcingHolderGauge m s U (-H)).toReal ≤ B) →
      ∀ (u v : H1Function V) (F G : Vec d → Vec d),
        IsLocalPairingSolution (m + h) β ν st K u F →
        IsLocalPairingSolution (m + h) β ν st (pairingAdjoint K) v G →
        |(ν.1 / s) * volumeAverage Q (fun x => t x * vecDot (u.grad x) (v.grad x))| ≤
          ((volume (openCube (0 : Vec d) ((3 : ℝ) ^ m))).toReal / (volume Q).toReal) *
            max Cχ 0 * (pairingTestSize m t).toReal * B ^ 2 *
            ∑ l ∈ S, (localPairingRandomScore hP Creg m ν (y l) ω.1).toReal := by
  obtain ⟨C, hC, HC⟩ := localBlock_crudePiece_le d
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν ω Creg m h k hh z Cχ χ t hχ ht htc
    Q V β s st K H S y htQ htV hβ hβ₁ hβγ hscale hcomp B hB hwin u v F G hu hv
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  let a := (3 : ℝ) ^ m
  let q := (volume (openCube (0 : Vec d) a)).toReal
  let qQ := (volume Q).toReal
  have hq : 0 < q := by
    dsimp only [q, a]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hqQ : 0 < qQ := by
    dsimp only [qQ, Q]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hVm : MeasurableSet V := by
    dsimp only [V]
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact measurableSet_ball
  let χl (l : Fin d → ℤ) (x : Vec d) := χ (x - y l)
  let J (l : Fin d → ℤ) := ∫ x in openCube (y l) a,
    (χl l x * t x) * vecDot (u.grad x) (v.grad x)
  have hsum' : (∫ x in Q, t x * vecDot (u.grad x) (v.grad x)) = ∑ l ∈ S, J l :=
    localBlock_crudeChild_partition m k z V hVm u v Cχ χ t hχ ht.continuous htc htV htQ
  let R (l : Fin d → ℤ) := (localPairingRandomScore hP Creg m ν (y l) ω.1).toReal
  let L := max Cχ 0 * (pairingTestSize m t).toReal
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hpiece (l : Fin d → ℤ) (hl : l ∈ S) :
      |ν.1 * q⁻¹ * J l| ≤ (L * s * B ^ 2) * R l := by
    by_cases hmeet : (openCube (y l) a ∩ tsupport t).Nonempty
    · obtain ⟨hUV, h₁, h₂⟩ := hwin l hl hmeet
      have hpair := HC hP hγ ν ω Creg m h hh (y l) Cχ χ t hχ ht htc
        hUV hβ hβ₁ hβγ hscale hcomp B hB h₁ h₂ u v F G hu hv
      have hvol : (volume (openCube (y l) a)).toReal = q := by
        dsimp only [q]
        rw [Classical.volume_openCube_side _ (by positivity), Classical.volume_openCube_side _ (by positivity)]
      rw [hvol] at hpair
      exact hpair
    · have hJ : J l = 0 := by
        have hQm : MeasurableSet (openCube (y l) a) := by
          rw [Classical.openCube_eq_supBall _ (by dsimp only [a]; positivity)]
          exact measurableSet_ball
        change (∫ x in openCube (y l) a, (χl l x * t x) * vecDot (u.grad x) (v.grad x)) = _
        rw [← (show (∫ _ in openCube (y l) a, (0 : ℝ)) = 0 by simp)]
        apply setIntegral_congr_fun hQm
        intro x hx
        have ht₀ : t x = 0 := by
          by_contra hn
          exact hmeet ⟨x, hx, subset_tsupport _ hn⟩
        simp only [ht₀, mul_zero, zero_mul]
      rw [hJ, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  change |(ν.1 / s) * (qQ⁻¹ * ∫ x in Q, t x * vecDot (u.grad x) (v.grad x))| ≤ _
  rw [hsum']
  have hh' := localBlock_crudeChild_sum S J R ν.1 s q qQ L B ν.2 hs hq hqQ hL hpiece
  exact hh'.trans_eq (by dsimp only [L]; ring)

end SpontaneousStochasticity.LocalBlock
