module

public import SpontaneousStochasticity.Omit.PatchObservables
import SpontaneousStochasticity.Dirmean.PatchEnergy
import SpontaneousStochasticity.Dirmean.PatchMoment
import SpontaneousStochasticity.Dirmean.PatchAverage

/-! # The sum of patch energy moments from the overlap geometry -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Interfaces.Energy
open scoped ENNReal

/-- The order-two patch energies add to at most the large-volume ratio
times the outer energy bound. This uses the overlap bound on the same
potential gradient and holds for arbitrary measurable representatives. -/
theorem omission_patch_energy_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (T : Finset (Fin d → ℤ)) (m k : ℤ)
    (ν σ : ℝ) (hν : 0 ≤ ν) (hσ : 0 < σ) {B : ℝ} (hB : 0 ≤ B)
    {g : Ω → Vec d → Vec d} (hg : Measurable (Function.uncurry g)) :
    let I := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 1))
    let z := fun l : Fin d → ℤ => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
    let V := fun l => openCube (z l) ((3 : ℝ) ^ (m + 2))
    let N := ((3 : ℝ) ^ k) ^ d
    let D := fun l ω => blockNormalizedEnergy ν σ (V l) (g ω)
    let E := fun ω => blockNormalizedEnergy ν σ I (g ω)
    (∀ l ∈ T, V l ⊆ I) → (T.card : ℝ) ≤ (7 : ℝ) ^ d * N →
    (∀ᵐ ω ∂μ, ∃ u : H1Function I, u.grad =ᵐ[volume.restrict I] g ω) →
    eLpNorm E 2 μ ≤ ENNReal.ofReal B →
    (∀ l ∈ T, MemLp (D l) 2 μ) ∧
      ∑ l ∈ T, eLpNorm (D l) 2 μ ≤ ENNReal.ofReal (N * (Real.sqrt ((7 : ℝ) ^ d * (29 : ℝ) ^ d) * B)) := by
  intro I z V N D E hsub hcard hrep hE
  have hI : volume I = ENNReal.ofReal (((3 : ℝ) ^ (m + k + 1)) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  have hvol : 0 < (volume I).toReal := by
    rw [hI, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hDm (l : Fin d → ℤ) : Measurable (D l) := by
    let : IsFiniteMeasure (volume.restrict (V l)) := isFiniteMeasure_restrict.mpr
      ((Classical.volume_openCube_side _ (by positivity)).trans_ne ENNReal.ofReal_ne_top)
    exact omission_patch_energy_measurable (V l) ν σ hg
  have hEm : AEStronglyMeasurable E μ := by
    let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr (hI.trans_ne ENNReal.ofReal_ne_top)
    exact (omission_patch_energy_measurable I ν σ hg).aestronglyMeasurable
  have hr : (volume I).toReal / (((3 : ℝ) ^ (m + 2)) ^ d) ≤ N := by
    rw [hI, ENNReal.toReal_ofReal (by positivity), ← div_pow,
      ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    apply pow_le_pow_left₀ (zpow_nonneg (by norm_num) _)
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  let K := (29 : ℝ) ^ d * N
  have hK : 0 ≤ K := by dsimp [K, N]; positivity
  have hpoint : ∀ᵐ ω ∂μ, (∑ l ∈ T, D l ω ^ 2) ≤ K * E ω ^ 2 := by
    filter_upwards [hrep] with ω ⟨u, hu⟩
    have H := Dirmean.dirichlet_sum_patch_energy_sq T m hvol u hν hσ hsub
    have heq (l : Fin d → ℤ) (hl : l ∈ T) :
        blockNormalizedEnergy ν σ (V l) u.grad = D l ω :=
      omission_patch_energy_congr (V l) ν σ (hu.filter_mono (ae_mono (Measure.restrict_mono (hsub l hl) le_rfl)))
    have heq' : blockNormalizedEnergy ν σ I u.grad = E ω := omission_patch_energy_congr I ν σ hu
    change (∑ l ∈ T, (blockNormalizedEnergy ν σ (V l) u.grad) ^ (2 : ℕ)) ≤
      ((29 : ℝ) ^ d * ((volume I).toReal / (((3 : ℝ) ^ (m + 2)) ^ d))) *
        (blockNormalizedEnergy ν σ I u.grad) ^ (2 : ℕ) at H
    rw [heq', Finset.sum_congr rfl fun l hl => congrArg (· ^ (2 : ℕ)) (heq l hl)] at H
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (sq_nonneg _))
  have hE' : eLpNorm' E 2 μ ≤ ENNReal.ofReal B := by
    rwa [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hEm, ENNReal.toReal_ofNat] at hE
  have H := Dirmean.dirichlet_sum_patch_moment T hK hB (fun l _ => (hDm l).aemeasurable) hE' hpoint
  have he (l : Fin d → ℤ) :
      eLpNorm (D l) 2 μ = (∫⁻ ω, (ENNReal.ofReal |D l ω|) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hDm l).aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    simp only [Real.enorm_eq_ofReal_abs]
  simp_rw [← he] at H
  refine ⟨fun l hl => (Finset.single_le_sum (fun _ _ => zero_le) hl).trans_lt (H.trans_lt ENNReal.ofReal_lt_top),
    H.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hs : Real.sqrt ((T.card : ℝ) * K) ≤ N * Real.sqrt ((7 : ℝ) ^ d * (29 : ℝ) ^ d) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcard hK)).trans_eq ?_
    rw [show (7 : ℝ) ^ d * N * K = N ^ 2 * ((7 : ℝ) ^ d * (29 : ℝ) ^ d) by dsimp [K]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by dsimp [N]; positivity)]
  exact (mul_le_mul_of_nonneg_right hs hB).trans_eq (mul_assoc ..)

end SpontaneousStochasticity.Omit
