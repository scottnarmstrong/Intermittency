module

public import AnomalousScaling.LocalStability.Far.Drift
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.LocalStability.Far.ForcingSize
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The fresh forcing used in the chain

With the oscillation estimate for the fine adjoint, the forcing belongs to
(H^{1/8}) and its normalized size has the decay in AZ `12:382`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- Admissibility and the estimate of (d_l) from the oscillation and fractional estimate
of the scalar function multiplied by the fresh drift. -/
theorem exists_loc_far_chain_forcing_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (z : Vec d) (l L m : ℤ), l ≤ L → L ≤ m →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (S : Set (Vec d)), Bornology.IsBounded S → Convex ℝ S → cube z l ⊆ S →
      ∀ (u : Vec d → ℝ) (E : ℝ), 0 ≤ E →
      let V := cube z l
      let F := shellSum γ (fun k ↦ (Root.shellSize γ k S (ω k)).toReal) L m
      let g := fun x ↦ (volumeAverage V u - u x) • bandForcing ω m L x
      Measurable u → MemLp u 2 (volume.restrict V) →
      ENNReal.ofReal (cubeOscillation V l u) +
        ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * l)) *
          fracSeminorm (1 / 8) V (fun x ↦ Pi.single (0 : Fin d) (u x)) ≤ ENNReal.ofReal E →
      MemVectorL2 V g ∧ fracSeminorm (1 / 8) V g ≠ ∞ ∧
      (sigmaBar M l)⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) * (fracSeminorm (1 / 8) V g).toReal) ≤
        C * Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - l)) * F * E := by
  obtain ⟨A, γ₀, hA, hγ₀, hdrift⟩ := exists_loc_far_drift_le d hc
  obtain ⟨B, hB, hprod⟩ := exists_loc_far_forcing_size_le d
  refine ⟨2 * B * A, γ₀, by positivity, hγ₀, ?_⟩
  intro γ M hM hγ z l L m hl hm ω hω S hSb hS hVS u E hE V F g hu huL hosc
  let f := bandForcing ω m L
  let σ := sigmaBar M l
  let Q := A * Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - l)) * F
  let r := (3 : ℝ) ^ l
  have hr : 0 < r := zpow_pos three_pos _
  have hσ : 0 < σ := (Annealed.sigmaBar M l).2
  have hF : 0 ≤ F := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨hvalue, hdiff⟩ := hdrift γ M hM hγ l L m hl hm ω hω S hSb hS
  have hval (x : Vec d) (hx : x ∈ V) : vecNorm (f x) ≤ σ * r⁻¹ * Q := by
    have hh := hvalue x (hVS hx)
    change σ⁻¹ * r * vecNorm (f x) ≤ Q at hh
    field_simp [hσ.ne', hr.ne'] at hh ⊢
    linarith only [hh]
  have hLip (x : Vec d) (hx : x ∈ V) (y : Vec d) (hy : y ∈ V) :
      vecNorm (f x - f y) ≤ σ * (r ^ 2)⁻¹ * Q * vecNorm (x - y) := by
    have hh := hdiff x (hVS hx) y (hVS hy)
    have hpow : (3 : ℝ) ^ (2 * l) = r ^ 2 := by dsimp [r]; rw [mul_comm, zpow_mul, zpow_ofNat]
    rw [hpow] at hh
    change σ⁻¹ * r ^ 2 * vecNorm (f x - f y) ≤ Q * vecNorm (x - y) at hh
    field_simp [hσ.ne', hr.ne'] at hh ⊢
    linarith only [hh]
  have hgR := hprod z l u f (σ * r⁻¹ * Q) (σ * (r ^ 2)⁻¹ * Q) E
    (by positivity) (by positivity) hE hu huL
    (fun x hx ↦ by
      rw [← vecNorm_sq_eq_vecNormSq]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) (hval x hx) 2)
    (fun x hx y hy ↦ by
      rw [← vecNorm_sq_eq_vecNormSq, ← vecNorm_sq_eq_vecNormSq, ← mul_pow]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) (hLip x hx y hy) 2) hosc
  have heq : B * (r * (σ * r⁻¹ * Q) + (3 : ℝ) ^ (2 * l) * (σ * (r ^ 2)⁻¹ * Q)) * E =
      σ * (2 * B * Q * E) := by
    rw [show (3 : ℝ) ^ (2 * l) = r ^ 2 by dsimp [r]; rw [mul_comm, zpow_mul, zpow_ofNat]]
    field_simp
    ring
  change ENNReal.ofReal ((3 : ℝ) ^ ((1 / 8 : ℝ) * l)) * fracSeminorm (1 / 8) V g ≤
    ENNReal.ofReal (B * (r * (σ * r⁻¹ * Q) + (3 : ℝ) ^ (2 * l) * (σ * (r ^ 2)⁻¹ * Q)) * E) at hgR
  rw [heq] at hgR
  have hfin : fracSeminorm (1 / 8) V g ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.mul_top ((ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos three_pos _)).ne')] at hgR
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hgR)
  have hV := (compare_cube_domain z l).1
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2
    (compare_cube_domain z l).2.2.1
  have hfL : MemLp f ⊤ (volume.restrict V) :=
    memLp_top_of_bound (continuous_bandForcing ω m L).aestronglyMeasurable _
      (ae_restrict_of_forall_mem hV.isOpen.measurableSet fun x hx ↦
        (Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm _).trans (hval x hx))
  refine ⟨((memLp_const (volumeAverage V u)).sub huL).smul hfL (r := 2), hfin, ?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgR
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _),
    ENNReal.toReal_ofReal (by positivity)] at hh
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.2 hσ.le)).trans_eq ?_
  change σ⁻¹ * (σ * (2 * B * Q * E)) = _
  rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  dsimp [Q]
  ring

end AnomalousScaling.LocalStability
