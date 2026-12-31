module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.solutionGrad
import Mathlib.MeasureTheory.Integral.Bochner.Set
import LagrangianIntermittency.Peclet.Upper.Local
import LagrangianIntermittency.Peclet.Holder.Main
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Exponents.Dimension.Kernel

public section

/-!
# The `L²` oscillation is at most the supremum oscillation

If `|f x - f z| ≤ Δ` on `W` (finite positive volume) then `‖f - (f)_W‖_{L̲²(W)} ≤ Δ`.  Used to
bound the `L̲²` oscillation of `u` on a small cube by the Hölder seminorm of its continuous
representative.
-/

section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The `L̲²` deviation from the mean is at most the oscillation. -/
theorem lipeu_normalizedL2_le_of_osc {W : Set (Vec d)} (h0 : 0 < volume W) (hfin : volume W < ⊤)
    {f : Vec d → ℝ} (hfi : IntegrableOn f W) {Δ : ℝ}
    (h : ∀ x ∈ W, ∀ z ∈ W, |f x - f z| ≤ Δ) :
    normalizedL2On W (fun y ↦ f y - volumeAverage W f) ≤ Δ := by
  have hne : W.Nonempty := nonempty_of_measure_ne_zero h0.ne'
  obtain ⟨x0, hx0⟩ := hne
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans (h x0 hx0 x0 hx0)
  have hv : 0 < (volume W).toReal := ENNReal.toReal_pos h0.ne' hfin.ne
  have hpt : ∀ x ∈ W, |f x - volumeAverage W f| ≤ Δ := fun x hx ↦ by
    have h1 : f x - volumeAverage W f = (volume W).toReal⁻¹ * ∫ z in W, (f x - f z) := by
      have : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hfin⟩
      rw [integral_sub (integrable_const (f x)) hfi, setIntegral_const, smul_eq_mul]
      simp only [volumeAverage]
      field_simp
      simp [Measure.real]
    have h2 : ‖∫ z in W, (f x - f z)‖ ≤ Δ * (volume W).toReal :=
      norm_setIntegral_le_of_norm_le_const hfin fun z hz ↦ by
        rw [Real.norm_eq_abs]; exact h x hx z hz
    rw [h1, abs_mul, abs_of_pos (inv_pos.2 hv)]
    rw [Real.norm_eq_abs] at h2
    calc (volume W).toReal⁻¹ * |∫ z in W, (f x - f z)|
        ≤ (volume W).toReal⁻¹ * (Δ * (volume W).toReal) := by gcongr
      _ = Δ := by field_simp
  unfold normalizedL2On
  refine Real.sqrt_le_iff.2 ⟨hΔ, ?_⟩
  simp only [volumeAverage]
  have h3 : ‖∫ y in W, (f y - (volume W).toReal⁻¹ * ∫ x in W, f x) ^ 2‖ ≤
      Δ ^ 2 * (volume W).toReal :=
    norm_setIntegral_le_of_norm_le_const hfin fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := hpt y hy
      simp only [volumeAverage] at this
      calc _ = |f y - (volume W).toReal⁻¹ * ∫ x in W, f x| ^ 2 := (sq_abs _).symm
        _ ≤ Δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [Real.norm_eq_abs] at h3
  calc (volume W).toReal⁻¹ * ∫ y in W, (fun y ↦ (f y - (volume W).toReal⁻¹ * ∫ x in W, f x)) y ^ 2
      ≤ (volume W).toReal⁻¹ * (Δ ^ 2 * (volume W).toReal) := by
        gcongr; exact (le_abs_self _).trans h3
    _ = Δ ^ 2 := by field_simp

end LagrangianIntermittency

end

/-!
# Pathwise gradient bound on a small cube (Theorem 3.13, Step 4, `(e.pe.deep)` before Hölder)

Combining the local gradient estimate on `z + □_l` (in terms of the `L̲²` oscillation of `u` on
`z + □_{l+1}`) with the Hölder bound for the continuous representative `v` of `u` on
`c + □_{j-1} ⊇ z + □_{l+1}`: the oscillation of `v` on `z + □_{l+1}` is at most
`K (√d 3^{l+1})^{1/2}`, hence so is the `L̲²` oscillation of `u`.
-/

section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section4.Support AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The oscillation of a Hölder-`1/2` function on `z + □_{l+1}` bounds its `L̲²` deviation. -/
theorem lipeu_normalizedL2_holder {u v : Vec d → ℝ} {z c : Vec d} {l j : ℤ} {K : ℝ} (hK : 0 ≤ K)
    (hW : cube z (l + 1) ⊆ cube c (j - 1)) (hvc : ContinuousOn v (cube c (j - 1)))
    (hvu : v =ᵐ[volume.restrict (cube c (j - 1))] u)
    (hH : ∀ x ∈ cube c (j - 1), ∀ y ∈ cube c (j - 1), |v x - v y| ≤ K * vecNorm (x - y) ^ (1 / 2 : ℝ)) :
    normalizedL2On (cube z (l + 1)) (fun y ↦ u y - volumeAverage (cube z (l + 1)) u) ≤
      K * (Real.sqrt d * (3 : ℝ) ^ (l + 1)) ^ (1 / 2 : ℝ) := by
  have hdom := compare_cube_domain z (l + 1)
  have hvolpos : (0 : ℝ) < (volume (cube z (l + 1))).toReal := by rw [hdom.2.2.2]; positivity
  have h0 : 0 < volume (cube z (l + 1)) := pos_iff_ne_zero.2 fun h ↦ by simp [h] at hvolpos
  have hfin : volume (cube z (l + 1)) < ⊤ := lt_top_iff_ne_top.2 fun h ↦ by simp [h] at hvolpos
  have hmeas : MeasurableSet (cube z (l + 1)) := hdom.1.isOpen.measurableSet
  have hae : v =ᵐ[volume.restrict (cube z (l + 1))] u :=
    ae_restrict_of_ae_restrict_of_subset hW hvu
  have hdiam : ∀ x ∈ cube z (l + 1), ∀ y ∈ cube z (l + 1),
      |v x - v y| ≤ K * (Real.sqrt d * (3 : ℝ) ^ (l + 1)) ^ (1 / 2 : ℝ) := fun x hx y hy ↦ by
    refine (hH x (hW hx) y (hW hy)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    refine Real.rpow_le_rpow (vecNorm_nonneg _) ?_ (by norm_num)
    refine (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h1 := (mem_cube_iff_norm_sub_lt.1 hx).le
    have h2 := (mem_cube_iff_norm_sub_lt.1 hy).le
    calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le _ _
      _ ≤ (3 : ℝ) ^ (l + 1) / 2 + (3 : ℝ) ^ (l + 1) / 2 := add_le_add h1 h2
      _ = (3 : ℝ) ^ (l + 1) := by ring
  have hint : IntegrableOn v (cube z (l + 1)) := by
    obtain ⟨x0, hx0⟩ : (cube z (l + 1)).Nonempty := nonempty_of_measure_ne_zero h0.ne'
    have : IsFiniteMeasure (volume.restrict (cube z (l + 1))) := ⟨by simpa using hfin⟩
    refine Integrable.mono' (integrable_const (|v x0| +
        K * (Real.sqrt d * (3 : ℝ) ^ (l + 1)) ^ (1 / 2 : ℝ)))
      ((hvc.mono hW).aestronglyMeasurable hmeas) ?_
    filter_upwards [ae_restrict_mem hmeas] with x hx
    rw [Real.norm_eq_abs]
    calc |v x| = |v x0 + (v x - v x0)| := by ring_nf
      _ ≤ |v x0| + |v x - v x0| := abs_add_le _ _
      _ ≤ _ := by gcongr; exact hdiam x hx x0 hx0
  have := lipeu_normalizedL2_le_of_osc h0 hfin hint hdiam
  rwa [liholder_osc_congr hae] at this

end LagrangianIntermittency

end

/-!
# Linearity of `ξ ↦ ∇u[ξ]` (Theorem 3.13, Step 4: reduction to the coordinate directions)

`∇u[c ξ + η] = c ∇u[ξ] + ∇u[η]` almost everywhere; hence `|∇u[ξ]| ≤ ∑ᵢ |ξᵢ| |∇u[eᵢ]|`.
-/

section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lipeu_solutionGrad_linear [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (c : ℝ) (ξ η : Vec d) :
    solutionGrad U hU a ha (c • ξ + η) 0 =ᵐ[volume.restrict U]
      fun x ↦ c • solutionGrad U hU a ha ξ 0 x + solutionGrad U hU a ha η 0 x := by
  have h := Model.solutionZeroTrace_smul_add hU ha c ξ η 0 0
  simp only [smul_zero, add_zero] at h
  set A := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (solutionZeroTrace U hU a ha ξ 0))
  set B := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (solutionZeroTrace U hU a ha η 0))
  have hg : hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (solutionZeroTrace U hU a ha (c • ξ + η) 0)) = c • A + B := by
    rw [h, map_add, map_smul, map_add, map_smul]
  unfold solutionGrad
  rw [hg]
  filter_upwards [Lp.coeFn_add (c • A) B, Lp.coeFn_smul c A] with x h1 h2
  simp only [h1, Pi.add_apply, h2, Pi.smul_apply, smul_add]
  abel

/-- `|∇u[ξ]| ≤ ∑ᵢ |ξᵢ| |∇u[eᵢ]|` almost everywhere. -/
theorem lipeu_solutionGrad_norm_le [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    ∀ᵐ x ∂volume.restrict U, vecNorm (solutionGrad U hU a ha ξ 0 x) ≤
      ∑ i, |ξ i| * vecNorm (solutionGrad U hU a ha (Pi.single i 1) 0 x) := by
  have hz : ∀ᵐ x ∂volume.restrict U, solutionGrad U hU a ha 0 0 x = 0 := by
    filter_upwards [lipeu_solutionGrad_linear hU ha 1 0 0] with x hx
    simp only [one_smul, add_zero, smul_zero] at hx
    simpa using hx
  have hsum : ∀ s : Finset (Fin d), ∀ᵐ x ∂volume.restrict U,
      solutionGrad U hU a ha (∑ i ∈ s, ξ i • (Pi.single i 1 : Vec d)) 0 x =
        ∑ i ∈ s, ξ i • solutionGrad U hU a ha (Pi.single i 1) 0 x := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => filter_upwards [hz] with x hx; simpa using hx
    | cons i s hi ih =>
      filter_upwards [ih, lipeu_solutionGrad_linear hU ha (ξ i) (Pi.single i 1)
        (∑ i ∈ s, ξ i • (Pi.single i 1 : Vec d))] with x h1 h2
      rw [Finset.sum_cons, Finset.sum_cons, h2, h1]
  have hξ : ξ = ∑ i, ξ i • (Pi.single i 1 : Vec d) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  filter_upwards [hsum Finset.univ] with x hx
  rw [← hξ] at hx
  rw [hx]
  have hsm : ∀ (c : ℝ) (w : Vec d), vecNorm (c • w) = |c| * vecNorm w := fun c w ↦ by
    simp [vecNorm, norm_smul]
  have hsub : ∀ s : Finset (Fin d), vecNorm (∑ i ∈ s, ξ i • solutionGrad U hU a ha (Pi.single i 1) 0 x) ≤
      ∑ i ∈ s, |ξ i| * vecNorm (solutionGrad U hU a ha (Pi.single i 1) 0 x) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [vecNorm]
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      refine (TwoLevel.chain_vecNorm_add_le _ _).trans ?_
      rw [hsm]
      exact add_le_add le_rfl ih
  exact hsub Finset.univ

end LagrangianIntermittency

end
