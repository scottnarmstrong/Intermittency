module

public import AnomalousScaling.TwoLevel.Defs.Solutions
public import Algsuperdiff.Section4.Support.NormalizedL2
public import AnomalousScaling.Frozen.Defs.solutionGrad
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Weighted.Basic.Homogeneity

/-!
# Reading out the parent on the grandchild grid

AZ 09:472 uses the actual concentric cubes below the parent scale and
the intersection at scale (m+1) for the parent itself.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The grandchild centre is on every coarsest grid used in the readout.
Its cubes below scale (m) are contained in the parent and its enlarged
cube contains the parent. -/
theorem twoLevel_grandchild_geometry {n L' L m a : ℤ} (ha : n + 2 ≤ a) (ha' : a ≤ L')
    (hLL : L' ≤ L) (hLm : L < m) (i : pairIndex d n L' L m) :
    let b := latticePt n (0 : Fin d → ℤ)
    let z := latticePt n i.1.2
    (∃ j : Fin d → ℤ, z = latticePt (a - 2) j) ∧ z ∈ cube b m ∧
      (∀ l < m, cube z l ⊆ cube b m) ∧ cube b m ⊆ cube z (m + 1) := by
  intro b z
  have hdvd (k : Fin d) : (3 : ℤ) ^ (a - 2 - n).toNat ∣ i.1.2 k := by
    have d₁ := pow_dvd_pow (3 : ℤ)
      (Int.toNat_le_toNat (show a - 2 - n ≤ L' - 2 - n by omega))
    have d₂ := pow_dvd_pow (3 : ℤ)
      (Int.toNat_le_toNat (show a - 2 - n ≤ L - 2 - n by omega))
    simpa [Pi.sub_apply] using dvd_add (d₁.trans (i.2.2.1 k)) (d₂.trans (i.2.1.1 k))
  obtain ⟨j, hj⟩ := (show ∃ r : Fin d → ℤ, ∀ k, i.1.2 k =
      (3 : ℤ) ^ (a - 2 - n).toNat * r k from by
    choose r hr using hdvd
    exact ⟨r, hr⟩)
  have he : z = latticePt (a - 2) j := by
    have hp : (3 : ℝ) ^ n * (3 : ℝ) ^ (a - 2 - n).toNat = (3 : ℝ) ^ (a - 2) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
        Int.toNat_of_nonneg (by omega)]
      congr 1
      ring
    funext k
    simp only [z, latticePt, Pi.smul_apply, smul_eq_mul, hj k, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, ← mul_assoc, hp]
  have hz := (twoLevel_pairIndex_centre_bounds hLm i).1
  have h29 : (3 : ℝ) ^ (m - 2) = (3 : ℝ) ^ m / 9 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have h0 := zpow_pos (three_pos (α := ℝ)) m
  rw [h29] at hz
  have hb : b = (0 : Vec d) := twoLevel_latticePt_zero n
  refine ⟨⟨j, he⟩, ?_, ?_, ?_⟩
  · rw [mem_cube_iff_norm_sub_lt, hb, sub_zero]
    linarith only [hz, h0]
  · intro l hl x hx
    rw [mem_cube_iff_norm_sub_lt] at hx ⊢
    rw [hb, sub_zero]
    have h₃ : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ m / 3 := by
      rw [div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have htri := norm_add_le (x - z) z
    rw [sub_add_cancel] at htri
    linarith only [hx, hz, h₃, h0, htri]
  · intro x hx
    rw [mem_cube_iff_norm_sub_lt] at hx ⊢
    rw [hb, sub_zero] at hx
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    linarith only [hx, hz, h0, norm_sub_le x z]

/-- The normalized real gradient norm equals the extended-real readout
when the gradient is square integrable. -/
theorem twoLevel_normalizedL2_eq [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {G : Vec d → Vec d}
    (hG : MemVectorL2 U G) :
    ENNReal.ofReal (normalizedL2On U fun x ↦ vecNorm (G x)) =
      ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (vecNorm (G x) ^ 2)) ^ (1 / 2 : ℝ) := by
  have hh : MemLp (fun x ↦ vecNorm (G x)) 2 (volume.restrict U) :=
    ((HilbertVec.ofVecL d).comp_memLp' hG).norm
  have hf := hh.integrable_sq
  have hi : 0 ≤ ∫ x in U, vecNorm (G x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hv := ENNReal.toReal_pos (hU.1.measure_pos volume hU.2.2).ne' hU.2.1.measure_lt_top.ne
  let I : ℝ := ∫ x in U, vecNorm (G x) ^ 2
  calc
    _ = ENNReal.ofReal ((volume U).toReal⁻¹ * I) ^ (1 / 2 : ℝ) := by
      rw [normalizedL2On, Real.sqrt_eq_rpow, volumeAverage]
      exact (ENNReal.ofReal_rpow_of_nonneg (p := 1 / 2)
        (mul_nonneg (inv_nonneg.2 hv.le) hi) (by norm_num)).symm
    _ = _ := by
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hv.le), ENNReal.ofReal_inv_of_pos hv,
        ENNReal.ofReal_toReal hU.2.1.measure_lt_top.ne]
      have hI : ENNReal.ofReal I = ∫⁻ x in U, ENNReal.ofReal (vecNorm (G x) ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [hI]

/-- A homogeneous Dirichlet solution has a weak representative with both
its affine trace and its canonical gradient. -/
theorem exists_twoLevel_affine_h1 [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U)
    (hu : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : CoeffField d)
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    ∃ u : H1Function U,
      u.toFun =ᵐ[volume.restrict U] solutionFun U hu a ha ξ 0 ∧
      u.grad =ᵐ[volume.restrict U] solutionGrad U hu a ha ξ 0 ∧
      IsDivFormWeakSolutionOn a U u 0 ∧
      (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
        fun x ↦ u.toFun x - vecDot ξ x) := by
  obtain ⟨u, ⟨w, hw⟩, huf, hug, hue⟩ := Weighted.exists_h1_of_isWeakSolution hU
    ((eq_solution_iff U hu a ha ξ 0 _).1 rfl)
  refine ⟨u, huf, hug, ?_, w, ?_⟩
  · intro v
    refine (hue v).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
    rw [hx]
  · exact Filter.Eventually.of_forall fun x ↦ by
      change w.toFun x = u.toFun x - vecDot ξ x
      rw [congrFun hw x, add_sub_cancel_left]

end AnomalousScaling.TwoLevel
