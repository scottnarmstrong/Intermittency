module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Model.Core.Cubes
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import LagrangianIntermittency.Decay.Coarse.Dual
import AnomalousScaling.Model.CellPartition.Basic

/-!
# Elementary facts for the split into cells
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.Decay

variable {d : ℕ}

/-- A skew matrix has vanishing quadratic form. -/
theorem lldec2_skew_form {c : Mat d} (hc : matTranspose c = -c) (ξ : Vec d) :
    vecDot ξ (matVecMul c ξ) = 0 := by
  have h (i j : Fin d) : c j i = -c i j := congr_fun (congr_fun hc i) j
  have e : ∑ i, ∑ j, ξ i * (c i j * ξ j) = -∑ i, ∑ j, ξ i * (c i j * ξ j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h i j]
    ring
  simp only [vecDot, matVecMul, Finset.mul_sum]
  linarith

/-- Subtracting a constant skew matrix preserves uniform ellipticity, also on a subdomain. -/
theorem lldec2_sub_elliptic {U V : Set (Vec d)} (hVU : V ⊆ U) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) [IsFiniteMeasure (volume.restrict V)] {c : Mat d}
    (hc : matTranspose c = -c) : IsUniformlyElliptic V (fun z ↦ a z - c) := by
  have hm : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono_set volume hVU
  obtain ⟨hb, lam, hlam, hco⟩ := ha
  refine ⟨fun i j ↦ ((hb i j).mono_measure hm).sub (memLp_const (c i j)), lam, hlam, ?_⟩
  filter_upwards [ae_mono hm hco] with z hz ξ
  have e : matVecMul (a z - c) ξ = matVecMul (a z) ξ - matVecMul c ξ := by
    funext i
    simp [matVecMul, sub_mul]
  have e2 : vecDot ξ (matVecMul (a z) ξ - matVecMul c ξ) =
      vecDot ξ (matVecMul (a z) ξ) - vecDot ξ (matVecMul c ξ) := by
    simp [vecDot, mul_sub]
  rw [e, e2, lldec2_skew_form hc, sub_zero]
  exact hz ξ

/-- `(a p)·q` is integrable for bounded `a` and `p, q ∈ L²`. -/
theorem lldec2_integrable_form {U : Set (Vec d)} {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun z ↦ a z i j) ∞ (volume.restrict U)) {p q : Vec d → Vec d}
    (hp : ∀ i, MemLp (fun z ↦ p z i) 2 (volume.restrict U))
    (hq : ∀ i, MemLp (fun z ↦ q z i) 2 (volume.restrict U)) :
    Integrable (fun z ↦ vecDot (matVecMul (a z) (p z)) (q z)) (volume.restrict U) := by
  simp only [vecDot, matVecMul]
  refine integrable_finsetSum _ fun i _ ↦ MemLp.integrable_mul (p := 2) (q := 2) ?_ (hq i)
  exact memLp_finsetSum _ fun j _ ↦ (ha i j).mul (hp j) (r := 2)

/-- The integral over a cube is the sum of the integrals over its cells. -/
theorem lldec2_integral_cells {k l : ℤ} (hk : k ≤ l) (x : Vec d)
    (I : Finset (Fin d → ℤ)) (hI : (I : Set (Fin d → ℤ)) = cellIndex d k l) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cube x l) volume) :
    ∫ z in cube x l, f z =
      ∑ y ∈ I, ∫ z in cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k, f z := by
  obtain ⟨hdisj, hsub, hae⟩ := cube_cellPartition hk x
  have hmem (y) (hy : y ∈ I) : y ∈ cellIndex d k l := hI ▸ Finset.mem_coe.2 hy
  have hU : (⋃ y ∈ cellIndex d k l, cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k) =
      ⋃ y ∈ I, cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k := by
    rw [← hI]
    simp only [Finset.mem_coe]
  rw [setIntegral_congr_set (hae.trans (by rw [hU])),
    integral_biUnion_finset I (fun y _ ↦ (compare_cube_domain _ _).1.isOpen.measurableSet)
      (hI ▸ hdisj) fun y hy ↦ hf.mono_set (hsub y (hmem y hy))]

end LagrangianIntermittency.Decay
