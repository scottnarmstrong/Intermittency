module

public import AnomalousScaling.Root.Defs.Windows
public import AnomalousScaling.Root.Defs.Sigma
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.Prelim.CountGeo.Paths
import Algsuperdiff.Assumptions.ShellField.J2Observable
import AnomalousScaling.Root.ExpB.RotatedChildren
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # The test families of cubes in the inverse ellipticity expansion -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Frozen.Assumptions.ShellField
open scoped ENNReal Pointwise

namespace AnomalousScaling.Root

/-- At the root level, the (3^c)-lattice allows only a bounded number of near cubes. -/
theorem root_nearCentres_card_at_scale (d : ℕ) :
    ∃ B : ℕ, ∀ (V : Window d) (S : Finset (Vec d)),
      (∀ x ∈ S, ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ V.scale • fun i ↦ (z i : ℝ)) →
      (∀ x ∈ S, V.IsNear (rotCube (V.rot : Mat d) x (V.scale + 1))) →
      S.card ≤ B := by
  let A := rho2 d * Real.sqrt d + 2
  let K : ℕ := ⌈A⌉₊
  refine ⟨(2 * K) ^ d, ?_⟩
  intro V S hlattice hnear
  let b := (3 : ℝ) ^ V.scale
  have hb : 0 < b := zpow_pos three_pos _
  have hK : A ≤ K := Nat.le_ceil _
  let a (i : Fin d) := V.centre i / b - K
  let box : Set (Fin d → ℤ) := {z | ∀ i, a i < z i ∧ (z i : ℝ) < a i + (2 * K : ℕ)}
  let f (z : Fin d → ℤ) : Vec d := b • fun i ↦ (z i : ℝ)
  obtain ⟨hfin, hcard⟩ := FirstOrder.fo_finite_ncard_intBox a (2 * K)
  have hsub : (↑S : Set (Vec d)) ⊆ f '' box := by
    intro x hx
    obtain ⟨z, rfl⟩ := hlattice x hx
    refine ⟨z, ?_, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ := hnear _ hx
    rw [show matVecMul (V.rot : Mat d) u - matVecMul (V.rot : Mat d) v =
      matVecMul (V.rot : Mat d) (u - v) from (Matrix.mulVec_sub _ _ _).symm,
      vecNorm_matVecMul_orthogonal V.rot.2] at huv
    have hu' := mem_cube_iff_norm_sub_lt.1 hu
    have hv' := mem_cube_iff_norm_sub_lt.1 hv
    rw [zpow_add_one₀ three_ne_zero] at hu'
    intro i
    have h₁ := (norm_le_pi_norm (u - f z) i).trans_lt hu'
    have h₂ := (norm_le_pi_norm (v - V.centre) i).trans_lt hv'
    have h₃ := (norm_le_pi_norm (u - v) i).trans_lt ((norm_vec_le_vecNorm _).trans_lt huv)
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h₁ h₂ h₃
    change -(b * 3 / 2) < u i - b * z i ∧ u i - b * z i < b * 3 / 2 at h₁
    change -(b / 2) < v i - V.centre i ∧ v i - V.centre i < b / 2 at h₂
    have hbound : -(A * b) < b * z i - V.centre i ∧ b * z i - V.centre i < A * b := by
      dsimp only [A]
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
    have hK' := mul_le_mul_of_nonneg_right hK hb.le
    have hdiv := div_mul_cancel₀ (V.centre i) hb.ne'
    change V.centre i / b - K < z i ∧ (z i : ℝ) < V.centre i / b - K + (2 * K : ℕ)
    push_cast
    constructor <;> apply lt_of_mul_lt_mul_right _ hb.le <;>
      simp only [add_mul, sub_mul, hdiv] <;>
      linarith only [hbound.1, hbound.2, hK', hdiv]
  rw [← Set.ncard_coe_finset]
  exact ((Set.ncard_le_ncard hsub (hfin.image f)).trans (Set.ncard_image_le hfin)).trans hcard

/-- The scale of `𝒫_l` in the proof at 07:321. -/
@[expose] def rootTestScale (c l : ℤ) : ℤ := if l < c then l else l + 1

/-- The centres of `𝒫_l` in the proof at 07:321. -/
@[expose] noncomputable def rootTestCentres {d : ℕ} (c l : ℤ)
    (Q : Finset (Vec d)) : Finset (Vec d) := by
  classical
  exact if l < c then Q.biUnion (fun x ↦
    (childCubes (originCube d (l + 1))).image fun U ↦ x + triadicCubeShift U) else Q

theorem rootTestCentres_card_le {d : ℕ} (c l : ℤ) (Q : Finset (Vec d)) :
    (rootTestCentres c l Q).card ≤ 3 ^ d * Q.card := by
  classical
  unfold rootTestCentres
  split
  · refine (Finset.card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _x ∈ Q, (3 ^ d : ℕ) := Finset.sum_le_sum fun _ _ ↦
        Finset.card_image_le.trans_eq (childCubes_card _)
      _ = _ := by simp [Nat.mul_comm]
  · exact Nat.le_mul_of_pos_left _ (by positivity)

theorem rootTestCentres_mem_lattice_below {d : ℕ} {c l : ℤ} (hl : l < c)
    {Q : Finset (Vec d)} (hQ : ∀ x ∈ Q, ∃ z : Fin d → ℤ,
      x = (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) {y : Vec d} (hy : y ∈ rootTestCentres c l Q) :
    ∃ z : Fin d → ℤ, y = (3 : ℝ) ^ l • fun i ↦ (z i : ℝ) := by
  classical
  simp only [rootTestCentres, ite_eq_left hl, Finset.mem_biUnion, Finset.mem_image] at hy
  obtain ⟨x, hx, U, hU, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hQ x hx
  have hscale : U.scale = l := by
    have h := child_scale_of_mem_childCubes hU
    change U.scale = l + 1 - 1 at h
    omega
  refine ⟨z + U.index, ?_⟩
  ext i
  simp only [triadicCubeShift, cubeScaleFactor, hscale, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_add]
  ring

/-- The normalized inverse ellipticity at level `l` of a cube at scale `m`. -/
@[expose] noncomputable def rootInverseEllipticity {d : ℕ} [NeZero d] (M : ABKModel d)
    (R : Mat d) (x : Vec d) (l m L : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal ((Annealed.sigmaBar M l : ℝ) *
    (lowerEllipticity (1 / 8) (.finite 2) R x m (coeffField M.nu L ω))⁻¹)

/-- Subdivision below the root bounds the parent maximum by the test maximum (07:319–323). -/
theorem root_inverseEllipticity_test_le {d : ℕ} [NeZero d] (M : ABKModel d)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c l L : ℤ)
    (Q : Finset (Vec d)) (ω : ℤ → ShellField d) :
    (⨆ x : Q, rootInverseEllipticity M R x l (l + 1) L ω) ≤
      ENNReal.ofReal (1 + (3 : ℝ) ^ d) *
        ⨆ x : rootTestCentres c l Q, rootInverseEllipticity M R x l (rootTestScale c l) L ω := by
  classical
  by_cases hl : l < c
  · rw [rootTestScale, ite_eq_left hl]
    refine iSup_le fun x ↦ ?_
    let a := coeffField M.nu L ω
    have ha := coeffField_isUniformlyElliptic M.nu_pos L ω (rotCube_isDomain hR x (l + 1)).2.1
    have hp := root_lowerEllipticity_inv_le_children hR ha
    let S := childCubes (originCube d (l + 1))
    let f (U : TriadicCube d) := (lowerEllipticity (1 / 8) (.finite 2) R
      (x + triadicCubeShift U) U.scale a)⁻¹
    change _ ≤ (1 + (3 : ℝ) ^ d) * finsetSupReal S f at hp
    obtain ⟨U, hU, hmax⟩ : ∃ U ∈ S, f U = finsetSupReal S f := by
      have hS : (↑S : Set (TriadicCube d)).Nonempty := childCubes_nonempty _
      exact (hS.image f).csSup_mem (S.finite_toSet.image f)
    have hscale : U.scale = l := by
      have h := child_scale_of_mem_childCubes hU
      change U.scale = l + 1 - 1 at h
      omega
    let y : Vec d := x + triadicCubeShift U
    have hy : y ∈ rootTestCentres c l Q := by
      rw [rootTestCentres, ite_eq_left hl]
      exact Finset.mem_biUnion.2 ⟨x, x.property, Finset.mem_image.2 ⟨U, hU, rfl⟩⟩
    refine le_trans ?_ (mul_le_mul_right (le_iSup_of_le ⟨y, hy⟩ le_rfl) _)
    rw [← hmax] at hp
    unfold rootInverseEllipticity
    have hs : 0 ≤ (Annealed.sigmaBar M l : ℝ) := (Annealed.sigmaBar M l).2.le
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left hp hs
    dsimp only [f] at hh
    rw [hscale] at hh
    simpa only [y, mul_left_comm (1 + (3 : ℝ) ^ d)] using hh
  · rw [rootTestScale, ite_eq_right hl]
    have hQ : rootTestCentres c l Q = Q := by rw [rootTestCentres, ite_eq_right hl]
    rw [hQ]
    exact le_mul_of_one_le_left' (by simp)

end AnomalousScaling.Root
