module

public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Root.Defs.Canonical
import AnomalousScaling.Root.Near.Family
import AnomalousScaling.Prelim.Perturb.Weighted
import AnomalousScaling.Prelim.Perturb.FamilySummable
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Weighted.TransferB.Fields
import Mathlib.Tactic.Linarith

/-!
# Changing the gauge and comparator on a top cube

The estimate in AZ, sections/07-root.tex:452.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem countBC_cube_shift [NeZero d] (W : Window d) {a : CoeffField d}
    (ha : IsUniformlyElliptic W.carrier a) {H : Mat d} (hH : matTranspose H = -H)
    {s σ τ ϑ : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 32) (hσ : 0 < σ) (hτ : 0 < τ)
    (hϑ : |τ / σ - 1| ≤ ϑ) (hϑ' : ϑ ≤ 1 / 4) :
    let E := homogErrorS s (W.rot : Mat d) W.centre W.scale a σ
    let θ := σ⁻¹ * matrixOperatorNorm H
    homogErrorS s (W.rot : Mat d) W.centre W.scale (fun x ↦ a x + H) τ ≤
      Real.sqrt 5 * (1 + θ) * E + (Real.sqrt 5 * θ + 2 * ϑ) := by
  intro E θ
  let R : Mat d := W.rot
  let A := subcubeFamily R W.centre W.scale
  let w := scaleWeight s W.scale
  have hf : W.cubeFamily .cor = A := by
    funext k
    unfold Window.cubeFamily A subcubeFamily
    by_cases hk : k ≤ W.scale
    · rw [ite_eq_left hk]
      ext Q
      constructor
      · rintro ⟨x, ⟨_, z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, ⟨hk, z, hz, rfl⟩, rfl⟩
    · rw [ite_eq_right hk]
      ext Q
      constructor
      · rintro ⟨x, ⟨h, _, _, _⟩, _⟩
        exact (hk h).elim
      · exact False.elim
  have hA : IsWeightedFamily A w := by
    rw [← hf]
    exact W.isWeightedFamily .cor hs hs'
  have hsub : ∀ k, ∀ P ∈ A k, P ⊆ W.carrier := by
    intro k P hP
    by_cases hk : k ≤ W.scale
    · change P ∈ subcubeFamily R W.centre W.scale k at hP
      rw [subcubeFamily, ite_eq_left hk] at hP
      obtain ⟨z, hz, rfl⟩ := hP
      exact perturb_subcube_subset R W.centre hk hz
    · change P ∈ subcubeFamily R W.centre W.scale k at hP
      rw [subcubeFamily, ite_eq_right hk] at hP
      exact hP.elim
  have hsum : ∑' k, w k = 1 := by
    let f (n : ℕ) := W.scale - (n : ℤ)
    have hfi : Function.Injective f := by intro n m h; dsimp [f] at h; omega
    have hsupp : ∀ k ∉ Set.range f, w k = 0 := by
      intro k hk
      have h' : ¬ k ≤ W.scale := fun hle ↦ hk ⟨(W.scale - k).toNat, by
        dsimp only [f]
        omega⟩
      exact ite_eq_right h'
    rw [← hfi.tsum_eq (show Function.support w ⊆ Set.range f from
      fun x hx ↦ not_not.mp fun h ↦ hx (hsupp x h))]
    have hterm (n : ℕ) : w (f n) = Homogenization.geometricWeight s 2 n := by
      have hle : f n ≤ W.scale := sub_le_self _ (Int.natCast_nonneg n)
      change scaleWeight s W.scale (f n) = _
      rw [scaleWeight, ite_eq_left hle]
      simp only [f, sub_sub_cancel, Int.cast_natCast, Homogenization.geometricWeight, Homogenization.geometricDiscount]
      rw [show -(2 * s) = -s * 2 by ring]
      rfl
    exact (tsum_congr hterm).trans (tsum_geometricWeight_eq_one (mul_pos hs two_pos))
  have : IsFiniteMeasure (volume.restrict W.carrier) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain W.rot.2 W.centre W.scale).2.1.measure_lt_top.ne
  have hb := ha.add_constant_skew hH
  rw [homogErrorS_eq_familyError W.rot.2 hb hs hτ]
  have h := familyError_add_constant_skew ha hA hsub hH hσ hτ hϑ hϑ'
  rw [hsum, Real.sqrt_one, one_mul, ← homogErrorS_eq_familyError W.rot.2 ha hs hσ] at h
  exact h

/-- The canonical field on a plus top cube is controlled by the usual
cube-centred error and the difference of the two skew averages. -/
theorem canonicalPlus_top_shift [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (V : Window d) (L : ℤ) (x : Vec d) (hx : x ∈ V.family .plus (V.scale + 2))
    (ω : ℤ → ShellField d) {s σ τ ϑ : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 32)
    (hσ : 0 < σ) (hτ : 0 < τ) (hϑ : |τ / σ - 1| ≤ ϑ) (hϑ' : ϑ ≤ 1 / 4) :
    let R : Mat d := V.rot
    let i := V.scale + 2
    let H := rootCutoffShift ν R x i L ω
    let H' := volumeAverageMat V.bigCube (fun z ↦ coeffField ν L ω z - coeffField ν V.scale ω z)
    let θ := σ⁻¹ * matrixOperatorNorm (H - H')
    let E := homogErrorS s R x i (fun z ↦ coeffField ν L ω z - H) σ
    homogErrorS s R x i (canonicalField ν V L .plus ω) τ ≤
      Real.sqrt 5 * (1 + θ) * E + (Real.sqrt 5 * θ + 2 * ϑ) := by
  intro R i H H' θ E
  obtain ⟨_, ⟨z, hz⟩, _⟩ := hx
  let W : Window d := ⟨V.rot, x, i, ⟨fun j ↦ 9 * z j, by
    rw [hz]
    change (3 : ℝ) ^ (V.scale + 2) • _ = (3 : ℝ) ^ (V.scale + 2 - 2) • _
    rw [add_sub_cancel_right, zpow_add₀ three_ne_zero]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    norm_num
    ring⟩⟩
  have avg_skew (Q : Set (Vec d)) (hQ : MeasurableSet Q) (m : ℤ) :
      matTranspose (volumeAverageMat Q (fun y ↦ coeffField ν L ω y - coeffField ν m ω y)) =
        -volumeAverageMat Q (fun y ↦ coeffField ν L ω y - coeffField ν m ω y) := by
    refine AnomalousScaling.Weighted.matTranspose_volumeAverageMat_of_skew hQ fun y _ ↦ ?_
    ext j k
    have hL := coeffField_add_swap ν L ω y j k
    have hm := coeffField_add_swap ν m ω y j k
    change coeffField ν L ω y k j - coeffField ν m ω y k j =
      -(coeffField ν L ω y j k - coeffField ν m ω y j k)
    linarith only [hL, hm]
  have hH : matTranspose H = -H := by
    by_cases h : i ≤ L
    · simpa only [H, rootCutoffShift, ite_eq_left h] using
        avg_skew (rotCube R x i) (rotCube_isDomain V.rot.2 x i).1.measurableSet i
    · simp [H, rootCutoffShift, h, matTranspose]
  have hH' : matTranspose H' = -H' :=
    avg_skew V.bigCube (rotCube_isDomain V.rot.2 V.centre _).1.measurableSet V.scale
  have hskew : matTranspose (H - H') = -(H - H') := by
    change Matrix.transpose (H - H') = -(H - H')
    rw [Matrix.transpose_sub, show H.transpose = -H from hH, show H'.transpose = -H' from hH']
    abel
  have h := countBC_cube_shift W (rootAdjusted_elliptic hν V.rot.2 x i L ω)
    hskew hs hs' hσ hτ hϑ hϑ'
  have he : (fun y ↦ coeffField ν L ω y - H + (H - H')) = canonicalField ν V L .plus ω := by
    funext y
    change coeffField ν L ω y - H + (H - H') = coeffField ν L ω y - H'
    abel
  rwa [he] at h

end AnomalousScaling.Root
