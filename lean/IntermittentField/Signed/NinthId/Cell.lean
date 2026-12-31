module

public import IntermittentField.Signed.NinthId.Sel
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import AnomalousScaling.Prelim.Shared.Subdivision

/-!
# Identification of `T_{A_*} e`: `u⁰_0[e]` constant on `A_*` gives `𝔹^{(0,0)}_{A_*} e = 0`

`sections/07-inviscid.tex:300-301`. The entry `(i, k)` of `inviscidCellMatrix 0 0 (-2) ω` is the average over `A_*` of
the difference of `u⁰_0[e_k]` at the two faces normal to `e_i`. For `e = ∑ e_k e_k'` and `u⁰_0` linear in `ξ`,
`(𝔹 e)_i` is the average of `u⁰_0[e]` at the opposite faces; `u⁰_0[e]` is continuous and constant on `A_*`, so
constant on its closure, which contains the faces: the difference vanishes.
-/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

/-- The points of the two faces `x_i = ±3^n/2` above `x ∈ □_n` lie in the closure of `□_n`. -/
theorem cnid_update_mem_closure [NeZero d] {n : ℤ} {x : Vec d} (hx : x ∈ cube (0 : Vec d) n) (i : Fin d)
    {s : ℝ} (hs : |s| ≤ (3 : ℝ) ^ n / 2) : Function.update x i s ∈ closure (cube (0 : Vec d) n) := by
  have hcube : cube (0 : Vec d) n = Set.pi univ fun _ ↦ Ioo (-((3 : ℝ) ^ n / 2)) ((3 : ℝ) ^ n / 2) := by
    ext y
    rw [Root.rootNear_mem_cube_iff]
    simp [abs_lt]
  rw [hcube] at hx ⊢
  rw [closure_pi_set]
  intro k _
  rw [closure_Ioo (by have : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n; linarith)]
  by_cases hk : k = i
  · subst hk
    simpa [abs_le] using hs
  · simp only [Function.update_of_ne hk]
    exact Ioo_subset_Icc_self (hx k (mem_univ k))

/-- **`𝔹^{(0,0)}_{A_*} e = 0` when `u⁰_0[e]` is constant on `A_*`** (deterministic part). -/
theorem cnid_cellMatrix_det [NeZero d] (e : Vec d) (ω : ℤ → ShellField d)
    (hlim : ∀ ξ : Vec d, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω))
    (hlin : ∀ ξ : Vec d, inviscidSolution 0 ξ ω = ∑ k, ξ k • inviscidSolution 0 (Pi.single k 1) ω)
    {a : ℝ} (ha : ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a) :
    inviscidCellMatrix 0 0 (-2) ω *ᵥ e = 0 := by
  set A : Set (Vec d) := cube (0 : Vec d) (-2) with hAdef
  have hAd := cube_isDomain (d := d) 0 (-2)
  have hclos : ∀ p ∈ closure A, inviscidSolution 0 e ω p = a := fun p hp ↦
    closure_minimal (fun x hx ↦ ha x hx) (isClosed_eq (hlim e).1 continuous_const) hp
  funext i
  simp only [Matrix.mulVec, dotProduct, inviscidCellMatrix, Matrix.of_apply, Pi.zero_apply]
  set g : Fin d → Vec d → ℝ := fun k x ↦ inviscidSolution 0 (Pi.single k 1) ω
      (Function.update x i (((0 : Vec d) i) + (3 : ℝ) ^ (-2 : ℤ) / 2)) -
    inviscidSolution 0 (Pi.single k 1) ω (Function.update x i (((0 : Vec d) i) - (3 : ℝ) ^ (-2 : ℤ) / 2)) with hg
  have hgc : ∀ k, Continuous (g k) := fun k ↦
    ((hlim (Pi.single k 1)).1.comp (continuous_id.update i continuous_const)).sub
      ((hlim (Pi.single k 1)).1.comp (continuous_id.update i continuous_const))
  have hgi : ∀ k, IntegrableOn (g k) A := fun k ↦
    ((hgc k).continuousOn.integrableOn_compact hAd.2.1.isCompact_closure).mono_set subset_closure
  have hc : (0 : ℝ) < (3 : ℝ) ^ (-2 : ℤ) / 2 := by positivity
  have h0 : ∀ x ∈ A, ∑ k, e k * g k x = 0 := fun x hx ↦ by
    have h1 := hclos _ (cnid_update_mem_closure hx i (s := ((0 : Vec d) i) + (3 : ℝ) ^ (-2 : ℤ) / 2)
      (by rw [Pi.zero_apply, zero_add]; exact (abs_of_pos hc).le))
    have h2 := hclos _ (cnid_update_mem_closure hx i (s := ((0 : Vec d) i) - (3 : ℝ) ^ (-2 : ℤ) / 2)
      (by rw [Pi.zero_apply, zero_sub, abs_neg]; exact (abs_of_pos hc).le))
    rw [hlin e] at h1 h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    simp only [hg, mul_sub, Finset.sum_sub_distrib]
    rw [h1, h2]; ring
  change ∑ k, (_ * volumeAverage A (g k)) * e k = 0
  have key : ∑ k, e k * volumeAverage A (g k) = 0 := by
    have h1 : ∑ k, e k * volumeAverage A (g k) = volumeAverage A (fun x ↦ ∑ k, e k * g k x) := by
      simp only [volumeAverage]
      rw [integral_finsetSum _ (fun k _ ↦ (hgi k).const_mul (e k))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]; ring
    rw [h1]
    simp only [volumeAverage]
    rw [setIntegral_congr_fun hAd.1.measurableSet h0]
    simp
  rw [show ∀ c : ℝ, ∑ k, (c * volumeAverage A (g k)) * e k = c * ∑ k, e k * volumeAverage A (g k) from
    fun c ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, key, mul_zero]

/-- **`𝔹^{(0,0)}_{A_*} e = 0` when `u⁰_0[e]` is constant on `A_*`** (`sections/07-inviscid.tex:300-301`): for every
small-`γ` rotation-invariant shell model and every `e`, almost surely, if `u⁰_0[e]` is constant on `A_*` then
`inviscidCellMatrix 0 0 (-2) ω e = 0`. -/
theorem cnid_cellMatrix_of_const (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e : Vec d, ∀ᵐ ω ∂M.P.toMeasure,
        (∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a) →
          inviscidCellMatrix 0 0 (-2) ω *ᵥ e = 0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hsel⟩ := cnid_selection d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e ↦ ?_⟩
  filter_upwards [hsel γ hγ hle M hM hrot] with ω hω ⟨a, ha⟩
  exact cnid_cellMatrix_det e ω hω.1 hω.2 ha

end IntermittentField
