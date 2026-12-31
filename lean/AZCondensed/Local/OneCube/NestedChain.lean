module

public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import AZCondensed.Local.OneCube.Nested
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderLapTransfer
import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Nested cube estimates for distributionally harmonic approximants -/

public section

open MeasureTheory Homogenization Metric InnerProductSpace
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal

namespace AZCondensed

private theorem weak_representative {d : ℕ} [NeZero d] {U : Set (Vec d)} (hU : IsOpen U)
    {u : Vec d → ℝ} (hu : MemL2On U u) (hh : IsWeaklyHarmonicOn U u) :
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict U] u ∧
      HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' U) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let f := U.indicator u
  have hf : LocallyIntegrable f volume :=
    ((memLp_indicator_iff_restrict hU.measurableSet).2 hu).locallyIntegrable (by norm_num)
  have heq : f =ᵐ[volume.restrict U] u := by
    filter_upwards [self_mem_ae_restrict hU.measurableSet] with x hx
    exact Set.indicator_of_mem hx _
  have hfw : IsWeaklyHarmonicOn U f := by
    intro φ hφ hc hs
    refine (integral_congr_ae (heq.mono fun x hx ↦ ?_)).trans (hh φ hφ hc hs)
    rw [hx]
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let W (k : ℕ) := innerRegion U (r k)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hW (k : ℕ) : IsOpen (W k) := isOpen_innerRegion hU _
  have hmono {i j : ℕ} (h : i ≤ j) : W i ⊆ W j := by
    intro x hx
    exact (closedBall_subset_closedBall (by
      dsimp [r]
      gcongr)).trans hx
  have hcover (x : Vec (m + 1)) (hx : x ∈ U) : ∃ k, x ∈ W k := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k, (closedBall_subset_ball hk).trans hball⟩
  have hw (k : ℕ) :
      ∃ w : Vec (m + 1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
        (∀ᵐ x ∂volume, x ∈ W k → w x = f x) ∧
        ∀ x ∈ W k, euclideanCoordLaplacian w x = 0 :=
    exists_contDiff_ae_eq_of_isWeaklyHarmonicOn (hW k) (hr k)
      (fun x hx ↦ (euclideanClosedBall_subset_metricClosedBall (hr k).le).trans hx) hf hfw
  choose w hwc hwa hwl using hw
  have hae : ∀ᵐ x ∂(volume : Measure (Vec (m + 1))), ∀ k, x ∈ W k → w k x = f x :=
    ae_all_iff.2 hwa
  have hagree {i j : ℕ} (hij : i ≤ j) : Set.EqOn (w j) (w i) (W i) := by
    refine eqOn_of_ae_eq_of_continuous (hW i) (hwc j).continuous (hwc i).continuous ?_
    filter_upwards [hae] with x hx hxi
    rw [hx j (hmono hij hxi), hx i hxi]
  let v : Vec (m + 1) → ℝ := fun x ↦ Filter.limUnder Filter.atTop (fun k ↦ w k x)
  have hv {k : ℕ} {x : Vec (m + 1)} (hx : x ∈ W k) : v x = w k x := by
    apply Filter.Tendsto.limUnder_eq
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop k] with j hj
    exact (hagree hj hx).symm
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hae, self_mem_ae_restrict hU.measurableSet, heq] with x hx hxu hfx
    obtain ⟨k, hk⟩ := hcover x hxu
    exact (hv hk).trans ((hx k hk).trans hfx)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := hcover x hx
    have hm : toEuc x ∈ toEuc.symm ⁻¹' W k := by simpa using hk
    have ho : IsOpen (toEuc.symm ⁻¹' W k) := (hW k).preimage toEuc.symm.continuous
    refine (harmonicAt_congr_nhds ?_).2
      (harmonicOnNhd_comp_toEuc_symm ((hwc k).of_le (by simp)) (hW k) (hwl k) _ hm)
    filter_upwards [ho.mem_nhds hm] with y hy
    exact hv hy

private theorem nested_cube_eq_ball {d : ℕ} (z : Vec d) (j : ℤ) :
    cube z j = ball z ((3 : ℝ) ^ j / 2) := by
  ext x
  rw [Prelim.mem_cube_iff_coord, mem_ball, dist_eq_norm, pi_norm_lt_iff (by positivity)]
  simp only [Pi.sub_apply, Real.norm_eq_abs, div_eq_mul_inv, mul_comm, one_mul]

private theorem ball_subset_cube_of_frontier_distance {d : ℕ} {z x : Vec d} {j : ℤ} {r : ℝ}
    (hx : x ∈ cube z j) (h : ∀ y ∈ frontier (cube z j), r ≤ Book.Ch02.vecNorm (x - y)) :
    ball x r ⊆ cube z j := by
  classical
  let R : ℝ := (3 : ℝ) ^ j / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hcube : cube z j = ball z R := nested_cube_eq_ball z j
  have hx' : ∀ i, |x i - z i| < R := by
    intro i
    have h := (pi_norm_lt_iff hR).1 (by simpa only [hcube, mem_ball, dist_eq_norm] using hx) i
    change ‖x i - z i‖ < R at h
    exact h
  intro w hw
  rw [hcube, mem_ball, dist_eq_norm, pi_norm_lt_iff hR]
  intro i
  have hi : |w i - x i| < r :=
    (norm_le_pi_norm (w - x) i).trans_lt (by simpa only [mem_ball, dist_eq_norm] using hw)
  let s : ℝ := if 0 ≤ x i - z i then 1 else -1
  let y := Function.update x i (z i + s * R)
  have hs : |s * R| = R := by
    by_cases hsign : 0 ≤ x i - z i <;> simp [s, hsign, abs_of_pos hR]
  have hy : y ∈ frontier (cube z j) := by
    rw [hcube, frontier_ball z hR.ne', mem_sphere, dist_eq_norm]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg hR.le).2
      intro k
      by_cases hk : k = i
      · subst k
        simpa [y, Pi.sub_apply] using hs.le
      · simpa [y, Pi.sub_apply, Function.update_of_ne hk] using (hx' k).le
    · have hcoord : (y - z) i = s * R := by simp [y, Pi.sub_apply]
      have h := norm_le_pi_norm (y-z) i
      rw [hcoord, Real.norm_eq_abs, hs] at h
      exact h
  have hsv : Book.Ch02.vecNorm (x-y) = R - |x i - z i| := by
    have e : x-y = Pi.single i (x i - (z i + s * R)) := by
      ext k
      by_cases hk : k = i
      · subst k
        simp [y]
      · simp [y, hk]
    rw [e]
    change ‖PiLp.single (β := fun _ : Fin d ↦ ℝ) 2 i (x i - (z i + s * R))‖ = _
    rw [PiLp.norm_single, Real.norm_eq_abs]
    by_cases hsign : 0 ≤ x i - z i
    · simp only [s, ite_eq_left hsign, one_mul, abs_of_nonneg hsign]
      rw [abs_of_nonpos (by linarith only [hx' i, le_abs_self (x i - z i)])]
      ring
    · have hs' := le_of_lt (lt_of_not_ge hsign)
      simp only [s, ite_eq_right hsign, neg_one_mul, abs_of_nonpos hs']
      rw [abs_of_nonneg (by linarith only [hx' i, neg_le_abs (x i - z i)])]
      ring
  have hgap := h y hy
  rw [hsv] at hgap
  change |w i - z i| < R
  rw [show w i - z i = (w i - x i) + (x i - z i) by ring]
  exact (abs_add_le ..).trans_lt (by linarith only [hi, hgap])

/-- Equation (3.51). On a nested chain with the stated boundary separation, harmonic approximants
give the oscillation and affine-excess estimates with their respective weights. -/
theorem nested_cube_oscillation_excess_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b : ℤ), a ≤ b → ∀ z : ℤ → Vec d,
    (∀ j ∈ Finset.Ioc a b, cube (z (j - 1)) (j - 1) ⊆ cube (z j) j) →
    (∀ j ∈ Finset.Ioc a b, ∀ x ∈ cube (z (j - 1)) (j - 1),
      ∀ y ∈ frontier (cube (z j) j), (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ (u : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemL2On (cube (z b) b) u →
    (∀ j ∈ Finset.Ioc a b, MemL2On (cube (z j) j) (v j) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (cube (z j) j) (v j)) →
    let r := fun j ↦ (3 : ℝ) ^ (-j) * normalizedL2On (cube (z j) j) (fun x ↦ u x - v j x)
    oscillationScaled a (cube (z a) a) u ≤
      C * oscillationScaled b (cube (z b) b) u + C * ∑ j ∈ Finset.Ioc a b, r j ∧
    affineExcessScaled a (cube (z a) a) u ≤
      C * (3 : ℝ) ^ (-(b - a)) * affineExcessScaled b (cube (z b) b) u +
        C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j - a)) * r j := by
  obtain ⟨C, hC, hchain⟩ := Local.OneCube.exists_nestedCube_oscillation_excess d
  refine ⟨C, hC, ?_⟩
  intro a b hab z hsub hsep u v hu hv r
  let D := fun j ↦ cube (z j) j
  have hnest (j k : ℤ) (hj : a ≤ j) (hjk : j ≤ k) (hk : k ≤ b) : D j ⊆ D k := by
    induction k, hjk using Int.leInduction with
    | base => exact Set.Subset.rfl
    | succ k hjk ih =>
      have h := hsub (k+1) (Finset.mem_Ioc.2 ⟨by omega, hk⟩)
      simp only [add_sub_cancel_right] at h
      exact (ih (by omega)).trans h
  have hrep (j : ℤ) : ∃ w : Vec d → ℝ, j ∈ Finset.Ioc a b →
      w =ᵐ[volume.restrict (D j)] v j ∧ HarmonicOnNhd (w ∘ toEuc.symm) (toEuc '' D j) := by
    classical
    by_cases hj : j ∈ Finset.Ioc a b
    · have ho : IsOpen (D j) := by dsimp [D]; rw [nested_cube_eq_ball]; exact isOpen_ball
      obtain ⟨w, hw, hwh⟩ := weak_representative ho (hv j hj).1 (hv j hj).2
      exact ⟨w, fun _ ↦ ⟨hw, hwh⟩⟩
    · exact ⟨v j, fun h ↦ False.elim (hj h)⟩
  choose w hw using hrep
  have hr (j : ℤ) (hj : j ∈ Finset.Ioc a b) :
      (3 : ℝ) ^ (-j) * normalizedL2On (D j) (fun x ↦ u x - w j x) = r j := by
    congr 1
    apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
    exact (hw j hj).1.mono fun x hx ↦ by rw [hx]
  have h := hchain a b hab z hnest
    (fun j haj hjb x hx ↦ ball_subset_cube_of_frontier_distance
      (hsub j (Finset.mem_Ioc.2 ⟨haj, hjb⟩) hx)
      (hsep j (Finset.mem_Ioc.2 ⟨haj, hjb⟩) x hx))
    u hu w (fun j haj hjb ↦ by
      have hj := Finset.mem_Ioc.2 ⟨haj, hjb⟩
      exact ⟨(hv j hj).1.ae_eq (hw j hj).1.symm, (hw j hj).2⟩)
  dsimp only at h
  change _ ≤ C * _ + C * (∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-j) *
    normalizedL2On (D j) (fun x ↦ u x - w j x)) ∧ _ ≤ C * _ * _ +
      C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j-a)) * ((3 : ℝ) ^ (-j) *
        normalizedL2On (D j) (fun x ↦ u x - w j x)) at h
  have hrw : (∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j-a)) * ((3 : ℝ) ^ (-j) *
      normalizedL2On (D j) (fun x ↦ u x - w j x))) =
        ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j-a)) * r j :=
    Finset.sum_congr rfl fun j hj ↦ congrArg (_ * ·) (hr j hj)
  rwa [Finset.sum_congr rfl hr, hrw] at h

end AZCondensed
