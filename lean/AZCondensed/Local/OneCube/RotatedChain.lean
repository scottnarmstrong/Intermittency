module

public import AZCondensed.Frozen.Defs.rotCube
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
import AZCondensed.Local.OneCube.NestedChain
import AZCondensed.Local.OneCube.NestedGeometry
import AZCondensed.Frozen.rotCube_isDomain
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! # Nested cube oscillation and affine excess for arbitrary orientations -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal

namespace AZCondensed

open Local.OneCube

private theorem concentric_axis_frontier_gap {d : ℕ} (z : Vec d) (j : ℤ)
    {x y : Vec d} (hx : x ∈ cube z (j-1)) (hy : y ∈ frontier (cube z j)) :
    (3 : ℝ) ^ (j-2) ≤ Book.Ch02.vecNorm (x-y) := by
  by_contra! h
  have hp : (3 : ℝ) ^ (j-1) = (3 : ℝ) ^ j / 3 := by
    rw [zpow_sub₀ three_pos.ne', zpow_one]
  have hp' : (3 : ℝ) ^ (j-2) = (3 : ℝ) ^ j / 9 := by
    rw [zpow_sub₀ three_pos.ne']
    norm_num
  have hh : y ∈ cube z j := by
    apply Prelim.mem_cube_iff_coord.2
    intro i
    have h₁ := Prelim.mem_cube_iff_coord.1 hx i
    have h₂ := (norm_le_pi_norm (x-y) i).trans_lt ((norm_le_vecNorm (x-y)).trans_lt h)
    change |x i - y i| < _ at h₂
    have h₃ := abs_add_le (y i-x i) (x i-z i)
    rw [sub_add_sub_cancel, abs_sub_comm (y i) (x i)] at h₃
    rw [hp] at h₁
    rw [hp'] at h₂
    linarith only [h₁, h₂, h₃, show 0 < (3 : ℝ) ^ j by positivity]
  exact hy.2 ((Model.cube_isDomain z j).1.interior_eq.symm ▸ hh)

private theorem shifted_Ioc_sum_le (a b k : ℤ) (hk : 0 ≤ k) (p : ℤ → ℝ)
    (hp : ∀ j, 0 ≤ p j) :
    ∑ i ∈ Finset.Ioc (a+k) (b-k), p (i+k) ≤ ∑ j ∈ Finset.Ioc a b, p j := by
  classical
  calc
    _ = ∑ j ∈ Finset.Ioc (a+2*k) b, p j := by
      apply Finset.sum_bij (fun i _ ↦ i+k)
      · intro i hi
        have h := Finset.mem_Ioc.1 hi
        exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
      · intro i _ j _ h
        omega
      · intro j hj
        have h := Finset.mem_Ioc.1 hj
        exact ⟨j-k, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
      · intros
        rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ by
        have h := Finset.mem_Ioc.1 hj
        exact Finset.mem_Ioc.2 ⟨by omega, h.2⟩)
      (fun j _ _ ↦ hp j)

/-- The nested-cube estimate of Section 3.8 for independently oriented cubes. A concentric chain at
a fixed dimensional scale offset transfers the axis-aligned estimate. -/
theorem nested_rotCube_oscillation_excess_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b : ℤ), a ≤ b →
    ∀ (R : ℤ → Matrix.orthogonalGroup (Fin d) ℝ) (z : ℤ → Vec d),
    (∀ j ∈ Finset.Ioc a b, rotCube (R (j - 1)).1 (z (j - 1)) (j - 1) ⊆ rotCube (R j).1 (z j) j) →
    (∀ j ∈ Finset.Ioc a b, ∀ x ∈ rotCube (R (j - 1)).1 (z (j - 1)) (j - 1),
      ∀ y ∈ frontier (rotCube (R j).1 (z j) j), (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ (u : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemL2On (rotCube (R b).1 (z b) b) u →
    (∀ j ∈ Finset.Ioc a b, MemL2On (rotCube (R j).1 (z j) j) (v j) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (rotCube (R j).1 (z j) j) (v j)) →
    let r := fun j ↦ (3 : ℝ) ^ (-j) * normalizedL2On (rotCube (R j).1 (z j) j) (fun x ↦ u x - v j x)
    oscillationScaled a (rotCube (R a).1 (z a) a) u ≤
      C * oscillationScaled b (rotCube (R b).1 (z b) b) u + C * ∑ j ∈ Finset.Ioc a b, r j ∧
    affineExcessScaled a (rotCube (R a).1 (z a) a) u ≤
      C * (3 : ℝ) ^ (-(b - a)) * affineExcessScaled b (rotCube (R b).1 (z b) b) u +
        C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j - a)) * r j := by
  obtain ⟨C₀, hC₀, hchain⟩ := nested_cube_oscillation_excess_le d
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (Real.sqrt (d : ℝ)) (by norm_num : (1 : ℝ) < 3)
  let k : ℤ := (q : ℤ) + 2
  have hk : 0 ≤ k := by dsimp [k]; exact add_nonneg (Int.natCast_nonneg _) (by norm_num)
  have hk' : Real.sqrt (d : ℝ) ≤ (3 : ℝ) ^ (k-2) := by
    simpa only [k, add_sub_cancel_right, zpow_natCast] using hq.le
  let p : ℝ := 1 + (d : ℝ) / 2
  let A := (3 : ℝ) ^ (p * (k : ℝ))
  let H := (3 : ℝ) ^ (2*k)
  let C := max 1 C₀ * A ^ 2 * H
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hA : 1 ≤ A := Real.one_le_rpow (by norm_num) (mul_nonneg hp (by exact_mod_cast hk))
  have hH : 1 ≤ H := one_le_zpow₀ (by norm_num) (by omega)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : A ^ 2 * H ≤ C := by
    have h : 0 ≤ A ^ 2 * H := by positivity
    simpa only [C, mul_assoc] using le_mul_of_one_le_left h (le_max_left (1 : ℝ) C₀)
  have hC₂ : A ^ 2 * C₀ * H ≤ C := by
    dsimp [C]
    rw [mul_comm (A ^ 2) C₀]
    gcongr
    exact le_max_right _ _
  refine ⟨C, hC, ?_⟩
  intro a b hab R z hsub hsep u v hu hv r
  let D := fun j : ℤ ↦ rotCube (R j).1 (z j) j
  let x := matVecMul (R a).1 (z a)
  let W := fun j : ℤ ↦ cube x j
  have hnest {j l : ℤ} (hj : a ≤ j) (hjl : j ≤ l) (hl : l ≤ b) : D j ⊆ D l := by
    induction l, hjl using Int.leInduction with
    | base => exact Set.Subset.rfl
    | succ l hjl ih =>
      have h := hsub (l+1) (Finset.mem_Ioc.2 ⟨by omega, hl⟩)
      simp only [add_sub_cancel_right] at h
      exact (ih (by omega)).trans h
  have hDv (j : ℤ) : (volume (D j)).toReal = ((3 : ℝ) ^ j) ^ d :=
    rotCube_volume_toReal (R j) (z j) j
  have hWv (j : ℤ) : (volume (W j)).toReal = ((3 : ℝ) ^ j) ^ d := Prelim.volume_cube_toReal _ _
  have hDom (j : ℤ) : IsOpen (D j) ∧ Bornology.IsBounded (D j) :=
    rotCube_isDomain (R j).2 (z j) j
  have hx : x ∈ D a := rotCube_centre_mem (R a) _ _
  have hr (j : ℤ) : 0 ≤ r j := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  let M := fun (i : ℤ) (S : Set (Vec d)) ↦ oscillationScaled i S u
  let E := fun (i : ℤ) (S : Set (Vec d)) ↦ affineExcessScaled i S u
  let weight := fun j : ℤ ↦ (3 : ℝ) ^ (-(j-a))
  have hsum : 0 ≤ ∑ j ∈ Finset.Ioc a b, r j := Finset.sum_nonneg fun j _ ↦ hr j
  have hesum : 0 ≤ ∑ j ∈ Finset.Ioc a b, weight j * r j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by dsimp [weight]; positivity) (hr j)
  have hM : 0 ≤ M b (D b) := oscillationScaled_nonneg _ _ _
  have hE : 0 ≤ E b (D b) := mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)
  change M a (D a) ≤ C * M b (D b) + C * (∑ j ∈ Finset.Ioc a b, r j) ∧
    E a (D a) ≤ C * weight b * E b (D b) + C * ∑ j ∈ Finset.Ioc a b, weight j * r j
  by_cases hshort : b - a ≤ 2*k
  · obtain ⟨_, hm, he⟩ := cube_scaled_restriction (hDv a) (hDv b) (hnest le_rfl hab le_rfl)
      (hDom b).1 (hDom b).2 hu
    have hc : (3 : ℝ) ^ (p * ((b-a : ℤ) : ℝ)) ≤ A ^ 2 := by
      dsimp [A]
      rw [← Real.rpow_mul_natCast three_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h : ((b-a : ℤ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hshort
      norm_num only [Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left h hp).trans_eq (by ring)
    have hh : 1 ≤ H * weight b := by
      dsimp [H, weight]
      rw [← zpow_add₀ three_pos.ne']
      exact one_le_zpow₀ (by norm_num) (by omega)
    have hCsmall := mul_le_mul_of_nonneg_right hC₁ (by dsimp [weight]; positivity : 0 ≤ weight b)
    have hA₂ : 0 ≤ A ^ 2 := sq_nonneg A
    refine ⟨hm.trans ?_, he.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_right
        (hc.trans ((le_mul_of_one_le_right hA₂ hH).trans hC₁)) hM).trans
        (le_add_of_nonneg_right (mul_nonneg hC.le hsum))
    · have hCw : A ^ 2 ≤ C * weight b := by
        exact (le_mul_of_one_le_right hA₂ hh).trans (by simpa only [mul_assoc] using hCsmall)
      exact (mul_le_mul_of_nonneg_right (hc.trans hCw) hE).trans
        (le_add_of_nonneg_right (mul_nonneg hC.le hesum))
  have hkouter : Real.sqrt (d : ℝ) ≤ (3 : ℝ) ^ k :=
    hk'.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hstart : D a ⊆ W (a+k) := rotCube_subset_wider_cube (R a) (z a) a k hkouter
  have hfit {i : ℤ} (hi : a+k ≤ i) (hio : i ≤ b-k) : W i ⊆ D (i+k) := by
    have hai : a ≤ i+k-1 := by dsimp [k] at hi ⊢; omega
    have hib : i+k ≤ b := by omega
    have hj : i+k ∈ Finset.Ioc a b := Finset.mem_Ioc.2 ⟨by omega, hib⟩
    exact cube_subset_of_euclidean_boundary_gap (hDom (i+k)).1
      (hnest le_rfl (by omega) hib hx) i k hk' (hsep (i+k) hj x (hnest le_rfl hai (by omega) hx))
  have htop : W (b-k) ⊆ D b := by
    simpa only [sub_add_cancel] using hfit (i := b-k) (by omega) le_rfl
  have htMem : MemL2On (W (b-k)) u := hu.mono_measure (Measure.restrict_mono htop le_rfl)
  let w := fun i : ℤ ↦ v (i+k)
  have hw (i : ℤ) (hi : i ∈ Finset.Ioc (a+k) (b-k)) :
      MemL2On (W i) (w i) ∧ IsWeaklyHarmonicOn (W i) (w i) := by
    have h := Finset.mem_Ioc.1 hi
    have h' := hv (i+k) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)
    have hfit' := hfit h.1.le h.2
    exact ⟨h'.1.mono_measure (Measure.restrict_mono hfit' le_rfl), h'.2.mono hfit'⟩
  have hsMem : MemL2On (W (a+k)) u := htMem.mono_measure (Measure.restrict_mono
    ((Prelim.cube_subset_cube_iff (by omega : a+k ≤ b-k) x x).2 (by
      rw [sub_self, norm_zero, mul_zero]
      exact sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num) (by omega)))) le_rfl)
  obtain ⟨_, hm₁, he₁⟩ := cube_scaled_restriction (hDv a) (hWv (a+k)) hstart
    (Model.cube_isDomain x (a+k)).1 (Model.cube_isDomain x (a+k)).2.1 hsMem
  obtain ⟨_, hm₂, he₂⟩ := cube_scaled_restriction (hWv (b-k)) (hDv b) htop
    (hDom b).1 (hDom b).2 hu
  simp only [add_sub_cancel_left] at hm₁ he₁
  rw [show b-(b-k) = k by ring] at hm₂ he₂
  let s := fun i : ℤ ↦ (3 : ℝ) ^ (-i) * normalizedL2On (W i) (fun x ↦ u x - w i x)
  have hs (i : ℤ) (hi : i ∈ Finset.Ioc (a+k) (b-k)) : s i ≤ A * r (i+k) := by
    have hh := Finset.mem_Ioc.1 hi
    have hres : MemL2On (D (i+k)) (fun x ↦ u x - w i x) :=
      (hu.mono_measure (Measure.restrict_mono (hnest (by omega) (by omega) le_rfl) le_rfl)).sub
        (hv (i+k) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)).1
    have h := (cube_scaled_restriction (hWv i) (hDv (i+k)) (hfit hh.1.le hh.2)
      (hDom (i+k)).1 (hDom (i+k)).2 hres).1
    rwa [add_sub_cancel_left] at h
  have hsum₁ : ∑ i ∈ Finset.Ioc (a+k) (b-k), s i ≤ A * ∑ j ∈ Finset.Ioc a b, r j := by
    refine (Finset.sum_le_sum hs).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (shifted_Ioc_sum_le a b k hk r hr) (by positivity)
  have hwgt (i : ℤ) : (3 : ℝ) ^ (-(i-(a+k))) = H * weight (i+k) := by
    dsimp [H, weight]
    rw [← zpow_add₀ three_pos.ne']
    congr 1
    ring
  have hsum₂ : (∑ i ∈ Finset.Ioc (a+k) (b-k), (3 : ℝ) ^ (-(i-(a+k))) * s i) ≤
      H * A * ∑ j ∈ Finset.Ioc a b, weight j * r j := by
    calc
      _ ≤ ∑ i ∈ Finset.Ioc (a+k) (b-k), (H*A) * (weight (i+k) * r (i+k)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [hwgt]
        exact (mul_le_mul_of_nonneg_left (hs i hi) (by dsimp [weight]; positivity)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (shifted_Ioc_sum_le a b k hk _ (fun j ↦
          mul_nonneg (by dsimp [weight]; positivity) (hr j))) (by positivity)
  obtain ⟨hm, he⟩ := hchain (a+k) (b-k) (by omega) (fun _ ↦ x)
    (fun j _ ↦ (Prelim.cube_subset_cube_iff (by omega : j-1 ≤ j) x x).2 (by
      rw [sub_self, norm_zero, mul_zero]
      exact sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num) (by omega))))
    (fun j _ _ hx _ hy ↦ concentric_axis_frontier_gap x j hx hy) u w htMem hw
  change M (a+k) (W (a+k)) ≤ C₀ * M (b-k) (W (b-k)) + C₀ * _ at hm
  change E (a+k) (W (a+k)) ≤ C₀ * (3 : ℝ) ^ (-((b-k)-(a+k))) *
    E (b-k) (W (b-k)) + C₀ * _ at he
  rw [hwgt (b-k), sub_add_cancel] at he
  have hAM : A ^ 2 * C₀ ≤ C := (le_mul_of_one_le_right (by positivity) hH).trans hC₂
  refine ⟨hm₁.trans ?_, he₁.trans ?_⟩
  · have h := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ A)).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hm₂ hC₀.le) (mul_le_mul_of_nonneg_left hsum₁ hC₀.le)) (by positivity))
    refine h.trans ?_
    calc
      _ = (A ^ 2 * C₀) * M b (D b) + (A ^ 2 * C₀) * (∑ j ∈ Finset.Ioc a b, r j) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hAM hM) (mul_le_mul_of_nonneg_right hAM hsum)
  · have h := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A)).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left he₂ (by dsimp [weight]; positivity))
        (mul_le_mul_of_nonneg_left hsum₂ hC₀.le)) (by positivity))
    refine h.trans ?_
    calc
      _ = (A ^ 2 * C₀ * H) * weight b * E b (D b) +
          (A ^ 2 * C₀ * H) * ∑ j ∈ Finset.Ioc a b, weight j * r j := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (by dsimp [weight]; positivity)) hE)
        (mul_le_mul_of_nonneg_right hC₂ hesum)

end AZCondensed
