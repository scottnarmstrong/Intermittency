module

public import AnomalousScaling.Prelim.RegAB.OneStep
public import AnomalousScaling.Prelim.RegAB.PathGeometry
import AnomalousScaling.Frozen.existsUnique_affineSlope
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.IterationLemmaProvider
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepCornerSeamCore

/-!
# Excess iteration on paths of cubes

The ABK26 iteration lemma applied to the nested paths of AZ §5.6. Good
scales are those with the required concentricity and sufficiently small
centered homogenization error.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

private theorem reg_slope_fit {U : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {f : Vec d → ℝ} (hf : MemScalarL2 U f) : ∃ (c : ℝ) (ξ : Vec d), IsAffineMinimizer U f c ξ := by
  obtain ⟨ξ, ⟨c, h⟩, _⟩ := existsUnique_affineSlope hU (hf.toLp f)
  exact ⟨c, ξ, (Schauder.isAffineMinimizer_congr_ae hf.coeFn_toLp c ξ).1 h⟩

/-- The oscillation at the lower end of an axis-parallel path interval, with
costs from the exceptional rows, the good-row errors, and the forcing. -/
theorem exists_regularity_pathIteration (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (ε A C : ℝ), 4 ≤ k ∧ ε ∈ Set.Ioc 0 1 ∧ 1 ≤ A ∧ 1 ≤ C ∧
      ∀ (T : Finset ℤ) (x : Vec d) (W : Set (Vec d)) {n m : ℤ}, n ≤ m →
      (∀ j : ℤ, j ≤ m → cube (pathCentre T j x) j ⊆ W) →
      ∀ (b : CoeffField d), IsUniformlyElliptic W b →
      ∀ (σbar : ℤ → ℝ), (∀ j, 0 < σbar j) →
      ∀ (g : Vec d → Vec d), MemVectorL2 W g →
      ∀ (u : H1Function W), IsDivFormWeakSolutionOn b W u g →
      ∀ (B : Finset ℤ), B ⊆ Finset.Icc n m →
      ∀ H : ℤ → Mat d, (∀ j, matTranspose (H j) = -(H j)) →
      let U := fun j ↦ cube (pathCentre T j x) j
      let e := fun j ↦ homogErrorS (1 / 32) 1 (pathCentre T j x) j (fun y ↦ b y - H j) (σbar j)
      let δ := fun j ↦ sizeDelta σbar j (U j) g
      (∀ j ∈ Finset.Icc n m, δ j ≠ ∞) →
      (∀ j ∈ Finset.Icc n m, j ∉ B →
        pathCentre T (j - (k : ℤ)) x = pathCentre T j x ∧ e j ≤ ε) →
      cubeOscillation (U n) n u.toFun ≤
        Real.exp (A * ((k : ℝ) + 1) * ((B.card : ℝ) + 1) +
          A * C * ∑ j ∈ Finset.Icc n m, if j ∈ B then 0 else e j) *
          (cubeOscillation (U m) m u.toFun + C * ∑ j ∈ Finset.Icc n m, (δ j).toReal) := by
  classical
  obtain ⟨k, ε, C, hk, hε, hC, hstep⟩ := exists_localizedExcess_oneStep d
  obtain ⟨A, hA, hit⟩ := iteration_lemma_provider d (NeZero.ne d)
  let A' := max 1 A
  refine ⟨k, ε, A', C, hk, hε, le_max_left _ _, hC, ?_⟩
  intro T x W n m hnm hsub b hb σbar hσ g hg u hu B hB H hH U e δ hδ hgood
  let θ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have hθ : θ ∈ Set.Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos three_pos _, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)⟩
  have hθk_eq : θ ^ k = (3 : ℝ) ^ (-((k : ℝ) / 4)) := by
    dsimp only [θ]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hθk : θ ^ k ∈ Set.Ioo 0 (3 / 5 : ℝ) := by
    have hc : (3 : ℝ) ^ (-((k : ℝ) / 4)) ≤ (3 : ℝ) ^ (-(1 : ℝ)) := by
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [show (4 : ℝ) ≤ k by exact_mod_cast hk])
    rw [Real.rpow_neg_one] at hc
    exact ⟨pow_pos hθ.1 _, (hθk_eq ▸ hc).trans_lt (by norm_num)⟩
  let a := fun j ↦ if j ∈ B then 0 else C * e j
  let f := fun j ↦ C * (δ j).toReal
  have he (j : ℤ) : 0 ≤ e j := homogErrorS_nonneg (by norm_num) ..
  have ha (j : ℤ) : 0 ≤ a j := by
    dsimp only [a]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (zero_le_one.trans hC) (he _)
  have hf (j : ℤ) : 0 ≤ f j := mul_nonneg (zero_le_one.trans hC) ENNReal.toReal_nonneg
  rcases hnm.eq_or_lt with rfl | hnm
  · have hs : 0 ≤ ∑ j ∈ Finset.Icc n n, if j ∈ B then 0 else e j := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact he _
    have hF : 0 ≤ C * ∑ j ∈ Finset.Icc n n, (δ j).toReal :=
      mul_nonneg (zero_le_one.trans hC) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    have hO : 0 ≤ cubeOscillation (U n) n u.toFun :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    refine (le_add_of_nonneg_right hF).trans (le_mul_of_one_le_left (add_nonneg hO hF) ?_)
    apply Real.one_le_exp_iff.2
    have hA' : 0 ≤ A' := zero_le_one.trans (le_max_left _ _)
    positivity
  have hsDomain (j : ℤ) := cube_isDomain (pathCentre T j x) j
  have hLp (j : ℤ) (hj : j ≤ m) : MemScalarL2 (U j) u.toFun :=
    u.memL2.mono_measure (Measure.restrict_mono (hsub j hj) le_rfl)
  have hmin : ∀ j : ℤ, ∃ (c : ℝ) (ξ : Vec d), j ≤ m → IsAffineMinimizer (U j) u.toFun c ξ := by
    intro j
    by_cases hj : j ≤ m
    · obtain ⟨c, ξ, h⟩ := reg_slope_fit (hsDomain j) (hLp j hj)
      exact ⟨c, ξ, fun _ ↦ h⟩
    · exact ⟨0, 0, fun h ↦ (hj h).elim⟩
  choose c ξ hξ using hmin
  have hnest (j : ℤ) (_ : j ≤ m) : U (j - 1) ⊆ U j := pathCube_mono T x (by omega)
  have hsand (j : ℤ) (_ : j ≤ m) :
      ∃ (p q : Vec d), (fun v ↦ p + v) '' openCubeSet (originCube d (j - 2)) ⊆ U j ∧
        U j ⊆ (fun v ↦ q + v) '' openCubeSet (originCube d j) := by
    refine ⟨pathCentre T j x, pathCentre T j x, ?_, ?_⟩
    · change cube (pathCentre T j x) (j - 2) ⊆ cube (pathCentre T j x) j
      intro y hy
      exact mem_cube_iff_norm_sub_lt.2 ((mem_cube_iff_norm_sub_lt.1 hy).trans_le
        (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)))
    · exact subset_rfl
  have hcontr (j : ℤ) (hnj : n ≤ j) (hjm : j ≤ m) (hjB : j ∉ B) :
      affineExcess (U (j - (k : ℤ))) u.toFun ≤
        θ ^ k * affineExcess (U j) u.toFun + a j * slopeMagnitude (ξ j) + f j := by
    have hj := Finset.mem_Icc.2 ⟨hnj, hjm⟩
    obtain ⟨hcent, hE⟩ := hgood j hj hjB
    let V := rotCube (1 : Mat d) (pathCentre T j x) j
    have hV : U j = V := (compare_rotCube_one ..).symm
    have hVW : V ⊆ W := hV ▸ hsub j hjm
    let v := u.restrict ((hsDomain j).1 |> (hV ▸ ·)) hVW
    have hv : v.toFun = u.toFun := rfl
    have hξV : IsAffineMinimizer V v.toFun (c j) (ξ j) := by
      rw [hv, ← hV]
      exact hξ j hjm
    have hstep' := hstep 1 (one_mem _) (pathCentre T j x) j b (compare_isUniformlyElliptic_mono hb hVW)
      (H j) (hH j) σbar (hσ j) g (hg.mono_measure (Measure.restrict_mono hVW le_rfl)) v
      (isDivFormWeakSolutionOn_restrict _ hVW hu) (c j) (ξ j) hξV hE
    have hsmall : U (j - (k : ℤ)) = rotCube 1 (pathCentre T j x) (j - (k : ℤ)) := by
      change cube (pathCentre T (j - (k : ℤ)) x) _ = _
      rw [hcent, compare_rotCube_one]
    rw [← hsmall, hv, compare_rotCube_one] at hstep'
    have hstep'' : ENNReal.ofReal (affineExcess (U (j - (k : ℤ))) u.toFun) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((k : ℝ) / 4)) * affineExcess (U j) u.toFun) +
          ENNReal.ofReal C * (ENNReal.ofReal (e j * slopeMagnitude (ξ j)) + δ j) := hstep'
    have hξ0 : 0 ≤ e j * slopeMagnitude (ξ j) := mul_nonneg (he _) (slopeMagnitude_nonneg _)
    have hC0 := zero_le_one.trans hC
    have htail0 : 0 ≤ C * (e j * slopeMagnitude (ξ j) + (δ j).toReal) :=
      mul_nonneg hC0 (add_nonneg hξ0 ENNReal.toReal_nonneg)
    have hfront0 : 0 ≤ (3 : ℝ) ^ (-((k : ℝ) / 4)) * affineExcess (U j) u.toFun :=
      mul_nonneg (Real.rpow_nonneg three_pos.le _) (affineExcess_nonneg ..)
    rw [← ENNReal.ofReal_toReal (hδ j hj), ← ENNReal.ofReal_add hξ0 ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add hfront0 htail0] at hstep''
    have hr := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hfront0 htail0)).1 hstep''
    rw [hθk_eq, show a j = C * e j by simp only [a, ite_eq_right hjB]]
    dsimp only [f]
    convert hr using 1
    ring
  have hout := (hit k θ hθ hθk n m hnm U (fun j _ ↦ (hsDomain j).1.measurableSet)
    hnest hsand u.toFun (hLp m le_rfl) B hB a f (fun j _ _ ↦ ha j) (fun j _ _ ↦ hf j)
    c ξ hξ hcontr).1
  have hsum : ∑ j ∈ Finset.Icc n m, a j = C * ∑ j ∈ Finset.Icc n m, if j ∈ B then 0 else e j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    split_ifs <;> simp only [mul_zero]
  have hsum' : ∑ j ∈ Finset.Icc n m, f j = C * ∑ j ∈ Finset.Icc n m, (δ j).toReal :=
    (Finset.mul_sum ..).symm
  rw [hsum, hsum', ← mul_assoc A C] at hout
  refine hout.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_)
  · have hfac : 0 ≤ ∑ j ∈ Finset.Icc n m, if j ∈ B then 0 else e j := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact he _
    gcongr <;> exact le_max_right 1 A
  · exact add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg (zero_le_one.trans hC) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))

end AnomalousScaling.Prelim
