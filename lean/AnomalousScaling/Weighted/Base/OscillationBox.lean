module

public import AnomalousScaling.Weighted.Base.MarkedScales
public import AnomalousScaling.Prelim.RegAB.Iteration
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegAB.Forcing
import AnomalousScaling.Prelim.HomogModel.Diffusivity

/-!
# Oscillation at a local scale of a bottom window

The application of ABK26 Lemma 4.13 in AZ 08:367–372. Apply the concentric path iteration through
scale `l - 1` and bound its initial oscillation by restricting from the window at scale `l`.
The lattice centers may range over the cube at scale `l - 1` (AZ Lemma 14.4).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Prelim

private theorem base_size_parts {d : ℕ} (σ : ℤ → ℝ) {Cδ : ℝ} (hCδ : 1 ≤ Cδ)
    (l : ℤ) (W : Set (Vec d)) (u : Vec d → ℝ) (g : Vec d → Vec d)
    (hN : normalizedSize σ Cδ l W u g ≤ 1) :
    cubeOscillation W l u ≤ 1 ∧ sizeDelta σ l W g ≤ 1 := by
  rw [normalizedSize] at hN
  refine ⟨?_, ?_⟩
  · have hO := (self_le_add_right _ _).trans hN
    rw [← ENNReal.ofReal_one] at hO
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hO
  · calc
      _ = 1 * sizeDelta σ l W g := (one_mul _).symm
      _ ≤ ENNReal.ofReal Cδ * sizeDelta σ l W g :=
        mul_le_mul' (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hCδ) le_rfl
      _ ≤ _ := (self_le_add_left _ _).trans hN

private theorem base_exp_budget {A C E ε : ℝ} {k : ℕ}
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hE : 0 < E) (hε : 0 < ε) :
    ∃ csep ∈ Set.Ioc (0 : ℝ) 1, E * csep ≤ ε ∧
      (A * ((k : ℝ) + 1) + A * C * E) * csep ≤ Real.log 3 := by
  let L := A * ((k : ℝ) + 1) + A * C * E
  have hL : 0 < L := by dsimp [L]; positivity
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let csep := min 1 (min (ε / E) (Real.log 3 / L))
  have hsep : csep ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_min zero_lt_one (lt_min (div_pos hε hE) (div_pos hlog hL)), min_le_left _ _⟩
  exact ⟨csep, hsep,
    (le_div_iff₀' hE).1 ((min_le_right _ _).trans (min_le_left _ _)),
    (le_div_iff₀' hL).1 ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- Step 4 of AZ `l.wt.base` through (08:371). The constant `E` is the
coefficient in the good-scale error estimate of Step 3. -/
theorem exists_baseOscillation_on_interior_cube (d : ℕ) [NeZero d] {cstar E : ℝ}
    (hcstar : 0 < cstar) (hE : 0 < E) :
    ∃ γ₀ > 0, ∃ csep ∈ Set.Ioc (0 : ℝ) 1, ∃ C ≥ 1,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (h : ℕ), 2 ≤ h → ∀ Cδ : ℝ, 1 ≤ Cδ →
      ∀ {i₀ l : ℤ}, i₀ < l → ∀ (η : Cutoff.CutoffSample d) (depth Z : ℕ),
      BaseScalesGood M l (csep / h) η Z →
      ∀ (v : Fin d → ℤ), v ∈ latticeCubeSet d (i₀ - 1) (l - 1) →
      let z := triadicLatticePoint (i₀ - 1) v
      let W := cube (0 : Vec d) l
      ∀ (a : CoeffField d), IsUniformlyElliptic W a →
      ∀ (H : ℤ → Mat d), (∀ i, matTranspose (H i) = -(H i)) →
      (∀ i ∈ Finset.Icc i₀ (l - 1), i ≤ l - (depth : ℤ) →
        η ∈ baseLocalGood M l (csep / h) i z →
        homogErrorS (1 / 32) 1 z i (fun x ↦ a x - H i) (sigmaBar M i) ≤ E * (csep / h)) →
      ∀ (g : Vec d → Vec d), MemVectorL2 W g →
      ∀ (u : H1Function W), IsDivFormWeakSolutionOn a W u g →
      normalizedSize (sigmaBar M) Cδ l W u.toFun g ≤ 1 →
      cubeOscillation (cube z i₀) i₀ u.toFun ≤
        C * Real.exp (C * ((depth : ℝ) + Z)) * (3 : ℝ) ^ (((l : ℝ) - i₀) / h) := by
  classical
  obtain ⟨k, ε, A, B, _, hε, hA, hB, hiter⟩ := exists_regularity_pathIteration d
  obtain ⟨csep, hcsep, hsepε, hsepLog⟩ := base_exp_budget hA hB hE hε.1 (k := k)
  obtain ⟨_, _, hratio⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, hratio⟩ := hratio cstar hcstar
  let P := (3 : ℝ) ^ (((d : ℝ) + 2) / 2)
  let D := 2 / (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))
  let T := A * ((k : ℝ) + 1)
  let C := max 1 (max T ((P + B * D) * Real.exp (T * ((k : ℝ) + 3))))
  refine ⟨γ₀, hγ₀.1, csep, hcsep, C, le_max_left _ _, ?_⟩
  intro γ M hM hγ h hh Cδ hCδ i₀ l hi η depth Z hZ v hv z W a ha H hH herr g hg u hu hN
  have hpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hδ : 0 ≤ csep / (h : ℝ) := div_nonneg hcsep.1.le hpos.le
  have hzero (j : ℤ) : z ∈ cube (0 : Vec d) j ↔ v ∈ latticeCubeSet d (i₀ - 1) j := by
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, zero_vadd]
    rfl
  have hz := (hzero (l - 1)).2 hv
  have hv' : v ∈ latticeCubeSet d (i₀ - 1) l := by
    have hz' := mem_cube_iff_norm_sub_lt.1 hz
    have hm : z ∈ cube (0 : Vec d) l := mem_cube_iff_norm_sub_lt.2
      (hz'.trans_le (div_le_div_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num) (by omega)) two_pos.le))
    exact (hzero l).1 hm
  obtain ⟨S, _, hSbudget, hSgood⟩ := exists_baseMarkedScales M hi hδ hZ hv' depth k
  let m := l - 1
  let U := fun j ↦ cube z j
  let I := Finset.Icc i₀ m
  let F := S ∩ I
  have hF : F ⊆ I := Finset.inter_subset_right
  have hU (j : ℤ) (hj : j ≤ m) : U j ⊆ W := by
    have hz' := mem_cube_iff_norm_sub_lt.1 hz
    have hz'' : ‖z - 0‖ < 2 / 3 * (3 : ℝ) ^ m := by
      linarith only [hz', zpow_pos (show (0 : ℝ) < 3 by norm_num) m]
    simpa only [pathCentre_empty, show m + 1 = l by omega] using
      pathCube_subset_cube_succ ∅ hz'' hj
  have hsigma (j : ℤ) : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
  obtain ⟨hO, hδW⟩ := base_size_parts _ hCδ l W u.toFun g hN
  have hforces := sum_sizeDelta_le_top_of_diffusivityRatio (n := i₀) (l := l) hsigma (hγ.trans hγ₀.2)
    (show m ≤ l by omega) U (fun j hj ↦ hU j (Finset.mem_Icc.1 hj).2)
    (fun j hj ↦ ((hratio γ M hM).2 hγ j l (by have := (Finset.mem_Icc.1 hj).2; omega)).2.1)
    g (ne_top_of_le_ne_top ENNReal.one_ne_top hδW)
  have hD : 0 ≤ D := div_nonneg two_pos.le (sub_nonneg.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le)
  have hforce : ∑ j ∈ I, (sizeDelta (sigmaBar M) j (U j) g).toReal ≤ D := by
    refine hforces.2.trans (mul_le_of_le_one_right hD ?_)
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_mono ENNReal.one_ne_top hδW)
  have hL2 : MemScalarL2 W u.toFun := u.memL2
  have hO' : cubeOscillation (U m) m u.toFun ≤ P := by
    have hsub := hU m le_rfl
    have h' := cubeOscillation_le_of_subset (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
      (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (by simpa only [compare_rotCube_one] using hsub)
      (by simpa only [compare_rotCube_one] using hL2)
    rw [compare_rotCube_one, compare_rotCube_one] at h'
    have hm : (l : ℝ) - (m : ℝ) = 1 := by dsimp only [m]; push_cast; ring
    rw [hm, one_mul] at h'
    exact h'.trans (mul_le_of_le_one_right (Real.rpow_nonneg three_pos.le _) hO)
  let e := fun j ↦ homogErrorS (1 / 32) 1 z j (fun y ↦ a y - H j) (sigmaBar M j)
  have hgood (j : ℤ) (hj : j ∈ I) (hjF : j ∉ F) : e j ≤ E * (csep / h) := by
    have hj' := Finset.mem_Icc.1 hj
    have hjS : j ∉ S := fun hs ↦ hjF (Finset.mem_inter.2 ⟨hs, hj⟩)
    obtain ⟨_, _, hd, hg⟩ := hSgood j (Finset.mem_Icc.2 ⟨hj'.1, by omega⟩) hjS
    exact herr j hj hd hg
  have hEsmall : E * (csep / (h : ℝ)) ≤ ε := by
    rw [← mul_div_assoc]
    exact (div_le_self (mul_nonneg hE.le hcsep.1.le) hh1).trans hsepε
  have hout := hiter ∅ z W (show i₀ ≤ m by omega)
    (fun j hj ↦ by simpa only [pathCentre_empty] using hU j hj)
    a ha (sigmaBar M) hsigma g hg u hu F hF H hH
    (by simpa only [pathCentre_empty] using hforces.1)
    (fun j hj hjF ↦ by simp only [pathCentre_empty, true_and]; exact (hgood j hj hjF).trans hEsmall)
  simp only [pathCentre_empty] at hout
  change _ ≤ Real.exp (T * ((F.card : ℝ) + 1) +
    A * B * ∑ j ∈ I, if j ∈ F then 0 else e j) *
      (cubeOscillation (U m) m u.toFun + B *
        ∑ j ∈ I, (sizeDelta (sigmaBar M) j (U j) g).toReal) at hout
  have hcard : (I.card : ℝ) = (l : ℝ) - i₀ := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    dsimp only [m]
    push_cast
    ring
  have hsum : ∑ j ∈ I, (if j ∈ F then 0 else e j) ≤
      ((l : ℝ) - i₀) * (E * (csep / h)) := by
    rw [← hcard]
    have h := Finset.sum_le_sum (s := I) (f := fun j ↦ if j ∈ F then 0 else e j)
      (g := fun _ ↦ E * (csep / h)) fun j hj ↦ by
      split_ifs with hjF
      · exact mul_nonneg hE.le hδ
      · exact hgood j hj hjF
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hFbudget : (F.card : ℝ) ≤
      csep / (h : ℝ) * ((l : ℝ) - i₀ + 1) + depth + k + Z + 1 :=
    (Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_left : F ⊆ S))).trans hSbudget
  have hdiff : 0 ≤ ((l : ℝ) - i₀) / h := div_nonneg (hcard ▸ Nat.cast_nonneg I.card) hpos.le
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hC : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hExp : T * ((F.card : ℝ) + 1) + A * B * ∑ j ∈ I, (if j ∈ F then 0 else e j) ≤
      C * ((depth : ℝ) + Z) + Real.log 3 * (((l : ℝ) - i₀) / h) + T * ((k : ℝ) + 3) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hFbudget 1) hT
    have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ A * B)
    have h3 := mul_le_mul_of_nonneg_right hsepLog hdiff
    have h4 := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (depth : ℝ) + Z)
    have h5 : T * (csep / (h : ℝ)) ≤ T := by
      exact mul_le_of_le_one_right hT ((div_le_self hcsep.1.le hh1).trans hcsep.2)
    dsimp only [T] at h1 h3 h4 h5 ⊢
    simp only [div_eq_mul_inv] at h1 h2 h3 h5 ⊢
    nlinarith only [h1, h2, h3, h4, h5]
  refine hout.trans ((mul_le_mul (Real.exp_le_exp.2 hExp)
    (add_le_add hO' (mul_le_mul_of_nonneg_left hforce (zero_le_one.trans hB)))
    (add_nonneg (by unfold cubeOscillation normalizedL2On; positivity)
      (mul_nonneg (zero_le_one.trans hB) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)))
    (Real.exp_nonneg _)).trans ?_)
  rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos three_pos]
  calc
    _ = ((P + B * D) * Real.exp (T * ((k : ℝ) + 3))) *
        Real.exp (C * ((depth : ℝ) + Z)) * Real.exp (Real.log 3 * (((l : ℝ) - i₀) / h)) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (Real.exp_nonneg _)) (Real.exp_nonneg _)

end AnomalousScaling.Weighted
