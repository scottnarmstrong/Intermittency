module

public import AnomalousScaling.Root.CountA.ShellColumn
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Root.CountA.ShellDerivatives
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Prelim.Perturb.Centering
import AnomalousScaling.Prelim.Perturb.SizeBounds
import AnomalousScaling.Weighted.TransferB.Shells
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Mathlib.Tactic.Linarith

/-!
# The constant shift in the band

In `sections/07-root.tex:387`, the shells up through the parent scale
are estimated by their values, and the higher shells by their oscillation
on the parent path region.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Root

private theorem countA_split_shellBand_average {d : ℕ} (ω : ℤ → ShellField d)
    {G : Set (Vec d)} (hG : Bornology.IsBounded G) (a b c : ℤ) :
    volumeAverageMat G (shellBand ω a c) =
      volumeAverageMat G (shellBand ω a b) + volumeAverageMat G (shellBand ω b c) := by
  have he (x : Vec d) : shellBand ω a c x = shellBand ω a b x + shellBand ω b c x := by
    unfold shellBand
    abel
  ext i j
  have hInt (l m : ℤ) : IntegrableOn (fun x ↦ shellBand ω l m x i j) G :=
    ((contDiff_shellBand ω l m i j).continuous.continuousOn.integrableOn_compact
      hG.isCompact_closure).mono_set subset_closure
  simp only [volumeAverageMat, volumeAverage, Matrix.add_apply]
  simp_rw [he, Matrix.add_apply]
  rw [integral_add (hInt a b) (hInt b c), mul_add]

private theorem countA_lowerShellAverage_le {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (V : Window d) {l₁ a c₀ : ℤ} (h₁ : l₁ ≤ a) (ha : a ≤ V.scale) (hc₀ : V.scale ≤ c₀)
    {G : Set (Vec d)} (hG : Bornology.IsBounded G) (hvol : 0 < (volume G).toReal)
    (hGS : G ⊆ V.nbhd (rhoC d + 1)) (ω : ℤ → ShellField d) :
    ‖volumeAverageMat G (shellBand ω a V.scale)‖ ≤
      (3 : ℝ) ^ (γ * (V.scale : ℝ)) * (Real.sqrt γ)⁻¹ * countA_shellColumn γ V l₁ c₀ ω := by
  let S := V.nbhd (rhoC d + 1)
  let w (k : ℤ) := (3 : ℝ) ^ (-(1 - γ) * max ((k - V.scale : ℤ) : ℝ) 0)
  let f (k : ℤ) := (shellSize γ k S (ω k)).toReal
  let B := ∑ k ∈ Finset.Ioc l₁ c₀, w k * f k
  have hB : transferShellSum γ a V.scale G ω ≤ B := by
    unfold transferShellSum
    refine (Finset.sum_le_sum (g := fun k ↦ w k * f k) fun k hk ↦ ?_).trans ?_
    · have hkw : w k = 1 := by
        dsimp only [w]
        have hkl : ((k - V.scale : ℤ) : ℝ) ≤ 0 := by
          exact_mod_cast sub_nonpos.2 (Finset.mem_Ioc.1 hk).2
        rw [max_eq_right hkl, mul_zero, Real.rpow_zero]
      rw [hkw, one_mul]
      apply ENNReal.toReal_mono (transferShellSize_ne_top γ k (rootNear_isBounded_nbhd V _) (ω k))
      unfold shellSize
      exact mul_le_mul_right (biSup_mono hGS) _
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun k hk ↦ Finset.mem_Ioc.2 ⟨h₁.trans_lt (Finset.mem_Ioc.1 hk).1,
          (Finset.mem_Ioc.1 hk).2.trans hc₀⟩
      · exact fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  refine (norm_volumeAverageMat_shellBand_le γ ha hG hvol ω (B := (3 : ℝ) ^ (γ * (V.scale : ℝ)))
    (fun k hk ↦ Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Ioc.1 hk).2) hγ.le))).trans ?_
  have h := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg zero_le_three (γ * (V.scale : ℝ)))
  unfold countA_shellColumn
  rw [mul_assoc, ← mul_assoc (Real.sqrt γ)⁻¹, inv_mul_cancel₀ (Real.sqrt_pos.2 hγ).ne', one_mul]
  exact h

/-- An upper-shell average differs between two subsets by at most twice
the derivative bound times the diameter of the parent path region. -/
private theorem countA_upperShellAverages_le {d : ℕ} (V : Window d) {γ : ℝ} (hγ : 0 < γ)
    {l₁ c₀ : ℤ} (h₁ : l₁ ≤ V.scale) (hc₀ : V.scale ≤ c₀)
    {Q G : Set (Vec d)} (hQ : MeasurableSet Q) (hG : MeasurableSet G)
    (hQv : 0 < (volume Q).toReal) (hGv : 0 < (volume G).toReal)
    (hQS : Q ⊆ V.nbhd (rhoC d + 1)) (hGS : G ⊆ V.nbhd (rhoC d + 1))
    (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) :
    ‖volumeAverageMat Q (shellBand ω V.scale c₀) -
      volumeAverageMat G (shellBand ω V.scale c₀)‖ ≤
      (4 * d * ((2 * (rhoC d + 1) + 1) * Real.sqrt d)) *
        (3 : ℝ) ^ (γ * (V.scale : ℝ)) * (Real.sqrt γ)⁻¹ * countA_shellColumn γ V l₁ c₀ ω := by
  let S := V.nbhd (rhoC d + 1)
  let K := shellBand ω V.scale c₀
  let L := (2 * (rhoC d + 1) + 1) * Real.sqrt d
  let m := countA_shellColumn γ V l₁ c₀ ω
  let A := (3 : ℝ) ^ (γ * (V.scale : ℝ)) * (Real.sqrt γ)⁻¹ * m
  have hKo : IsSkewW2Infty S K := by
    have he : K = fun x ↦ coeffField 1 c₀ ω x - coeffField 1 V.scale ω x := by
      funext x
      rw [coeffField_eq_add_shellBand 1 ω V.scale c₀ x, add_sub_cancel_left]
    rw [he]
    exact rootNear_isSkewW2Infty _ _ _ _ (rootNear_convex_nbhd V _) (rootNear_isBounded_nbhd V _)
  have ho : IsOpen S := rootNear_isOpen_nbhd V _
  obtain ⟨_, D, H, _, hH, hD, _, hb⟩ :=
    perturb_skewSize_bounds ho (rootNear_isBounded_nbhd V _) hKo zero_lt_one V.scale
  have hsize := countA_skewSize_shellBand_le zero_lt_one hγ V le_rfl h₁ hc₀ ho.measurableSet
    (Set.Subset.rfl (s := S)) ω hω
  have hm : 0 ≤ m := by
    unfold m countA_shellColumn
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hsize' : (skewSize 1 V.scale S K).toReal ≤ 2 * A := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    convert hsize using 2
    rw [inv_one, mul_one, sub_self, zero_add]
    dsimp only [A, m]
    ring
  have hDb : (3 : ℝ) ^ V.scale * D ≤ 2 * A := by
    have hn := mul_nonneg (sq_nonneg ((3 : ℝ) ^ V.scale)) hH
    linarith only [hb, hn, hsize']
  have hdiam (x : Vec d) (hx : x ∈ S) (y : Vec d) (hy : y ∈ S) :
      dist x y ≤ L * (3 : ℝ) ^ V.scale := by
    rw [dist_eq_norm]
    exact (ShellField.norm_vec_le_vecNorm _).trans (rootNear_vecNorm_sub_le_of_mem_nbhd V hx hy)
  have hc := perturb_derivative_le_on ho hKo hD
  have hpQ := (perturb_centering (rootNear_convex_nbhd V _) hQ hQv hQS hKo hc hdiam).2
  have hpG := (perturb_centering (rootNear_convex_nbhd V _) hG hGv hGS hKo hc hdiam).2
  obtain ⟨x, hx⟩ : Q.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.1 hn, measure_empty, ENNReal.toReal_zero] at hQv
    exact (lt_irrefl _ hQv)
  calc
    _ ≤ ‖K x - volumeAverageMat Q K‖ + ‖K x - volumeAverageMat G K‖ := by
      rw [norm_sub_rev (K x) (volumeAverageMat Q K)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (d : ℝ) * D * (L * (3 : ℝ) ^ V.scale) + (d : ℝ) * D * (L * (3 : ℝ) ^ V.scale) :=
      add_le_add (hpQ x (hQS hx)) (hpG x (hQS hx))
    _ = (2 * d * L) * ((3 : ℝ) ^ V.scale * D) := by ring
    _ ≤ (2 * d * L) * (2 * A) := mul_le_mul_of_nonneg_left hDb (by
      unfold L rhoC rho2
      positivity)
    _ = _ := by dsimp only [A, m, L]; ring

/-- The constant shift of the band estimate is bounded by the parent's
shell column, after normalization by the comparator at the child. -/
theorem exists_countA_bandShift_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Window d) {γ σ A : ℝ}, 0 < γ → 0 < σ →
      σ⁻¹ * (3 : ℝ) ^ (γ * (V.scale : ℝ)) ≤ A * Real.sqrt γ →
      ∀ {l₁ i c₀ : ℤ}, l₁ ≤ i → i ≤ V.scale → V.scale ≤ c₀ →
      ∀ {Q G : Set (Vec d)}, MeasurableSet Q → MeasurableSet G →
      0 < (volume Q).toReal → 0 < (volume G).toReal →
      Q ⊆ V.nbhd (rhoC d + 1) → G ⊆ V.nbhd (rhoC d + 1) →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
        σ⁻¹ * matrixOperatorNorm (volumeAverageMat Q (shellBand ω i c₀) -
          volumeAverageMat G (shellBand ω l₁ c₀)) ≤ C * A * countA_shellColumn γ V l₁ c₀ ω := by
  let L := (2 * (rhoC d + 1) + 1) * Real.sqrt d
  let C := (d : ℝ) ^ 2 * (2 + 4 * d * L)
  have hL : 0 ≤ L := by unfold L rhoC rho2; positivity
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro V γ σ A hγ hσ hA l₁ i c₀ h₁ hi hc₀ Q G hQ hG hQv hGv hQS hGS ω hω
  let M := (3 : ℝ) ^ (γ * (V.scale : ℝ)) * (Real.sqrt γ)⁻¹ *
    countA_shellColumn γ V l₁ c₀ ω
  have hM : 0 ≤ M := by
    dsimp only [M, countA_shellColumn]
    refine mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) ?_)
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hS := rootNear_isBounded_nbhd V (rhoC d + 1)
  have hq := countA_lowerShellAverage_le hγ V h₁ hi hc₀ (hS.subset hQS) hQv hQS ω
  have hg := countA_lowerShellAverage_le hγ V le_rfl (h₁.trans hi) hc₀
    (hS.subset hGS) hGv hGS ω
  have htop := countA_upperShellAverages_le V hγ (h₁.trans hi) hc₀ hQ hG hQv hGv hQS hGS ω hω
  let B := volumeAverageMat Q (shellBand ω i c₀) - volumeAverageMat G (shellBand ω l₁ c₀)
  have hB : ‖B‖ ≤ (2 + 4 * d * L) * M := by
    have he : B = volumeAverageMat Q (shellBand ω i V.scale) -
        volumeAverageMat G (shellBand ω l₁ V.scale) +
        (volumeAverageMat Q (shellBand ω V.scale c₀) -
          volumeAverageMat G (shellBand ω V.scale c₀)) := by
      dsimp only [B]
      rw [countA_split_shellBand_average ω (hS.subset hQS) i V.scale c₀,
        countA_split_shellBand_average ω (hS.subset hGS) l₁ V.scale c₀]
      abel
    rw [he]
    refine (norm_add_le ..).trans ((add_le_add
      ((norm_sub_le ..).trans (add_le_add hq hg)) htop).trans_eq ?_)
    dsimp only [M, L]
    ring
  have hNorm : matrixOperatorNorm B ≤ (d : ℝ) ^ 2 * ‖B‖ := by
    refine (Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry B).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ ‖B‖) fun p _ ↦ ?_).trans_eq ?_
    · exact Matrix.norm_entry_le_entrywise_sup_norm B
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, sq]
  have hCg : 0 ≤ C := by dsimp only [C]; positivity
  have hσM : σ⁻¹ * M ≤ A * countA_shellColumn γ V l₁ c₀ ω := by
    have hm : 0 ≤ countA_shellColumn γ V l₁ c₀ ω := by
      unfold countA_shellColumn
      exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg)
    have h := mul_le_mul_of_nonneg_right hA
      (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg γ)) hm)
    have he : A * Real.sqrt γ *
        ((Real.sqrt γ)⁻¹ * countA_shellColumn γ V l₁ c₀ ω) =
        A * countA_shellColumn γ V l₁ c₀ ω := by
      rw [mul_assoc A, ← mul_assoc (Real.sqrt γ), mul_inv_cancel₀ (Real.sqrt_pos.2 hγ).ne', one_mul]
    rw [he] at h
    convert h using 1
    dsimp only [M]
    ring
  calc
    _ ≤ σ⁻¹ * ((d : ℝ) ^ 2 * ((2 + 4 * d * L) * M)) :=
      mul_le_mul_of_nonneg_left (hNorm.trans (mul_le_mul_of_nonneg_left hB (sq_nonneg _)))
        (inv_nonneg.2 hσ.le)
    _ = C * (σ⁻¹ * M) := by dsimp only [C]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hσM hCg).trans_eq (by ring)

end AnomalousScaling.Root
