module

public import AZCondensed.Frozen.Defs.firstVariation
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Slopes.BandRowA.Trace
public import AZCondensed.Slopes.BandRowB.SignedPairing
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Slopes.BandRowB.Stationarity
import AZCondensed.Slopes.BandRowB.MatrixReadout
import AZCondensed.Model.Law.Invariance
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The signed first-order mean on the first band triple. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped ENNReal BigOperators Matrix.Norms.L2Operator Pointwise

namespace AZCondensed.Slopes

noncomputable section

local instance bandSignedAverageContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

private theorem zero_mem_band_cellIndex {d : ℕ} (i j : ℤ) :
    (0 : Fin d → ℤ) ∈ cellIndex d i j := by
  have hz : (3 : ℝ) ^ i • (fun l : Fin d ↦ ((0 : Fin d → ℤ) l : ℝ)) = 0 := by
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  change (3 : ℝ) ^ i • (fun l : Fin d ↦ ((0 : Fin d → ℤ) l : ℝ)) ∈ openCubeSet (originCube d j)
  have hh : (0 : Vec d) ∈ cube 0 j := by
    rw [Prelim.mem_cube_iff_coord]
    simp only [Pi.zero_apply, sub_self, abs_zero]
    exact fun _ ↦ by positivity
  rw [cube, zero_vadd] at hh
  rwa [hz]


/-- Proposition 8.4 (signed mean). The signed first variation differs from the scalar slope
increment times the fine observation moment by at most a constant times p²γ times that moment. -/
theorem signed_first_variation_of_inputs (d J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (e_mean_cell_covariance :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let m := ladderScale g₀ h k
      let L := m - h
      let c := m - ((J : ℤ) + 1) * h
      ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      let H := observationMatrix M n e' obs p z' c
      let sig := twoLevelSigma M m L c z z'
      let μ := M.P.toMeasure
      let F (ω : ℤ → ShellField d) := ∑ i : Fin d, ∑ j : Fin d, sig ω i j * (H ω - ∫ ω', H ω' ∂μ) i j
      Integrable H μ ∧ Integrable F μ ∧ |∫ ω, F ω ∂μ| ≤ C * p * γ * (S c).toReal)
    (e_mean_slope_average :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∃ b : ℤ → ℝ,
        (∀ (j : ℤ) (ξ : Vec d),
          Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
            M.P.toMeasure ∧
          (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
            (1 + b j) • ξ) ∧
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
        ∀ k : ℕ, 3 * J ≤ k →
        let h := blockLength γ
        let S := fun j ↦ observationMoment M n e' obs p j 0
        maximalHistory S n g₀ h (k - 1) →
        let m := ladderScale g₀ h k
        let L := m - h
        let c := m - ((J : ℤ) + 1) * h
        let μ := M.P.toMeasure
        let sig := twoLevelSigma M m L c
        let V : Mat d := fun i j ↦ latticeAverage 0 (L - 2) (m - 2) (fun z ↦
          latticeAverage z (c - 2) (L - 2) (fun z' ↦ (∫ ω, sig z z' ω ∂μ) i j))
        (∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b' ∈ cellIndex d (c - 2) (L - 2),
          let z := triadicLatticePoint (L - 2) a
          let z' := z + triadicLatticePoint (c - 2) b'
          Integrable (sig z z') μ) ∧
        ‖V - (b m - b L) • (1 : Mat d)‖ ≤ C * p * γ)
    (e_mean_slope_reduction :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
        ∀ k : ℕ, 3 * J ≤ k →
        let h := blockLength γ
        let S := fun j ↦ observationMoment M n e' obs p j 0
        maximalHistory S n g₀ h (k - 1) →
        let m := ladderScale g₀ h k
        let L := m - h
        let c := m - ((J : ℤ) + 1) * h
        let μ := M.P.toMeasure
        let H (z' : Vec d) := observationMatrix M n e' obs p z' c
        let sig := twoLevelSigma M m L c
        let U := latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦
          ∫ ω, ∑ i : Fin d, ∑ j : Fin d, sig z z' ω i j * H z' ω i j ∂μ))
        Integrable (firstVariationIntegrand M n e' obs p m L c) μ ∧
          |firstVariation M n e' obs p m L c - p * U| / (S c).toReal ≤ C * p ^ 2 * γ) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℤ → ℝ,
      (∀ (j : ℤ) (ξ : Vec d),
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
          M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ) ∧
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let m := ladderScale g₀ h k
      let L := m - h
      let L' := m - ((J : ℤ) + 1) * h
      Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
      |firstVariation M n e' obs p m L L' -
          p * (b m - b L) * (S L').toReal| ≤ C * p ^ 2 * γ * (S L').toReal := by
  obtain ⟨C₀₁, C₁, δ₁, hC₀₁, hC₁, hδ₁, _, hcov⟩ := e_mean_cell_covariance
  obtain ⟨C₀₂, C₂, δ₂, hC₀₂, hC₂, hδ₂, _, haveg⟩ := e_mean_slope_average
  obtain ⟨C₀₃, C₃, δ₃, hC₀₃, hC₃, hδ₃, _, hred⟩ := e_mean_slope_reduction
  let C₀ := max C₀₁ (max C₀₂ C₀₃)
  have hc₁ : 0 < C₀₁ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀₁)
  have hc₂ : 0 < C₀₂ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀₂)
  have hc₃ : 0 < C₀₃ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀₃)
  have hC₀ : 256 ≤ C₀ := ((le_max_left _ _).trans hC₀₁).trans (le_max_left _ _)
  let δ := min C₀⁻¹ (min δ₁ (min δ₂ δ₃))
  refine ⟨C₀, C₁ + C₂ + C₃ + 1, δ, hC₀₁.trans (le_max_left _ _), by linarith,
    lt_min (inv_pos.mpr (by linarith)) (lt_min hδ₁ (lt_min hδ₂ hδ₃)), min_le_left _ _, ?_⟩
  intro γ hγ hγδ M hM hR
  have hγrest := hγδ.trans (min_le_right _ _)
  have hγ₁ := hγrest.trans (min_le_left _ _)
  have hγ₂ := (hγrest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ₃ := (hγrest.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨b, hb, haveg⟩ := haveg γ hγ hγ₂ M hM hR
  refine ⟨b, hb, ?_⟩
  intro p hp hrange n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L c
  have hp₁ := hrange.trans (inv_anti₀ hc₁ (le_max_left _ _))
  have hp₂ := hrange.trans (inv_anti₀ hc₂ ((le_max_left _ _).trans (le_max_right _ _)))
  have hp₃ := hrange.trans (inv_anti₀ hc₃ ((le_max_right _ _).trans (le_max_right _ _)))
  have hγlt : γ < 1 := (hγδ.trans (min_le_left _ _)).trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hh : 0 < h := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγlt).ne))
  let t := k - 1 - J
  have ht : (t : ℤ) = (k : ℤ) - 1 - (J : ℤ) := by
    dsimp only [t]
    rw [Nat.cast_sub (by omega : J ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hc : c = ladderScale g₀ h t := by dsimp only [c, m, ladderScale]; rw [ht]; ring
  have hnc : n + 2 ≤ c := by rw [hc]; exact hg₀.trans (le_add_of_nonneg_right (by positivity))
  have hs : S c < ⊤ := by
    rw [hc]
    exact ENNReal.lt_top_of_mul_ne_top_right (hist.2 t t le_rfl (Nat.sub_le ..)).2.ne (by norm_num)
  have hs₀ : S c ≠ 0 := by
    have hh := hist.1.trans ((le_max_left _ _).trans (hist.2 t t le_rfl (Nat.sub_le ..)).1)
    rw [← hc] at hh
    intro he
    rw [he, mul_zero] at hh
    exact (by norm_num : ¬ (1 / 2 : ℝ≥0∞) ≤ 0) hh
  let s := (S c).toReal
  have hsR : 0 < s := ENNReal.toReal_pos hs₀ hs.ne
  let μ := M.P.toMeasure
  let H := fun z' ↦ observationMatrix M n e' obs p z' c
  let sig := twoLevelSigma M m L c
  let Θ := b m - b L
  let A (f : Vec d → Vec d → ℝ) := latticeAverage 0 (L - 2) (m - 2)
    (fun z ↦ latticeAverage z (c - 2) (L - 2) (f z))
  let R (z z' : Vec d) := ∫ ω, bandFrobeniusCLM (sig z z' ω) (H z' ω) ∂μ
  let M₁ := firstVariation M n e' obs p m L c
  have hCov := hcov γ hγ hγ₁ p hp hp₁ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist
  obtain ⟨hAvgMeas, hAvg⟩ := haveg p hp hp₂ n e' he' obs g₀ hg₀ hg₁ k hk hist
  obtain ⟨hM₁, hRed⟩ := hred γ hγ hγ₃ p hp hp₃ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist
  have hRed' : |M₁ - p * A R| ≤ C₃ * p ^ 2 * γ * s := (div_le_iff₀ hsR).mp hRed
  have hz₀ (k : ℤ) : triadicLatticePoint (d := d) k 0 = 0 := by
    change (3 : ℝ) ^ k • (fun l : Fin d ↦ ((0 : Fin d → ℤ) l : ℝ)) = 0
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  have hH₀ : Integrable (H 0) μ := by
    have hh := (hCov 0 (zero_mem_band_cellIndex _ _) 0 (zero_mem_band_cellIndex _ _)).1
    change Integrable (H (triadicLatticePoint (L - 2) 0 + triadicLatticePoint (c - 2) 0)) μ at hh
    simpa only [hz₀, add_zero] using hh
  let B₀ := ∫ ω, H 0 ω ∂μ
  obtain ⟨htrace, hBound⟩ := observationMatrix_mean_pairing_bound M n c hnc p hp e' obs hH₀
  have hMean (x : Vec d) : (∫ ω, H x ω ∂μ) = B₀ := by
    have hshift : H x = H 0 ∘ ShellField.translateSequence x := by
      funext ω
      simp only [H, Function.comp_apply, observationMatrix_eq_latticeAverage]
      exact observation_matrix_cube_translate M hR n c hnc x e' he' obs p ω
    have hmp := (shellLaw_invariant M hR x 1 (Matrix.orthogonalGroup (Fin d) ℝ).one_mem).1
    have hh : AEStronglyMeasurable (H 0) (μ.map (ShellField.translateSequence x)) := by
      rw [hmp.map_eq]
      exact hH₀.aestronglyMeasurable
    rw [hshift]
    calc
      _ = ∫ ω, H 0 ω ∂μ.map (ShellField.translateSequence x) :=
        (integral_map hmp.measurable.aemeasurable hh).symm
      _ = _ := by rw [hmp.map_eq]
  let α := cellIndex d (L - 2) (m - 2)
  let β := cellIndex d (c - 2) (L - 2)
  have hLm : L - 2 ≤ m - 2 := by dsimp only [L]; omega
  have hcL : c - 2 ≤ L - 2 := by
    have hh' : 0 ≤ (J : ℤ) * h := mul_nonneg (by positivity) hh.le
    have he : L - c = (J : ℤ) * h := by dsimp only [L, c]; ring
    omega
  have hα : α.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d (L - 2) (m - 2)).ncard ≠ 0
    rw [Prelim.ncard_cellIndex hLm]; positivity)
  have hβ : β.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d (c - 2) (L - 2)).ncard ≠ 0
    rw [Prelim.ncard_cellIndex hcL]; positivity)
  let := hα.fintype
  let := hβ.fintype
  let : Nonempty α := ⟨⟨0, zero_mem_band_cellIndex _ _⟩⟩
  let : Nonempty β := ⟨⟨0, zero_mem_band_cellIndex _ _⟩⟩
  let x (a : α × β) := triadicLatticePoint (L - 2) a.1.val
  let y (a : α × β) := x a + triadicLatticePoint (c - 2) a.2.val
  let r : ℝ := (Fintype.card (α × β) : ℝ)⁻¹
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hcard : r * (Fintype.card (α × β) : ℝ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  have hA (f : Vec d → Vec d → ℝ) : A f = r * ∑ a : α × β, f (x a) (y a) := by
    simp only [A, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      div_eq_inv_mul, zero_add, r, Fintype.card_prod, Nat.cast_mul, Set.fintypeCard_eq_ncard,
      α, β, Fintype.sum_prod_type, x, y, ← Finset.mul_sum]
    simp only [← mul_assoc, ← one_div, one_div_mul_one_div]
    rfl
  let P (a : α × β) := ∫ ω, sig (x a) (y a) ω ∂μ
  let W (a : α × β) := ∫ ω, bandFrobeniusCLM (sig (x a) (y a) ω) (H (y a) ω - B₀) ∂μ
  let G : Mat d := r • ∑ a, P a
  have hG : ‖G - Θ • (1 : Mat d)‖ ≤ C₂ * p * γ := by
    have he : G = fun i j ↦ A (fun z z' ↦ (∫ ω, sig z z' ω ∂μ) i j) := by
      ext i j
      simp only [G, hA, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, P]
    rw [he]
    exact hAvg
  have hW (a : α × β) : |W a| ≤ C₁ * p * γ * s := by
    have hh := (hCov a.1.val a.1.property a.2.val a.2.property).2.2
    change |∫ ω, bandFrobeniusCLM (sig (x a) (y a) ω)
      (H (y a) ω - ∫ ω', H (y a) ω' ∂μ) ∂μ| ≤ _
      at hh
    rw [hMean] at hh
    exact hh
  have hpair (a : α × β) : R (x a) (y a) = W a + bandFrobeniusCLM B₀ (P a) := by
    let U := sig (x a) (y a)
    let w (ω : ℤ → ShellField d) := bandFrobeniusCLM (U ω) (H (y a) ω - B₀)
    let v (ω : ℤ → ShellField d) := bandFrobeniusCLM B₀ (U ω)
    have hU : Integrable U μ := hAvgMeas a.1.val a.1.property a.2.val a.2.property
    have hw : Integrable w μ := by
      have hh := (hCov a.1.val a.1.property a.2.val a.2.property).2.1
      change Integrable (fun ω ↦ bandFrobeniusCLM (U ω) (H (y a) ω - ∫ ω', H (y a) ω' ∂μ)) μ at hh
      simpa only [hMean] using hh
    have hv : Integrable v μ := (bandFrobeniusCLM B₀).integrable_comp hU
    have he (ω) : bandFrobeniusCLM (U ω) (H (y a) ω) = w ω + v ω := by
      dsimp only [w, v]
      rw [bandFrobeniusCLM_comm B₀, ← map_add, sub_add_cancel]
    change (∫ ω, bandFrobeniusCLM (U ω) (H (y a) ω) ∂μ) = _
    simp_rw [he]
    rw [integral_add hw hv, (bandFrobeniusCLM B₀).integral_comp_comm hU]
  have hdecomp : A R - Θ * s = r * ∑ a, W a + bandFrobeniusCLM B₀ (G - Θ • (1 : Mat d)) := by
    rw [hA, Finset.sum_congr rfl (fun a _ ↦ hpair a), Finset.sum_add_distrib, mul_add,
      map_sub, show bandFrobeniusCLM B₀ G = r * ∑ a, bandFrobeniusCLM B₀ (P a) by
        simp only [G, map_smul, smul_eq_mul, map_sum],
      map_smul, smul_eq_mul, bandFrobeniusCLM_comm B₀ 1, bandFrobeniusCLM_one]
    rw [show Matrix.trace B₀ = s from htrace]
    ring
  have hEst : |A R - Θ * s| ≤ (C₁ + C₂) * p * γ * s := by
    have hW' : |r * ∑ a, W a| ≤ C₁ * p * γ * s := by
      rw [abs_mul, abs_of_nonneg hr]
      calc
        _ ≤ r * ∑ a, |W a| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr
        _ ≤ r * ∑ _ : α × β, C₁ * p * γ * s :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hW a) hr
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hcard, one_mul]
    rw [hdecomp]
    calc
      _ ≤ |r * ∑ a, W a| + |bandFrobeniusCLM B₀ (G - Θ • (1 : Mat d))| := abs_add_le _ _
      _ ≤ C₁ * p * γ * s + ‖G - Θ • (1 : Mat d)‖ * s := add_le_add hW'
        (by rw [bandFrobeniusCLM_comm]; exact hBound _)
      _ ≤ C₁ * p * γ * s + (C₂ * p * γ) * s :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hG hsR.le)
      _ = _ := by ring
  refine ⟨hM₁, ?_⟩
  change |M₁ - p * Θ * s| ≤ _
  rw [show M₁ - p * Θ * s = (M₁ - p * A R) + p * (A R - Θ * s) by ring]
  calc
    _ ≤ |M₁ - p * A R| + |p * (A R - Θ * s)| := abs_add_le _ _
    _ ≤ C₃ * p ^ 2 * γ * s + p * ((C₁ + C₂) * p * γ * s) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ p)]
      exact add_le_add hRed' (mul_le_mul_of_nonneg_left hEst (by linarith))
    _ ≤ _ := by nlinarith only [show 0 ≤ p ^ 2 * γ * s by positivity]

end

end AZCondensed.Slopes
