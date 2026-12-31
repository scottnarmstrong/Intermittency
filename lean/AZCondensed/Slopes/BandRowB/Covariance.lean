module

public import AZCondensed.Frozen.Defs.twoLevelSigma
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Slopes.BandRowA.Trace
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Slopes.BandRowB.CellMatrixBounds
import AZCondensed.Slopes.BandRowB.CovarianceHolder
import AZCondensed.Slopes.BandRowB.LinearCovariance
import AZCondensed.Slopes.BandRowB.MatrixReadout
import AZCondensed.Slopes.Real.CovarianceAbsorption
import AZCondensed.Prelim.Grid.Partition

/-! The covariance between the slope and the centered fine observation matrix. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped ENNReal BigOperators Matrix.Norms.L2Operator Topology

namespace AZCondensed.Slopes

noncomputable section

private theorem exists_band_covariance_prefactor_le :
    ∃ δ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ δ → ∀ p : ℝ, 2 ≤ p →
      let h : ℝ := blockLength γ
      (p + h ^ 4 * Real.sqrt p) *
        Real.sqrt (min 1 (p ^ (5 / 2 : ℝ) * h * Real.sqrt γ)) ≤ 2 * p := by
  have he : ∀ᶠ γ : ℝ in 𝓝[>] 0,
      (blockLength γ : ℝ) ^ (21 / 5 : ℝ) * γ ^ (1 / 10 : ℝ) < 1 :=
    covariance_prefactor_le_and_tendsto_zero.2 (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp he
  refine ⟨δ, hδ, ?_⟩
  intro γ hγ hγδ p hp h
  let r := Real.sqrt (min 1 (p ^ (5 / 2 : ℝ) * h * Real.sqrt γ))
  have hr : r ≤ 1 := (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq Real.sqrt_one
  have hp0 : 0 < p := by linarith
  have h₁ := (covariance_prefactor_le_and_tendsto_zero.1 γ hγ p hp).trans (hsmall ⟨hγ, hγδ⟩).le
  change h ^ 4 / Real.sqrt p * r ≤ 1 at h₁
  have h₂ : h ^ 4 * Real.sqrt p * r ≤ p := by
    have hh := mul_le_mul_of_nonneg_right h₁ hp0.le
    have he : h ^ 4 / Real.sqrt p * r * p = h ^ 4 * Real.sqrt p * r := by
      calc
        _ = h ^ 4 / Real.sqrt p * r * (Real.sqrt p * Real.sqrt p) := by rw [Real.mul_self_sqrt hp0.le]
        _ = _ := by field_simp [Real.sqrt_ne_zero'.mpr hp0]
    rw [he, one_mul] at hh
    exact hh
  change (p + h ^ 4 * Real.sqrt p) * r ≤ _
  rw [add_mul]
  exact (add_le_add ((mul_le_mul_of_nonneg_left hr hp0.le).trans_eq (mul_one p)) h₂).trans_eq (by ring)

local instance bandCovarianceMatrixContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

/-- Equation (8.45). The signed covariance of the slope with the fine observation matrix is bounded
by the observation moment times the order and disorder strength. -/
theorem slope_cell_matrix_covariance_of_inputs (d J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (l_obs :
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :=
        (⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
          inferInstance) ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) :=
        {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2)),
      Measurable (observationVector M n e' none z m y) ∧
      @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
        (observationVector M n e' none z m y) ∧
      (Book.Ch02.vecNorm e' = 1 →
        observationNeighborhood y n ⊆ cube z (m - 1) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
        let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
          observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
        Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
      (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
      (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
      (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
      Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
      ∀ q : ℝ, 1 ≤ q →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
        (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
          ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ))
    (e_slopes_lin :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m L c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L →
      (J : ℤ) * blockLength γ ≤ L - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
      ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      ∃ G : ℤ → ShellField d → Mat d,
      (∀ ω, twoLevelSigmaLin M m L c z z' ω = ∑ r ∈ Finset.Ioc c m, G r (ω r)) ∧
      (∀ r ∈ Finset.Ioc c m, Measurable (G r) ∧ (∫ ω, G r (ω r) ∂M.P.toMeasure) = 0) ∧
      ∀ q : ℝ, 1 ≤ q →
        (∀ r ∈ Finset.Ioc c m, MemLp (fun ω ↦ G r (ω r)) (ENNReal.ofReal q) M.P.toMeasure) ∧
        ∑ r ∈ Finset.Ioc c m, eLpNorm (fun ω ↦ G r (ω r)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)))
    (e_obs_moment : ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
    (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n)
    (z : Fin d → ℤ),
    observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      observationMoment M n e' none p m z = structureFunction M n e e' p m))
    (fluctuation_combine :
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
        let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
        ∀ z : Fin d → ℤ,
        let x : Vec d := (3 : ℝ) ^ (L' - 2) • fun i ↦ (z i : ℝ)
        let H (ω : ℤ → ShellField d) : Mat d := fun i j ↦
          latticeAverage x n (L' - 2) (fun y ↦
            powerRankOne p (observationVector M n e' obs x L' y ω) i j)
        (∫⁻ ω, ENNReal.ofReal ‖H ω - ∫ ω', H ω' ∂M.P.toMeasure‖ ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C * p ^ (5 / 2 : ℝ) * (h : ℝ) * Real.sqrt γ) * S L')
    (e_slopes_cm :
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
        let sig := twoLevelSigma M m L c z z'
        let U := twoLevelSigmaLin M m L c z z'
        let Z := observationTilt M n e' obs p z' c
        let μ := M.P.toMeasure
        AEMeasurable sig μ ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, ENNReal.ofReal (1 + Z ω) * (ENNReal.ofReal ‖sig ω‖) ^ q ∂μ) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
        (∫⁻ ω, ENNReal.ofReal (1 + Z ω) * (ENNReal.ofReal ‖sig ω - U ω‖) ^ (2 : ℝ) ∂μ) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * γ * (p + (h : ℝ) ^ 4 * Real.sqrt p)) ∧
        C * γ * (p + (h : ℝ) ^ 4 * Real.sqrt p) ≤ C * Real.sqrt (γ / h)) :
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
      Integrable H μ ∧ Integrable F μ ∧ |∫ ω, F ω ∂μ| ≤ C * p * γ * (S c).toReal := by
  obtain ⟨C₀₁, δ₁, hC₀₁, hδ₁, _, hlin⟩ :=
    linear_slope_indep_centered_cell_of_inputs d J hJ cstar l_obs e_slopes_lin
  obtain ⟨C₀₂, C₂, δ₂, hC₀₂, hC₂, hδ₂, _, hfluct⟩ :=
    cell_matrix_fluctuation_of_inputs (d := d) e_obs_moment J hJ cstar fluctuation_combine
  obtain ⟨C₀₃, C₃, δ₃, hC₀₃, hC₃, hδ₃, _, hcm⟩ := e_slopes_cm
  obtain ⟨δ₄, hδ₄, hpref⟩ := exists_band_covariance_prefactor_le
  let C₀ := max C₀₁ (max C₀₂ C₀₃)
  have hc₁ : 0 < C₀₁ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀₁)
  have hc₂ : 0 < C₀₂ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀₂)
  have hc₃ : 0 < C₀₃ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀₃)
  have hC₀ : 256 ≤ C₀ := ((le_max_left _ _).trans hC₀₁).trans (le_max_left _ _)
  let C := (d : ℝ) ^ 2 * C₃ * Real.sqrt C₂ * 2 + 1
  let δ := min C₀⁻¹ (min δ₁ (min δ₂ (min δ₃ δ₄)))
  refine ⟨C₀, C, δ, hC₀₁.trans (le_max_left _ _), by dsimp only [C]; positivity,
    lt_min (inv_pos.mpr (by linarith)) (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄))), min_le_left _ _, ?_⟩
  intro γ hγ hγδ p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L c
    a ha b hb z z' H sig μ F
  have hγrest := hγδ.trans (min_le_right _ _)
  have hγ₁ := hγrest.trans (min_le_left _ _)
  have hγrest' := hγrest.trans (min_le_right _ _)
  have hγ₂ := hγrest'.trans (min_le_left _ _)
  have hγ₃ := (hγrest'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ₄ := (hγrest'.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hp₁ := hrange.trans (inv_anti₀ hc₁ (le_max_left _ _))
  have hp₂ := hrange.trans (inv_anti₀ hc₂ ((le_max_left _ _).trans (le_max_right _ _)))
  have hp₃ := hrange.trans (inv_anti₀ hc₃ ((le_max_right _ _).trans (le_max_right _ _)))
  have hγlt : γ < 1 := (hγδ.trans (min_le_left _ _)).trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hh : 0 < h := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγlt).ne))
  have hhR : 0 < (h : ℝ) := Int.cast_pos.2 hh
  have hpr : p ≤ (γ * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hg := mul_pos hγ hhR
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hg.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hg)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hg.le, ← mul_assoc, one_pow]
    exact hrange.trans (inv_le_one_of_one_le₀ (by linarith))
  let t := k - 1 - J
  have ht : (t : ℤ) = (k : ℤ) - 1 - (J : ℤ) := by
    dsimp only [t]
    rw [Nat.cast_sub (by omega : J ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hc : c = ladderScale g₀ h t := by dsimp only [c, m, ladderScale]; rw [ht]; ring
  have hs : S c < ⊤ := by
    rw [hc]
    exact ENNReal.lt_top_of_mul_ne_top_right (hist.2 t t le_rfl (Nat.sub_le ..)).2.ne (by norm_num)
  have hcl : c - 2 ≤ L - 2 := by
    have h := mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le
    have h' : L - c = (J : ℤ) * (blockLength γ) := by dsimp only [L, c]; ring
    change 0 ≤ (J : ℤ) * blockLength γ at h
    omega
  have hz' : z' ∈ Set.range (triadicLatticePoint (c - 2)) := by
    rw [← Prelim.range_latticePoint_add_eq hcl a]
    exact ⟨b, rfl⟩
  obtain ⟨az, haz⟩ := hz'
  let U := twoLevelSigmaLin M m L c z z'
  let Q (ω : ℤ → ShellField d) := H ω - ∫ ω', H ω' ∂μ
  let D (ω : ℤ → ShellField d) := sig ω - U ω
  let W (ω : ℤ → ShellField d) := 1 + observationTilt M n e' obs p z' c ω
  let s := (S c).toReal
  let r := min 1 (p ^ (5 / 2 : ℝ) * (h : ℝ) * Real.sqrt γ)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  obtain ⟨_, hU, hH, hLinInt, hLin⟩ :=
    hlin γ hγ hγ₁ p hp hp₁ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb
  obtain ⟨hsig, _, hMoment, _⟩ :=
    hcm γ hγ hγ₃ p hp hp₃ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb
  have hD : AEMeasurable D μ := hsig.sub hU.aestronglyMeasurable.aemeasurable
  have hQ : AEMeasurable Q μ :=
    hH.aestronglyMeasurable.aemeasurable.sub aemeasurable_const
  have hz₀ : (3 : ℝ) ^ (c - 2) • (fun i ↦ (az i : ℝ)) = z' := haz
  have hc' : ladderScale g₀ (blockLength γ) t = c := hc.symm
  have hc'' : ladderScale g₀ (blockLength γ) k - ((J : ℤ) + 1) * blockLength γ = c := rfl
  have hHeq : H = fun ω l i ↦
      latticeAverage z' n (c - 2) (fun y ↦ powerRankOne p (observationVector M n e' obs z' c y ω) l i) :=
    funext (observationMatrix_eq_latticeAverage M n e' obs p z' c)
  have hpt (ω) : ‖Q ω‖ ≤ W ω * s := by
    have hw := cell_matrix_fluctuation_weight_of_inputs e_obs_moment M γ cstar hM hR n g₀ hg₀
      p hp hpr e' he' obs (k - 1) t (Nat.sub_le ..) hist az ω
    have he := hw.1.trans_eq hw.2
    dsimp only at he
    simp_rw [hc', hz₀] at he
    change ‖H ω - ∫ ω', H ω' ∂μ‖ ≤ W ω * s
    rw [hHeq]
    exact he
  have hm₁ : (∫⁻ ω, ENNReal.ofReal ‖Q ω‖ ∂μ) ≤ ENNReal.ofReal (C₂ * r) * ENNReal.ofReal s := by
    have hf := hfluct γ hγ hγ₂ p hp hp₂ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist az
    dsimp only at hf
    simp_rw [hc'', hz₀] at hf
    change (∫⁻ ω, ENNReal.ofReal ‖H ω - ∫ ω', H ω' ∂μ‖ ∂μ) ≤ _
    rw [ENNReal.ofReal_toReal hs.ne, hHeq]
    exact hf
  let B := C₃ * γ * (p + (h : ℝ) ^ 4 * Real.sqrt p)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hF : 0 ≤ C₂ * r := mul_nonneg hC₂.le hr
  obtain ⟨hI, hBound⟩ := integral_frobenius_pairing_le_weighted μ D Q hD hQ W s B (C₂ * r)
    ENNReal.toReal_nonneg hB hF hpt hMoment hm₁
  let G (ω : ℤ → ShellField d) : ℝ := ∑ i : Fin d, ∑ j : Fin d, D ω i j * Q ω i j
  let I (ω : ℤ → ShellField d) : ℝ := ∑ i : Fin d, ∑ j : Fin d, U ω i j * Q ω i j
  have hFG : F = G + I := by
    funext ω
    simp only [F, G, I, D, Q, Pi.add_apply, ← Finset.sum_add_distrib, Matrix.sub_apply, ← add_mul,
      sub_add_cancel]
  have hG : Integrable G μ := hI
  have hI' : Integrable I μ := hLinInt
  rw [hFG]
  refine ⟨hH, hG.add hI', ?_⟩
  have he : (∫ ω, (G + I) ω ∂μ) = ∫ ω, G ω ∂μ := by
    change (∫ ω, G ω + I ω ∂μ) = _
    rw [integral_add hG hI', show (∫ ω, I ω ∂μ) = 0 from hLin, add_zero]
  rw [he]
  refine hBound.trans ?_
  have hscale : (p + (h : ℝ) ^ 4 * Real.sqrt p) * Real.sqrt r ≤ 2 * p :=
    hpref γ hγ hγ₄ p hp
  rw [Real.sqrt_mul hC₂.le]
  calc
    _ = ((d : ℝ) ^ 2 * C₃ * Real.sqrt C₂ * γ * s) *
        ((p + (h : ℝ) ^ 4 * Real.sqrt p) * Real.sqrt r) := by dsimp only [B]; ring
    _ ≤ ((d : ℝ) ^ 2 * C₃ * Real.sqrt C₂ * γ * s) * (2 * p) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = ((d : ℝ) ^ 2 * C₃ * Real.sqrt C₂ * 2) * p * γ * s := by ring
    _ ≤ _ := by dsimp only [C]; gcongr; linarith

end

end AZCondensed.Slopes
