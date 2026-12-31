module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.height
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Dissipation.Moments.Osc.Directional
import IntermittentField.Dissipation.Moments.Osc.Products
import IntermittentField.Dissipation.Moments.Osc.Weights
import IntermittentField.Frozen.eq_cubeMatrix_iff
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Heights.Profile
import LagrangianIntermittency.Cubes.Oscillation.Arith
import LagrangianIntermittency.Cubes.Oscillation.Assemble
import LagrangianIntermittency.Cubes.Oscillation.Chain
import LagrangianIntermittency.Cubes.Oscillation.Count
import LagrangianIntermittency.Similarity.Moments.Err
import ScalarMultifractal.Typical.Height.Gradient

/-! # The oscillation above the cells at the orders between one and two (Proposition 10.8, Step 4)

Source: `sections/10b-heights.tex:73`. The backward chain of *The intermittent field* bounds the oscillation `M_{n+3}`
by a weighted sum of the mean gradients of the ancestors; with `exists_ancestor_moment`, Minkowski's inequality in
`L^r`, `r ≥ 1`, and Hölder's inequality with the exponents `r h` and `r'` give its moment of order `r`, also for
`r < 2`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

variable {d : ℕ}

/-- The ancestor of scale `k` of a cell of `□_{m-2}` lies in `□_m`, and `𝔹ξ` is the mean gradient on it. -/
private theorem cubeAverage_ancestor [NeZero d] (M : ABKModel d) (ξ : Vec d) {n k m : ℤ} (hnk : n ≤ k)
    (hkm : k + 2 ≤ m) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
    cubeAverage M.nu_pos m 0 ω (cube (latticePt n (SecondOrder.soCentre n (k + 2) y)) k) ξ =
      matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n (SecondOrder.soCentre n (k + 2) y)) k) ω) ξ := by
  have hm : SecondOrder.soCentre n m y = 0 :=
    SecondOrder.soCentre_eq (by omega) (fun _ ↦ dvd_zero _) (by simpa only [sub_zero] using hy)
  have h := (SecondOrder.soFresh_domain (by omega : n + 2 ≤ k + 2) hkm y).2.1
  rw [hm, show k + 2 - 2 = k by ring, TwoLevel.latticePt_zero] at h
  exact ((eq_cubeMatrix_iff M.nu_pos m 0 _ (cube_isDomain _ _) h ω _).1 rfl ξ).symm

/-- The moments of the mean gradients in the chain, uniformly in the scale. -/
private theorem exists_factor_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ (blockLength κ γ : ℝ) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n m J i : ℤ, n + 3 ≤ i → J + 2 ≤ m → n + 2 ≤ m →
      molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ Top : ℝ, 0 ≤ Top → ∀ p : ℝ, 1 ≤ p → p ≤ 5 / 2 →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ liosc_F M ξ n m J Top i y ω ^ p) ∂M.P.toMeasure ≤
        ENNReal.ofReal (((1 + Top) * Real.exp (growthExponent d p / p * height M.nu γ cstar m n +
          C * (1 + height M.nu γ cstar m n / blockLength κ γ))) ^ p) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := exists_ancestor_moment d hd cstar hcstar κ hκ
  refine ⟨C, γ₀, hC, hγ₀, fun γ hγ hle hh M hM hrot ξ hξ n m J i hni hJm hnm hρ Top hTop p hp hpP ↦ ?_⟩
  set h : ℝ := (blockLength κ γ : ℝ)
  have hH0 : 0 ≤ height M.nu γ cstar m n := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hA0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  by_cases hiJ : i ≤ J
  · have hkm : i - 3 + 2 ≤ m := by omega
    have hρ' := (Corollaries.LLN.molecularRatio_anti (ν := M.nu) hγ hcstar.1 (by omega : n + 2 ≤ i - 3 + 2)).trans hρ
    have hHk : height M.nu γ cstar m (i - 3) ≤ height M.nu γ cstar m n := by
      linarith only [(height_sub_mem (ν := M.nu) hγ hcstar.1 (m := m) (by omega : n ≤ i - 3) (by omega)).1]
    have key := (H γ hγ hle M hM hrot p hp hpP ξ hξ n (i - 3) m (by omega) hkm hρ').2
    have e (ω : ℤ → ShellField d) : (cellAvg (cellIndex d n (m - 2)) fun y ↦ liosc_F M ξ n m J Top i y ω ^ p) =
        cellAvg (cellIndex d n (m - 2)) fun y ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0
          (cube (latticePt n (SecondOrder.soCentre n (i - 3 + 2) y)) (i - 3)) ω) ξ) ^ p := by
      refine congrArg _ (funext fun y ↦ ?_)
      rw [← cubeAverage_ancestor M ξ (by omega) hkm y.2 ω, show i - 3 + 2 = i - 1 by omega]
      simp only [liosc_F, ite_eq_left hiJ]
    simp only [e]
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left (Real.exp_pos _).le
      (Real.one_le_rpow (by linarith) (by linarith)))
    have h1 : growthExponent d p * height M.nu γ cstar m (i - 3) ≤ growthExponent d p * height M.nu γ cstar m n :=
      mul_le_mul_of_nonneg_left hHk hA0
    have h2 : C * (1 + height M.nu γ cstar m (i - 3) / h) ≤ C * (1 + height M.nu γ cstar m n / h) := by gcongr
    have h3 : C * (1 + height M.nu γ cstar m n / h) ≤ C * (1 + height M.nu γ cstar m n / h) * p :=
      le_mul_of_one_le_right (by positivity) hp
    have h4 : (growthExponent d p / p * height M.nu γ cstar m n + C * (1 + height M.nu γ cstar m n / h)) * p =
        growthExponent d p * height M.nu γ cstar m n + C * (1 + height M.nu γ cstar m n / h) * p := by field_simp
    linarith only [h1, h2, h3, h4]
  · have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
    have : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
    refine limomA_lintegral_cellAvg_le M.P.toMeasure (cellIndex d n (m - 2))
      (fun y ω ↦ liosc_F M ξ n m J Top i y ω ^ p) (fun y ↦ ?_) (fun y ω ↦ ?_) fun y ↦ ?_
    all_goals simp only [liosc_F, ite_eq_right hiJ]
    · exact measurable_const
    · positivity
    · rw [lintegral_const, measure_univ, mul_one]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hTop ?_ (by linarith))
      refine le_trans (by linarith) (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_))
      positivity

/-- **The moments of the oscillation.** For `1 ≤ r`, `1/r = 1/(r h) + 1/r'` and `r' ≤ 5/2` the moment of order `r` of the
oscillation of `u_m[ξ]` on `y + □_{n+3}`, averaged over the cells `y + □_n` of `□_{m-2}`. -/
theorem exists_oscillation_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (kb : ℕ) (C γ₀ : ℝ), 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n m : ℤ, n + kb + 6 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      ∀ r r' : ℝ, 1 ≤ r → 1 ≤ r' → r' ≤ 5 / 2 → 1 / r = 1 / (r * blockLength κ γ) + 1 / r' →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ chainOscillation M m ξ n y (n + 3) ω ^ r)
          ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (growthExponent d r' / r' * height M.nu γ cstar m n +
          C * (1 + height M.nu γ cstar m n / blockLength κ γ)) ^ r) := by
  obtain ⟨kb, Kb, ε, -, hKb, hε, hε1, hchain⟩ := liosc_chain d hd
  obtain ⟨γσ, hγσ, hchain⟩ := hchain cstar hcstar κ hκ
  obtain ⟨C, γF, hC, hγF, hF⟩ := exists_factor_moment d hd cstar hcstar κ hκ
  set α : ℝ := Real.log 2 / ((kb + 2 : ℕ) : ℝ) with hα
  set β : ℝ := 4 * Real.log (4 * Kb) with hβ
  set Top : ℝ := Real.sqrt d * (3 : ℝ) ^ (kb + 2) * Kb with hTopdef
  have hα0 : 0 < α := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hβ0 : 0 < β := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hTop : 0 ≤ Top := by positivity
  obtain ⟨c₂, γA, hc₂, hγA, hA⟩ := liosc_A_moment d hd cstar hcstar hε hε1 hβ0 (div_pos hα0 hβ0) (kb + 2)
  obtain ⟨γh, hγh, -, hh⟩ := exists_threshold hκ.1 1 (5 / 2) hc₂
  set L : ℝ := (1 - Real.exp (-α))⁻¹ * Real.exp (α * (((kb + 2 : ℕ) : ℝ) + 1))
  have hL : 0 < L := mul_pos (inv_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))) (Real.exp_pos _)
  set K : ℝ := 1 + L * (3 * (1 + Top)) with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [show 0 ≤ L * (3 * (1 + Top)) by positivity]
  refine ⟨kb, C + Real.log K, min γσ (min γF (min γA γh)), by linarith [Real.log_nonneg hK1], by positivity,
    fun γ hγ hle M hM hrot ξ hξ n m hnm hρ r r' hr hr' hr'P hrr ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh1, hhγ, -⟩ := hh γ hγ hle.2.2.2
  set h : ℝ := (blockLength κ γ : ℝ)
  set H : ℝ := height M.nu γ cstar m n
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have := neZero_of_model M
  have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
  have : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  have hrh : 1 ≤ r * h := one_le_mul_of_one_le_of_one_le hr hh1
  have hrr' : r ≤ r' := by
    have h1 : 1 / r' ≤ 1 / r := by rw [hrr]; linarith [show 0 ≤ 1 / (r * h) by positivity]
    exact (one_div_le_one_div (by linarith) (by linarith)).1 h1
  have hrhc : r * h ≤ c₂ / γ := by
    rw [le_div_iff₀ hγ]
    refine le_trans ?_ hhγ
    gcongr
    exact hrr'.trans hr'P
  set j : ℤ := n + 3 with hj
  set J : ℤ := m - kb - 3 with hJ
  set Y : ℝ := (1 + Top) * Real.exp (growthExponent d r' / r' * H + C * (1 + H / h)) with hY
  have key := liosc_assemble M.P.toMeasure (cellIndex d n (m - 2)) (Finset.Icc j (J + 1))
    (w := fun i ↦ Real.exp (-α * ((i - j : ℤ) : ℝ)) * Real.exp (α * (((kb + 2 : ℕ) : ℝ) + 1))) (L := L)
    (A := fun i y ω ↦ liosc_A M ε β (α / β) (kb + 2) n m J j i y ω) (F := fun i y ω ↦ liosc_F M ξ n m J Top i y ω)
    (U := fun y ω ↦ chainOscillation M m ξ n y j ω) (r := r) (p := r * h) (q := r') (a := 3) (b := Y)
    (fun i _ ↦ by positivity) ?_ ?_ ?_ (fun i _ y ω ↦ (Real.exp_pos _).le) ?_ ?_ ?_ hr (by linarith) (by linarith) hrr
    (by norm_num) (by positivity) ?_ ?_
  · refine (liosc_pow_of_root (by linarith) (by positivity) key).trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    have e1 : L * (3 * Y) ≤ K * Real.exp (growthExponent d r' / r' * H + C * (1 + H / h)) := by
      rw [hY, hK]
      linarith [Real.exp_pos (growthExponent d r' / r' * H + C * (1 + H / h))]
    refine e1.trans ?_
    rw [← Real.exp_log (by linarith : 0 < K), ← Real.exp_add, Real.exp_log (by linarith : 0 < K)]
    refine Real.exp_le_exp.2 ?_
    linarith [mul_nonneg (Real.log_nonneg hK1) (show 0 ≤ H / h by positivity)]
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (osc_sum_decay_le hα0 j (J + 1)) (Real.exp_pos _).le
  · intro i hi y
    have hi' := Finset.mem_Icc.mp hi
    exact Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.max
      ((osc_measurable_badCount M (latticePt n y) m j _ (by omega) ε).sub_const _)))
  · intro i hi y
    have hi' := Finset.mem_Icc.mp hi
    unfold liosc_F
    split_ifs with hiJ
    · have h1 := osc_measurable_ancestor_norm M ξ (by omega : n ≤ i - 3) (by omega : i - 3 + 2 ≤ m) y
      rwa [show i - 3 + 2 = i - 1 by omega] at h1
    · exact measurable_const
  · intro i _ y ω
    unfold liosc_F
    split_ifs
    · exact vecNorm_nonneg _
    · exact hTop
  · intro y ω
    unfold chainOscillation cubeOscillation normalizedL2On
    positivity
  · exact fun y ω ↦ hchain γ hγ hle.1 M hM hrot ξ hξ n m hnm y y.2 ω j le_rfl (by omega) _ _ _ rfl rfl rfl
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    refine limomA_lintegral_cellAvg_le M.P.toMeasure (cellIndex d n (m - 2))
      (fun y ω ↦ liosc_A M ε β (α / β) (kb + 2) n m J j i y ω ^ (r * h)) (fun y ↦ ?_)
      (fun y ω ↦ Real.rpow_nonneg (Real.exp_pos _).le _) fun y ↦ ?_
    · refine (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.max
        ((osc_measurable_badCount M (latticePt n y) m j _ ?_ ε).sub_const _)))).pow_const _
      omega
    · refine (hA γ hγ hle.2.2.1 M hM hrot n m J j i hi'.1 (by omega) (by omega) y (r * h) (by linarith) hrhc).trans ?_
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
      exact ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_one_le (by norm_num) hrh)
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    exact hF γ hγ hle.2.1 hh1 M hM hrot ξ hξ n m J i (by omega) (by omega) (by omega) hρ Top hTop r' hr' hr'P

end ScalarMultifractal.Typical.Height
