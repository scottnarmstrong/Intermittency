module

public import IntermittentField.Exponents.Quenched.Step4.Low
public import IntermittentField.Exponents.Quenched.Step4.Mono
public import IntermittentField.Exponents.Quenched.Step4.ProbY
public import IntermittentField.Exponents.Quenched.Step4.Seq
public import IntermittentField.Exponents.Quenched.Upper
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Inviscid.Limit.Solution

/-!
# Step 4: the lower bound for one realization and almost surely (08:303-308).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 4: the exponent of the cell averages over `□_k` (08:303-308) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

theorem quenched_lower_det {d : ℕ} [NeZero d] {k : ℤ} (hk0 : k ≤ 0) {ω : ℤ → ShellField d}
    {μω : VectorMeasure (Vec d) (Mat d)} (hpsd : ∀ E, MeasurableSet E → (μω E).PosSemidef)
    (hfr : ∀ (n : ℤ) (y : Fin d → ℤ), ball (latticePt n y) ((3 : ℝ) ^ n / 2) ⊆ closure (cube 0 0) →
      μω (frontier (ball (latticePt n y) ((3 : ℝ) ^ n / 2))) = 0)
    {ξ : Vec d} (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ k, ξ k * inviscidSolution 0 (Pi.single k 1) ω x)
    {γ CY CU mU : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hCY : 0 < CY) (hCU : 0 < CU)
    (hY : ∀ᶠ j : ℕ in atTop, ∀ y ∈ cellIndex d (-(j : ℤ)) 0,
      cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2) ⊆ cube 0 0 →
        vecDot ξ (matVecMul ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
            μω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) ≤
          CY * ((j : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * j)) *
            cubeOscillation (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2)) (-(j : ℤ) + 2) (inviscidSolution 0 ξ ω) ^ 2)
    (hU : ∀ᶠ j : ℕ in atTop, cellAvg (cellIndex d (-(j : ℤ)) k) (fun y ↦
        vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ω) ξ)) ≤
          CU * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j) * mU)
    (hch : ∀ (k' : ℤ) (y : Fin d → ℤ), cube (latticePt (k' + 1) y) (k' + 1) ⊆ cube 0 0 → ∀ a b : Fin d,
      inviscidCellMatrix 0 (latticePt (k' + 1) y) (k' + 1) ω a b =
        cellAvg (cellIndex d k' (k' + 1)) (fun w ↦ inviscidCellMatrix 0 (latticePt k' (3 • y + w.1)) k' ω a b))
    (hpos : 0 < vecDot ξ (matVecMul (μω (cube 0 k)) ξ)) :
    Tendsto (fun N : ℕ ↦ Real.logb 3 (cellAvg (cellIndex d (-(N : ℤ)) k) (fun y ↦
      vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ))) / N)
      atTop (𝓝 γ) := by
  obtain ⟨c, K, j₀, hc, hK, HL⟩ := quenched_hlow hk0 hpsd hfr hlin hCY hY hpos
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hU
  set a : ℕ → ℝ := fun n ↦ cellAvg (cellIndex d (-(n : ℤ)) k) (fun y ↦
    vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(n : ℤ)) y) (-(n : ℤ)) ω) ξ)) with ha
  set j₁ : ℕ := max (max j₀ N1) (-k).toNat with hj₁
  have hj₁k : ∀ n : ℕ, j₁ ≤ n → -k ≤ (n : ℤ) := fun n hn ↦ by
    have := le_of_max_le_right hn; omega
  have hCk : (0 : ℝ) < (3 : ℝ) ^ (k * (d : ℤ)) := by positivity
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ div_nonneg (finsum_nonneg fun y ↦ vecNormSq_nonneg _) (Nat.cast_nonneg _)
  have hE : ∀ n : ℕ, -k ≤ (n : ℤ) → exoscCells (cube (0 : Vec d) k) ω ξ 2 (n : ℤ) = (3 : ℝ) ^ (k * (d : ℤ)) * a n :=
    fun n hn ↦ quenched_exoscCells_eq hk0 hn ω ξ
  have hρ0 : (0 : ℝ) < (3 : ℝ) ^ (-((2 + 1) / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hρ : (3 : ℝ) ^ (-((2 + 1) / 2 : ℝ)) ≤ 1 / 3 := by
    have : (3 : ℝ) ^ (-((2 + 1) / 2 : ℝ)) ≤ (3 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact this.trans (by rw [Real.rpow_neg_one, one_div])
  refine quenched_seq_lower (b := a) (A := CU * max mU 1) (c := c) (K := K * (3 : ℝ) ^ (k * (d : ℤ)))
    (j₁ := j₁) (by positivity) hc (by positivity) hγ hγ4 hρ0 hρ ha0 ?_ ?_ ?_
  · intro n hn
    have h1 := hN1 n (le_of_max_le_right (le_of_max_le_left hn))
    have h2 : 0 ≤ CU * ((n : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * n) := by positivity
    calc a n ≤ CU * ((n : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * n) * mU := h1
      _ ≤ CU * ((n : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * n) * max mU 1 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) h2
      _ = _ := by ring
  · intro n m hn hnm
    refine Nat.le_induction le_rfl (fun t ht ih ↦ ih.trans ?_) m hnm
    have htk := hj₁k t (hn.trans ht)
    have hstep := quenched_cells_mono_det (k := -((t + 1 : ℕ) : ℤ)) (u := k) (by push_cast; omega) hk0 ξ
      (fun y hy ↦ hch _ y hy)
    have e1 : -((t + 1 : ℕ) : ℤ) + 1 = -(t : ℤ) := by push_cast; ring
    rw [e1] at hstep
    simp only [neg_mul] at hstep
    have s1 := quenched_exoscCells_set hk0 htk ω ξ
    have s2 := quenched_exoscCells_set hk0 (by push_cast; omega : -k ≤ ((t + 1 : ℕ) : ℤ)) ω ξ
    have key : exoscCells (cube (0 : Vec d) k) ω ξ 2 (t : ℤ) ≤
        exoscCells (cube (0 : Vec d) k) ω ξ 2 ((t + 1 : ℕ) : ℤ) := by
      rw [s1, s2]; exact hstep
    rw [hE t htk, hE (t + 1) (by push_cast; omega)] at key
    exact le_of_mul_le_mul_left key hCk
  · intro j hj
    refine (HL j (le_of_max_le_left (le_of_max_le_left hj))).trans (le_of_eq ?_)
    have hE' : ∀ n : ℕ, exoscCells (cube (0 : Vec d) k) ω ξ 2 (((j + (n - 2) : ℕ) : ℤ)) =
        (3 : ℝ) ^ (k * (d : ℤ)) * a (j + (n - 2)) := fun n ↦ hE _ (by have := hj₁k j hj; omega)
    simp only [hE']
    rw [ENNReal.ofReal_mul hK.le, mul_assoc]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul hCk.le]
    congr 1; ring

end

section
/-! ### Quenched exponents, Step 4: the lower bound holds almost surely, for all unit `ξ` and `-2 ≤ k ≤ 0` (08:303-308) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

theorem quenched_lower_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℤ, -2 ≤ k → k ≤ 0 → ∀ ξ : Vec d, vecNorm ξ = 1 →
        0 < vecDot ξ (matVecMul (μ ω (cube 0 k)) ξ) →
        Tendsto (fun N : ℕ ↦ Real.logb 3 (cellAvg (cellIndex d (-(N : ℤ)) k) (fun y ↦
          vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ))) / N)
          atTop (𝓝 γ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨CY, γY, hCY, hγY, HY⟩ := quenched_as_Y d hd cstar hcstar
  obtain ⟨CU, γU, hCU, hγU, HU⟩ := quenched_upper d hd cstar hcstar
  obtain ⟨γA, hγA, HC⟩ := quenched_children_ae d hd cstar hcstar
  obtain ⟨C0, γP, -, hγP, HP⟩ := isEnergyMeasure_properties d hd cstar hcstar
  obtain ⟨γ3, h3, HL⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨min (min (min γY γU) (min γA γP)) (min γ3 (1 / 4)), lt_min (lt_min (lt_min hγY hγU)
    (lt_min hγA hγP)) (lt_min h3 (by norm_num)), (min_le_right _ _).trans (min_le_right _ _),
    fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨h1, h2⟩, h4, h5⟩, h6, h7⟩ := hle
  obtain ⟨HP1, HP2, -⟩ := HP γ hγ h5 M hM hrot μ hμ
  have hfr : ∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (y : Fin d → ℤ),
      ball (latticePt n y) ((3 : ℝ) ^ n / 2) ⊆ closure (cube 0 0) →
        μ ω (frontier (ball (latticePt n y) ((3 : ℝ) ^ n / 2))) = 0 := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun y ↦ ?_
    by_cases hb : ball (latticePt n y) ((3 : ℝ) ^ n / 2) ⊆ closure (cube 0 0)
    · filter_upwards [(HP2 (latticePt n y) ((3 : ℝ) ^ n / 2) (by positivity) hb).2] with ω hω _ using hω
    · exact ae_of_all _ fun ω h ↦ absurd h hb
  obtain ⟨α, -, HL'⟩ := HL γ hγ h6
  have hlin : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, inviscidSolution 0 ξ ω =
      fun x ↦ ∑ k, ξ k * inviscidSolution 0 (Pi.single k 1) ω x := by
    filter_upwards [(HL' M hM hrot).2] with ω h ξ
    exact exosc_linear_sum (U := fun ξ ↦ inviscidSolution 0 ξ ω) (fun a b ξ η ↦ h 0 a b ξ η) ξ
  filter_upwards [HY γ hγ h1 M hM hrot μ hμ, HU γ hγ h2 M hM hrot μ hμ, HC γ hγ h4 M hM hrot,
    HP1, hfr, hlin] with ω hY ⟨mU, hU⟩ hch hpsd hfrω hlinω k hk1 hk2 ξ hξ hpos
  exact quenched_lower_det hk2 hpsd hfrω (hlinω ξ) hγ h7 hCY hCU
    (hY.mono fun j hj y hy hsub ↦ hj y hy hsub ξ) (hU.mono fun j hj ↦ hj k hk1 hk2 ξ hξ) hch hpos

end

end IntermittentField
