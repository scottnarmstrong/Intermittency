module

public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Common.Rates.LogRate
public import QuenchedIntermittency.Separation.Upper.Cells
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Variance.Main.Cells
import IntermittentField.Inviscid.Limit.Holder
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Frozen.inviscidSolution_eq

/-! # The quenched upper bound of Theorem 3.10(b) at zero viscosity (`08-separation.tex:132`)

Deterministic part: if `u⁰_0[e_k]` is `α`-Hölder with constant `K` on `□̄_0` for every `k`, then for every
unit `ξ` and `r > 0`, `limsup_N N⁻¹ log₃ X⁰_{0,−N}(r;ξ) ≤ (1 − α) r`.  Each entry of `𝔹_Q` is at most
`K 3^{N(1−α)}` (`qisepUp_abs_volumeAverage_le`), so `|𝔹_Q ξ| ≤ d² K 3^{N(1−α)}` and the average of the `r`-th
powers is at most `(d² K)^r 3^{(1−α) r N}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Metric Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- Each entry of `𝔹^{(m,0)}_Q`, `Q = c + □_n`, is at most `K (3^n)^{α−1}` when `u⁰_m[e_k]` is `α`-Hölder with
constant `K` on a set containing `Q̄`. -/
theorem qisepUp_cellMatrix_apply_le [NeZero d] {m : ℤ} {c : Vec d} {n : ℤ} {ω : ℤ → ShellField d}
    {K α : ℝ} {R : Set (Vec d)} (hc : closedBall c ((3 : ℝ) ^ n / 2) ⊆ R)
    (hH : ∀ k : Fin d, ∀ x ∈ R, ∀ y ∈ R, |inviscidSolution m (Pi.single k 1) ω x -
      inviscidSolution m (Pi.single k 1) ω y| ≤ K * euclideanDist x y ^ α) (i k : Fin d) :
    |inviscidCellMatrix m c n ω i k| ≤ K * ((3 : ℝ) ^ n) ^ α * ((3 : ℝ) ^ n)⁻¹ := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  simp only [inviscidCellMatrix, Matrix.of_apply]
  rw [abs_mul, abs_inv, abs_of_pos h3]
  calc _ ≤ ((3 : ℝ) ^ n)⁻¹ * (K * ((3 : ℝ) ^ n) ^ α) :=
        mul_le_mul_of_nonneg_left (qisepUp_abs_volumeAverage_le hc (hH k) i) (inv_nonneg.2 h3.le)
    _ = _ := by ring

/-- A matrix with entries bounded by `M` maps a unit vector to a vector of norm at most `d² M`. -/
theorem qisepUp_vecNorm_matVecMul_le {A : Mat d} {M : ℝ} (h : ∀ i j, |A i j| ≤ M) {ξ : Vec d}
    (hξ : vecNorm ξ = 1) : vecNorm (matVecMul A ξ) ≤ d * d * M := by
  calc vecNorm (matVecMul A ξ) ≤ matrixOperatorNorm A * vecNorm ξ :=
        vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm A ξ
    _ ≤ matrixFrobeniusNorm A := by
        rw [hξ, mul_one]; exact matrixOperatorNorm_le_matrixFrobeniusNorm A
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j| := matrixFrobeniusNorm_le_sum_abs_entries A
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, M := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
    _ = d * d * M := by simp [mul_assoc]

/-- The cells of `𝒞_{n}(□_{-2})`, `n ≤ -2`, have closed neighbourhoods `B̄(c, 3^n/2) ⊆ □̄_0`. -/
theorem qisepUp_closedBall_subset {n : ℤ} (hn : n ≤ -2) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (0 - 2)) :
    closedBall (latticePt n y) ((3 : ℝ) ^ n / 2) ⊆ closure (cube (0 : Vec d) 0) := by
  have hy' : latticePt n y ∈ cube (0 : Vec d) (0 - 2) := by rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem]; rw [neg_zero, zero_vadd]; exact hy
  rw [mem_cube_iff_norm_sub_lt, sub_zero] at hy'
  rw [IntermittentField.Dimension.closure_cube_eq]
  have h1 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (0 - 2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  rw [mem_closedBall, dist_eq_norm] at hx
  calc ‖x‖ = ‖(x - latticePt n y) + latticePt n y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - latticePt n y‖ + ‖latticePt n y‖ := norm_add_le _ _
    _ ≤ (3 : ℝ) ^ (0 - 2 : ℤ) / 2 + (3 : ℝ) ^ (0 - 2 : ℤ) / 2 := by
        exact add_le_add (hx.trans (div_le_div_of_nonneg_right h1 two_pos.le)) hy'.le
    _ ≤ (3 : ℝ) ^ (0 : ℤ) / 2 := by norm_num

/-- The zero-viscosity spatial average is at most `(d² K 3^{(1−α)N})^r` when `u⁰_0[e_k]` is `α`-Hölder with
constant `K` on `□̄_0` for every `k`, for unit `ξ`, `r > 0` and `N = k + 2`. -/
theorem qisepUp_inviscidSpatialAvg_le [NeZero d] {ω : ℤ → ShellField d} {K α : ℝ} (hK : 0 ≤ K)
    (hH : ∀ k : Fin d, ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |inviscidSolution 0 (Pi.single k 1) ω x - inviscidSolution 0 (Pi.single k 1) ω y| ≤
        K * euclideanDist x y ^ α) {ξ : Vec d} (hξ : vecNorm ξ = 1) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω ≤
      (d * d * K * (3 : ℝ) ^ ((1 - α) * ((k : ℝ) + 2))) ^ r := by
  set n : ℤ := -((k : ℤ) + 2) with hn
  have h3 : (3 : ℝ) ^ n = (3 : ℝ) ^ (-((k : ℝ) + 2)) := by
    rw [← Real.rpow_intCast]; push_cast [hn]; rfl
  have hM : K * ((3 : ℝ) ^ n) ^ α * ((3 : ℝ) ^ n)⁻¹ = K * (3 : ℝ) ^ ((1 - α) * ((k : ℝ) + 2)) := by
    rw [h3, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num), mul_assoc,
      ← Real.rpow_add (by norm_num)]
    congr 2; ring
  have hB : ∀ y : cellIndex d n (0 - 2),
      |Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ) ^ r| ≤
        (d * d * K * (3 : ℝ) ^ ((1 - α) * ((k : ℝ) + 2))) ^ r := fun y ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _)]
    refine Real.rpow_le_rpow (vecNorm_nonneg _) ?_ hr.le
    have := qisepUp_vecNorm_matVecMul_le (M := K * (3 : ℝ) ^ ((1 - α) * ((k : ℝ) + 2)))
      (fun i j ↦ (qisepUp_cellMatrix_apply_le (qisepUp_closedBall_subset (by omega) y.2) hH i j).trans_eq hM)
      hξ
    simpa [mul_assoc] using this
  exact (le_abs_self _).trans (crvar2_abs_cellAvg_le (finite_cellIndex d n (0 - 2))
    (by positivity) hB)

/-- If `u⁰_0[e_k]` is `α`-Hölder on `□̄_0` for every `k`, then
`limsup_N N⁻¹ log₃ X⁰_{0,−N}(r;ξ) ≤ (1 − α) r` for every unit `ξ` and `r > 0` (sequence `N = k + 2`). -/
theorem qisepUp_inviscid_limsup_le [NeZero d] {ω : ℤ → ShellField d} {K α : ℝ} (hK : 0 ≤ K)
    (hH : ∀ k : Fin d, ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |inviscidSolution 0 (Pi.single k 1) ω x - inviscidSolution 0 (Pi.single k 1) ω y| ≤
        K * euclideanDist x y ^ α) {ξ : Vec d} (hξ : vecNorm ξ = 1) {r : ℝ} (hr : 0 < r) :
    limsup (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ (((1 - α) * r : ℝ) : EReal) := by
  refine Common.qicommon_limsup_logRate_le fun ε hε ↦ ?_
  have hA : 0 ≤ (d : ℝ) * d * K := by positivity
  have hT : Tendsto (fun k : ℕ ↦ (3 : ℝ) ^ (ε * ((k : ℝ) + 2))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (Tendsto.const_mul_atTop hε (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  filter_upwards [hT.eventually_ge_atTop (((d : ℝ) * d * K) ^ r)] with k hk
  refine ENNReal.ofReal_le_ofReal ((qisepUp_inviscidSpatialAvg_le hK hH hξ hr k).trans ?_)
  rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul (by norm_num)]
  calc _ ≤ (3 : ℝ) ^ (ε * ((k : ℝ) + 2)) * (3 : ℝ) ^ ((1 - α) * ((k : ℝ) + 2) * r) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- Theorem 3.10(b) at `ν = 0` (`01-statements.tex:243–244`), from *The intermittent field*'s
`ivlim_ae_holder_explicit`: there is `C_tail ≥ 1` (depending only on `d, c*`) such that for every `C_reg ≥ C_tail`
there is `γ_A > 0` with: for `γ ≤ γ_A` and every rotation-invariant shell model, almost surely, for all unit `ξ` and
real `r > 0`, `limsup_N N⁻¹ log₃ X⁰_{0,−N}(r;ξ) ≤ C_reg √γ r` (indexed by `N = k + 2`). Here `u⁰_0[e_k]` is `α`-Hölder
on `□̄_0` with `α = 1 − C_reg √γ`, and `qisepUp_inviscid_limsup_le` gives the bound `(1 − α) r`. -/
theorem qisepUp_zero (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    have : NeZero d := ⟨by omega⟩
    ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg → ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ r : ℝ, 0 < r →
      limsup (fun k : ℕ ↦
        ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
          ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Ct, hCt, h⟩ := ivlim_ae_holder_explicit d hd cstar hcstar.1
  obtain ⟨γB, hγB, hB⟩ := ivlim_ae_existsUnique d hd cstar hcstar.1
  refine ⟨Ct, hCt, fun Creg hC ↦ ?_⟩
  obtain ⟨γA, hγA, hA⟩ := h Creg hC
  refine ⟨min γA γB, lt_min hγA hγB, fun γ hγ hle M hM hrot ↦ ?_⟩
  have hl1 := hle.trans (min_le_left _ _)
  have hl2 := hle.trans (min_le_right _ _)
  have hk : ∀ᵐ ω ∂M.P.toMeasure, ∀ k : Fin d, ∃ K : ℝ, ∀ x ∈ closure (cube (0 : Vec d) 0),
      ∀ y ∈ closure (cube (0 : Vec d) 0), |inviscidSolution 0 (Pi.single k 1) ω x -
        inviscidSolution 0 (Pi.single k 1) ω y| ≤ K * euclideanDist x y ^ (1 - Creg * Real.sqrt γ) := by
    refine ae_all_iff.2 fun k ↦ ?_
    filter_upwards [hA γ hγ hl1 M hM hrot (Pi.single k 1), hB γ hγ hl2 M hM hrot] with ω h1 h2
    obtain ⟨u, hu⟩ := (h2 0 (Pi.single k 1)).exists
    rw [inviscidSolution_eq hu]
    exact h1 u hu
  filter_upwards [hk] with ω hω ξ hξ r hr
  choose K hK using hω
  have hK0 : 0 ≤ ∑ k, max (K k) 0 := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  have := qisepUp_inviscid_limsup_le (ω := ω) (K := ∑ k, max (K k) 0) (α := 1 - Creg * Real.sqrt γ) hK0
    (fun k x hx y hy ↦ (hK k x hx y hy).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (Finset.single_le_sum (f := fun k ↦ max (K k) 0)
        (fun k _ ↦ le_max_right _ _) (Finset.mem_univ k))) (Real.rpow_nonneg (euclideanNorm_nonneg _) _)))
    hξ hr
  convert this using 3
  ring

end QuenchedIntermittency.Separation
