module

public import IntermittentField.Exponents.Second.Cell
public import IntermittentField.Frozen.Defs.structureFn
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.frob
public import AnomalousScaling.Prelim.Pullback.Measurable
public import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Conventions.Frob.Pos
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Equipartition.Dirichlet
import IntermittentField.Equipartition.Measurable
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Oscillation.Limit.Meas

/-!
# Second order, Step 3: summing the cell bounds at positive viscosity (08:258-262)

For `q = 1` the bounds of `extwo_cell_B` and `extwo_cell_Y` are averaged over the cells `Q ∈ 𝒞_{-N}(A_*)`
and summed over the basis vectors `ξ = e_k`; `|𝔹ᵗe'|² ≤ |𝔹|²_F = ∑_k |𝔹 e_k|²` (`exconv_frob`) and the cells
tile `A_*`, so the energies add up to `τ_k = 𝔼[e_k·𝕐_{A_*}e_k]` (`equi_cellAvg_energyTensor`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- `|B|²_F = ∑_k |B e_k|²`. -/
theorem extwo_frob_sq (B : Mat d) :
    MatrixChaos.frobNorm B ^ 2 = ∑ k, vecNorm (matVecMul B (Pi.single k 1)) ^ 2 := by
  have h1 : ∀ v : Vec d, vecNorm v ^ 2 = ∑ i, v i ^ 2 := fun v ↦ by
    simp [vecNorm, EuclideanSpace.norm_sq_eq]
  have h2 : 0 ≤ (Matrix.transpose B * B).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  rw [MatrixChaos.frobNorm, MatrixChaos.frob, Real.sq_sqrt h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, h1, matVecMul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp [sq]
  exact Finset.sum_comm

/-- Averaging a cellwise bound `X y ≤ a * Y y + e`. -/
theorem extwo_avg_le {ι : Type*} [Fintype ι] [Nonempty ι] {X Y : ι → ℝ≥0∞} {a e : ℝ≥0∞}
    (h : ∀ i, X i ≤ a * Y i + e) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, X i ≤ a * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, Y i) + e := by
  have hc : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
  calc (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, X i ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, (a * Y i + e) :=
        by gcongr with i hi; exact h i
    _ = a * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, Y i) + e := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_add, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc (by simp), one_mul]
        ring


theorem extwo_vecNorm_single [NeZero d] (k : Fin d) : vecNorm (Pi.single k (1 : ℝ) : Vec d) = 1 := by
  simp [vecNorm]

/-- The energy of `A_* = □_{-2}` in the direction `e_k`. -/
@[expose] noncomputable def extwoTau (M : ABKModel d) (k : Fin d) (ω : ℤ → ShellField d) : ℝ :=
  vecDot (Pi.single k 1) (matVecMul (energyTensor M 0 (cube 0 (-2)) ω) (Pi.single k 1))

/-- Averaging over the cells of `𝒞_{-N}(A_*)` of the energy in direction `e_k` gives that of `A_*`. -/
theorem extwo_energy_avg [NeZero d] (M : ABKModel d) (k : Fin d) {N : ℤ} (hN : 2 ≤ N) :
    haveI := (finite_cellIndex d (-N) (0 - 2)).to_subtype
    (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ * ∑ᶠ y : cellIndex d (-N) (0 - 2),
      ∫⁻ ω, ENNReal.ofReal (vecDot (Pi.single k 1) (matVecMul
        (energyTensor M 0 (cube (latticePt (-N) y) (-N)) ω) (Pi.single k 1))) ∂M.P.toMeasure =
    ∫⁻ ω, ENNReal.ofReal (extwoTau M k ω) ∂M.P.toMeasure := by
  have hS : (cellIndex d (-N) (0 - 2)).Finite := finite_cellIndex d _ _
  have hsub : ∀ y : cellIndex d (-N) (0 - 2), cube (latticePt (-N) (y : Fin d → ℤ)) (-N) ⊆ cube 0 0 := fun y ↦ by
    have := (gndesc_cell_subset (n := -N) (s := 0) (by omega) (x := 0) (y := y) (by rw [sub_zero]; exact y.2)).2
    simpa [TwoLevel.latticePt_zero] using this
  rw [← gndesc_lintegral_cellAvg hS (fun (y : cellIndex d (-N) (0 - 2)) ω ↦ vecDot (Pi.single k 1)
    (matVecMul (energyTensor M 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) (Pi.single k 1)))
    (fun y ↦ (equi_measurable_energyTensor M 0 _ _ _ (hsub y)).aemeasurable) (fun y ω ↦ ?_)]
  · refine lintegral_congr fun ω ↦ ?_
    rw [equi_cellAvg_energyTensor M 0 (0 - 2) (-N) (by norm_num) (by omega)]
    simp [extwoTau]
  · exact equi_energy_nonneg M 0 _ _ _ (hsub y) ω


theorem extwo_aemeasurable_vecNorm [NeZero d] (M : ABKModel d) {N : ℤ} (hN : 2 ≤ N) {y : Fin d → ℤ}
    (hy : y - 0 ∈ cellIndex d (-N) (0 - 2)) (ξ : Vec d) :
    AEMeasurable (fun ω ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt (-N) y) (-N)) ω) ξ))
      M.P.toMeasure := by
  have hc : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ξ) := by
    unfold vecNorm matVecMul; fun_prop
  exact hc.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M 0 0 (gndesc_cell_subset
    (n := -N) (s := 0) (by omega) hy).1 (by simpa [TwoLevel.latticePt_zero] using
      (gndesc_cell_subset (n := -N) (s := 0) (by omega) hy).2))

/-- **(e.ex.cell), summed.** At positive viscosity, on `{Z ≤ K}` for every cell: `𝒮_2(0;-N)[e'] ≤ 4·3^{γN}K²·∑_k τ_k + d·(C 3^N)²·η`. -/
theorem extwo_upper_nu (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ Cf : ℝ, 0 < γ₀ ∧ 0 < Cf ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N) (K : ℝ) (η : ℝ≥0∞),
      (∀ y, y - 0 ∈ cellIndex d (-N) (0 - 2) →
        M.P.toMeasure {ω | K < exjZ M (N := 0) (fun _ ↦ latticePt (-N) y) (-N) ω} ≤ η) →
      structureFn M e' 2 0 (-N) (by omega) ≤
        ENNReal.ofReal (4 * (3 : ℝ) ^ (γ * N) * K ^ 2) *
            ∑ k, ∫⁻ ω, ENNReal.ofReal (extwoTau M k ω) ∂M.P.toMeasure +
          d * (ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ 2) * η) := by
  obtain ⟨γ₀, Cf, h0, hCf, HB⟩ := extwo_cell_B d hd cstar hc
  refine ⟨γ₀, Cf, h0, hCf, fun γ hγ hle M hM hrot e' he N hN K η hη ↦ ?_⟩
  set μ := M.P.toMeasure with hμ
  set S := cellIndex d (-N) (0 - 2) with hS
  have hSf : S.Finite := finite_cellIndex d _ _
  have := hSf.to_subtype
  have := Fintype.ofFinite S
  have hl : -N + 2 ≤ 0 := by omega
  refine (exconv_frob M hrot he (e'' := e') he (p := 2) le_rfl hl).1.trans ?_
  have hz0 : latticePt (-N) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
  have hB : ∀ (y : S) (ω : ℤ → ShellField d), cellMatrix M.nu_pos hl (z := 0) (z' := (y : Fin d → ℤ))
      (by simp) ω = cubeMatrix M.nu_pos 0 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω := fun y ω ↦ by
    have := cubeMatrix_eq_cellMatrix M.nu_pos hl (z := 0) (z' := (y : Fin d → ℤ)) (by simp) ω
    rw [hz0] at this; exact this.symm
  simp only [hB]
  have hmeas : ∀ (y : S) (ξ : Vec d), AEMeasurable (fun ω ↦ vecNorm (matVecMul
      (cubeMatrix M.nu_pos 0 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) ξ)) μ := fun y ξ ↦
    extwo_aemeasurable_vecNorm M hN (by simp) ξ
  have hfr : ∀ (y : S) ω, MatrixChaos.frobNorm (cubeMatrix M.nu_pos 0 0
      (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) ^ (2 : ℝ) = ∑ k, vecNorm (matVecMul
      (cubeMatrix M.nu_pos 0 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) (Pi.single k 1)) ^ 2 :=
    fun y ω ↦ by rw [Real.rpow_two, extwo_frob_sq]
  rw [gndesc_lintegral_cellAvg (μ := μ) hSf (fun (y : S) ω ↦ MatrixChaos.frobNorm (cubeMatrix M.nu_pos 0 0
    (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) ^ (2 : ℝ)) (fun y ↦ by
      simp_rw [hfr]
      exact Finset.aemeasurable_fun_sum _ fun k _ ↦ (hmeas y (Pi.single k 1)).pow_const 2) (fun y ω ↦
      Real.rpow_nonneg (by unfold MatrixChaos.frobNorm; exact Real.sqrt_nonneg _) _)]
  have h0 : (0 : Fin d → ℤ) ∈ S := by
    simp [hS, cellIndex]
  have : Nonempty S := ⟨⟨0, h0⟩⟩
  have hcell : ∀ y : S, ∫⁻ ω, ENNReal.ofReal (MatrixChaos.frobNorm (cubeMatrix M.nu_pos 0 0
        (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) ^ (2 : ℝ)) ∂μ ≤
      ENNReal.ofReal (4 * (3 : ℝ) ^ (γ * N) * K ^ 2) * ∑ k, ∫⁻ ω, ENNReal.ofReal (vecDot (Pi.single k 1)
        (matVecMul (energyTensor M 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) (Pi.single k 1))) ∂μ +
        d * (ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ 2) * η) := fun y ↦ by
    simp_rw [hfr, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
    rw [lintegral_finsetSum' _ fun k _ ↦ ((hmeas y _).pow_const 2).ennreal_ofReal]
    calc _ ≤ ∑ k : Fin d, (ENNReal.ofReal (4 * (3 : ℝ) ^ (γ * N) * K ^ 2) * ∫⁻ ω, ENNReal.ofReal
          (vecDot (Pi.single k 1) (matVecMul (energyTensor M 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω)
            (Pi.single k 1))) ∂μ + ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ 2) * η) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have := HB γ hγ hle M hM hrot (Pi.single k 1) (extwo_vecNorm_single k) N hN y (by simp) K η
            (hη y (by simp)) 1 zero_le_one
          simpa only [mul_one, Real.rpow_one, Real.rpow_two] using this
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  refine (extwo_avg_le hcell).trans (le_of_eq ?_)
  congr 2
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have := extwo_energy_avg M k hN
  rwa [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at this


/-- For `N ≥ 3`, the windows `U_Q = c + □_{2-N}` of the cells `Q ∈ 𝒞_{-N}(A_*)` lie in `½D`. -/
theorem extwo_window [NeZero d] {N : ℤ} (hN : 3 ≤ N) {y : Fin d → ℤ}
    (hy : y - 0 ∈ cellIndex d (-N) (0 - 2)) :
    cube (latticePt (-N) y) (-N + 2) ⊆ Metric.ball (0 : Vec d) (1 / 4) := by
  have hc : latticePt (-N) y ∈ cube (0 : Vec d) (0 - 2) := by
    rw [sub_zero] at hy
    have : latticePt (-N) y ∈ openCubeSet (originCube d (0 - 2)) := hy
    simpa only [cube, zero_vadd] using this
  rw [mem_cube_iff_norm_sub_lt] at hc
  intro z hz
  rw [mem_cube_iff_norm_sub_lt] at hz
  rw [mem_ball_zero_iff]
  have h3 : (3 : ℝ) ^ (-N + 2) ≤ 3 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  calc ‖z‖ = ‖(z - latticePt (-N) y) + latticePt (-N) y‖ := by simp
    _ ≤ ‖z - latticePt (-N) y‖ + ‖latticePt (-N) y‖ := norm_add_le _ _
    _ < 3 ^ (-N + 2) / 2 + 3 ^ (0 - 2 : ℤ) / 2 := by simpa using add_lt_add hz hc
    _ ≤ 1 / 4 := by norm_num at h3 ⊢; linarith


/-- `⨍_{Q ∈ 𝒞_{-N}(A_*)} M(U_Q; u^ν_0[ξ])²`, written as the weighted sum of `exosc_sum`. -/
@[expose] noncomputable def extwoOsc [NeZero d] (M : ABKModel d) (N : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  ∑ m ∈ (finite_cellIndex d (-N) (0 - 2)).toFinset, (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ *
    cubeOscillation (cube (latticePt (-N) m) (-N + 2)) (-N + 2) (TwoLevel.solutionFun (cube 0 0)
      (cube_isDomain 0 0) (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ (2 : ℝ)

theorem extwo_cellAvg_eq [NeZero d] (S : Set (Fin d → ℤ)) (hS : S.Finite) (f : (Fin d → ℤ) → ℝ) :
    cellAvg S (fun y ↦ f y) = ∑ m ∈ hS.toFinset, (Nat.card S : ℝ)⁻¹ * f m := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  rw [← Finset.sum_subtype hS.toFinset (fun x ↦ Set.Finite.mem_toFinset hS) f, Finset.sum_div]
  simp [div_eq_inv_mul]


/-- The cell average of the expected window oscillations is the expectation of the weighted sum. -/
theorem extwo_osc_avg [NeZero d] (M : ABKModel d) (ν : {v : ℝ // 0 < v}) {N : ℤ} (hN : 3 ≤ N) (ξ : Vec d) (p : ℝ) :
    (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ * ∑ᶠ y : cellIndex d (-N) (0 - 2), ∫⁻ ω,
      ENNReal.ofReal (cubeOscillation (cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2)) (-N + 2)
        (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ p) ∂M.P.toMeasure =
    ∫⁻ ω, ENNReal.ofReal (∑ m ∈ (finite_cellIndex d (-N) (0 - 2)).toFinset,
      (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ * cubeOscillation (cube (latticePt (-N) m) (-N + 2)) (-N + 2)
        (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ p) ∂M.P.toMeasure := by
  set S := cellIndex d (-N) (0 - 2) with hS
  have hSf : S.Finite := finite_cellIndex d _ _
  have := hSf.to_subtype
  have := Fintype.ofFinite S
  have hdom : ∀ m : Fin d → ℤ, IsOpen (cube (latticePt (-N) m) (-N + 2)) ∧
      Bornology.IsBounded (cube (latticePt (-N) m) (-N + 2)) ∧ (cube (latticePt (-N) m) (-N + 2)).Nonempty :=
    fun m ↦ cube_isDomain _ _
  have hball : ∀ y : S, cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2) ⊆ cube 0 0 := fun y z hz ↦ by
    have := extwo_window (d := d) (N := N) hN (y := y) (by simp) hz
    rw [mem_cube_iff_norm_sub_lt]
    rw [mem_ball_zero_iff] at this
    norm_num at this ⊢
    linarith
  have hmeas : ∀ y : S, Measurable fun ω ↦ cubeOscillation
      (cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2)) (-N + 2) (TwoLevel.solutionFun (cube 0 0)
        (cube_isDomain 0 0) (coeffField ν.1 0 ω)
        (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) := fun y ↦
    exosc_measurable_oscillation (measurableSet_cube _ _) (hdom _).2.1
      (ENNReal.toReal_pos ((hdom _).1.measure_pos volume (hdom _).2.2).ne'
        (hdom _).2.1.measure_lt_top.ne) (hball y) ξ (-N + 2) ν
  have h1 := gndesc_lintegral_cellAvg (μ := M.P.toMeasure) hSf (fun (y : S) ω ↦ cubeOscillation
    (cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2)) (-N + 2) (TwoLevel.solutionFun (cube 0 0)
      (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ p)
    (fun y ↦ ((hmeas y).pow_const _).aemeasurable) (fun y ω ↦ Real.rpow_nonneg (mul_nonneg
      (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)) _)
  rw [← h1]
  refine lintegral_congr fun ω ↦ ?_
  rw [extwo_cellAvg_eq S hSf (fun m ↦ cubeOscillation (cube (latticePt (-N) m) (-N + 2)) (-N + 2)
    (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ p)]

/-- **(e.ex.cell), second bound, summed.** `∑_k τ_k ≤ C 3^{-γ(N-2)}K⁴ ∑_k ⨍_Q 𝔼 M(U_Q; u^ν_0[e_k])² + d·3^{dN} B^{1/2} η`. -/
theorem extwo_energy_nu (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C₂ : ℝ, 0 < γ₀ ∧ 0 < C₂ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (N : ℤ), 3 ≤ N → ∀ (K : ℝ) (η B : ℝ≥0∞), M.nu ≤ profile 0 γ cstar ((-N + 2 : ℤ) : ℝ) →
      (∀ y, y - 0 ∈ cellIndex d (-N) (0 - 2) →
        M.P.toMeasure {ω | K < exjZ M (N := 0) (fun _ ↦ latticePt (-N) y) (-N + 2) ω} ≤ η ^ 2) →
      ∫⁻ ω, ENNReal.ofReal (ivpre_R M ⟨M.nu, M.nu_pos⟩ ω) ^ (4 : ℝ) ∂M.P.toMeasure ≤ B →
      ∑ k, ∫⁻ ω, ENNReal.ofReal (extwoTau M k ω) ∂M.P.toMeasure ≤
        ENNReal.ofReal (4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * K ^ 4) *
            ∑ k, ∫⁻ ω, ENNReal.ofReal (extwoOsc M N (Pi.single k 1) ω) ∂M.P.toMeasure +
          d * (ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹) * B ^ (1 / 2 : ℝ) * η) := by
  obtain ⟨γ₀, C₂, h0, hC₂, HY⟩ := extwo_cell_Y d hd cstar hc
  refine ⟨γ₀, C₂, h0, hC₂, fun γ hγ hle M hM hrot N hN K η B hν hη hB ↦ ?_⟩
  set μ := M.P.toMeasure with hμ
  set S := cellIndex d (-N) (0 - 2) with hS
  have hSf : S.Finite := finite_cellIndex d _ _
  have := hSf.to_subtype
  have := Fintype.ofFinite S
  have h0S : (0 : Fin d → ℤ) ∈ S := by simp [hS, cellIndex]
  have : Nonempty S := ⟨⟨0, h0S⟩⟩
  have hball : ∀ y : S, cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2) ⊆ cube 0 0 := fun y z hz ↦ by
    have := extwo_window (d := d) (N := N) hN (y := y) (by simp) hz
    rw [mem_cube_iff_norm_sub_lt]
    rw [mem_ball_zero_iff] at this
    norm_num at this ⊢
    linarith
  have hY : ∀ (y : S) (k : Fin d), ∫⁻ ω, ENNReal.ofReal (vecDot (Pi.single k 1) (matVecMul
        (energyTensor M 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) (Pi.single k 1))) ∂μ ≤
      ENNReal.ofReal (4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * K ^ 4) * ∫⁻ ω, ENNReal.ofReal
        (cubeOscillation (cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2)) (-N + 2) (TwoLevel.solutionFun
          (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
          (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0) ^ (2 : ℝ))
        ∂μ + ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹) * B ^ (1 / 2 : ℝ) * η := fun y k ↦ by
    have := HY γ hγ hle M hM hrot (Pi.single k 1) (extwo_vecNorm_single k) N (by omega) y (by simp)
      (hball y) hν K η B 1 zero_le_one (hη y (by simp)) (by simpa using hB)
    simpa only [mul_one, Real.rpow_one] using this
  have hosc : ∀ k : Fin d, (Fintype.card S : ℝ≥0∞)⁻¹ * ∑ y : S, ∫⁻ ω, ENNReal.ofReal (cubeOscillation
      (cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2)) (-N + 2) (TwoLevel.solutionFun (cube 0 0)
        (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0) ^ (2 : ℝ))
      ∂μ = ∫⁻ ω, ENNReal.ofReal (extwoOsc M N (Pi.single k 1) ω) ∂μ := fun k ↦ by
    refine Eq.trans ?_ (extwo_osc_avg M ⟨M.nu, M.nu_pos⟩ hN (Pi.single k 1) 2)
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  calc ∑ k, ∫⁻ ω, ENNReal.ofReal (extwoTau M k ω) ∂μ
      = ∑ k : Fin d, ((Fintype.card S : ℝ≥0∞)⁻¹ * ∑ y : S, ∫⁻ ω, ENNReal.ofReal (vecDot (Pi.single k 1)
          (matVecMul (energyTensor M 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) (Pi.single k 1))) ∂μ) :=
        Finset.sum_congr rfl fun k _ ↦ by
          have := extwo_energy_avg M k (by omega : 2 ≤ N)
          rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at this
          exact this.symm
    _ ≤ ∑ k : Fin d, (ENNReal.ofReal (4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * K ^ 4) *
          ((Fintype.card S : ℝ≥0∞)⁻¹ * ∑ y : S, ∫⁻ ω, ENNReal.ofReal (cubeOscillation
            (cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2)) (-N + 2) (TwoLevel.solutionFun (cube 0 0)
              (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0) ^
              (2 : ℝ)) ∂μ) +
          ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹) * B ^ (1 / 2 : ℝ) * η) :=
        Finset.sum_le_sum fun k _ ↦ extwo_avg_le fun y ↦ hY y k
    _ = _ := by
        simp_rw [hosc]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

end IntermittentField
