module

public import IntermittentField.Exponents.Second.Pass2.Limit
import IntermittentField.Inviscid.PreA.EnergyMoments
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Inviscid.Limit.Dict
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Conventions.Mean
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Oscillation.Limit.Main
import IntermittentField.Exponents.Second.Lower
import IntermittentField.Heights.Profile
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-!
# Second order, Pass 2: the cell bound for `𝔹_Q ξ` at `ν = 0`, averaged over the cells (08:257-258)

`extwo_avg_B`: for every `t ≥ 1` and `q ≥ 1`, the cell average of `𝔼|𝔹_Q ξ|^{2q}` is at most
`(4·3^{γN}K²)^q` times the cell average of `𝔼(ξ·|Q|⁻¹𝓜(Q)ξ)^q`, plus `(C3^N)^{2q} C e^{-t}`, `K = C(1+t)^6`.
It is `extwo_cell_B` at every `ν > 0` with `ν ↓ 0` (`extwo_B_limit`, `extwo_Y_limit`).
The single-cell bound at `ν = 0`, with no averaging, is `extwo_cell_Y_zero`; `extwo_avg_Y` is its cell average.
The `Y`-moment bound `extwo_Y_moment` is the case `K = 1` of the general `extwo_R_moment`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Averaging a cellwise bound `X y ≤ a * Y y + e` over a finite nonempty set of cells. -/
theorem extwo_finavg_le {S : Set (Fin d → ℤ)} (hS : S.Finite) (h0 : S.Nonempty) {X Y : S → ℝ≥0∞}
    {a e : ℝ≥0∞} (h : ∀ i, X i ≤ a * Y i + e) :
    (Nat.card S : ℝ≥0∞)⁻¹ * ∑ᶠ i, X i ≤ a * ((Nat.card S : ℝ≥0∞)⁻¹ * ∑ᶠ i, Y i) + e := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  have : Nonempty S := h0.to_subtype
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact extwo_avg_le h

/-- The moments of a nonnegative quantity bounded by `K R²` are bounded uniformly in the viscosity
(`R = ivpre_R`, Lemma 7.1(i)). -/
theorem extwo_R_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ q : ℝ, 0 ≤ q → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ (K : ℝ) (f : (ℤ → ShellField d) → ℝ),
      0 ≤ K → (∀ ω, 0 ≤ f ω ∧ f ω ≤ K * ivpre_R M ⟨M.nu, M.nu_pos⟩ ω ^ 2) →
      ∫⁻ ω, ENNReal.ofReal (f ω ^ q) ∂M.P.toMeasure ≤ ENNReal.ofReal (K ^ q) * B := by
  obtain ⟨γ₀, h0, H⟩ := ivpre_R_moments d cstar hc
  refine ⟨γ₀, h0, fun γ hγ hle q hq ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H γ hγ hle (2 * q)
  refine ⟨B, hB, fun M hM hrot K f hK hf ↦ ?_⟩
  have hR := HB M hM hrot ⟨M.nu, M.nu_pos⟩
  have hR1 := fun ω ↦ ivpre_one_le_R M ⟨M.nu, M.nu_pos⟩ ω
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (K ^ q) *
        ENNReal.ofReal (ivpre_R M ⟨M.nu, M.nu_pos⟩ ω) ^ (2 * q) ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (hR1 ω)) (by linarith),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_mul (zero_le_one.trans (hR1 ω)), Real.rpow_two,
          ← Real.mul_rpow hK (by positivity)]
        exact Real.rpow_le_rpow (hf ω).1 (hf ω).2 hq
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr

/-- The moments of the energy of a cube inside `□_0` are bounded uniformly in the viscosity. -/
theorem extwo_Y_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ q : ℝ, 0 ≤ q → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ξ : Vec d, vecNorm ξ = 1 →
      ∀ (c : Vec d) (l : ℤ), cube c l ⊆ cube 0 0 →
      ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul (energyTensor M 0 (cube c l) ω) ξ) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((((3 : ℝ) ^ l) ^ d)⁻¹ ^ q) * B := by
  obtain ⟨γ₀, h0, H⟩ := extwo_R_moment d cstar hc
  refine ⟨γ₀, h0, fun γ hγ hle q hq ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H γ hγ hle q hq
  exact ⟨B, hB, fun M hM hrot ξ hξ c l hQ ↦ HB M hM hrot _ _ (by positivity) fun ω ↦
    ⟨equi_energy_nonneg M 0 l c ξ hQ ω, extwo_energy_le M ω hξ hQ⟩⟩

/-- **(e.ex.cell), first bound, averaged over the cells, at `ν = 0`.** -/
theorem extwo_avg_B (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ Cf Ct : ℝ, 0 < γ₀ ∧ 0 < Cf ∧ 0 < Ct ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ), 2 ≤ N → ∀ q : ℝ, 1 ≤ q → ∀ t : ℝ, 1 ≤ t →
      (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ * ∑ᶠ y : cellIndex d (-N) (0 - 2),
        ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul
          (inviscidCellMatrix 0 (latticePt (-N) (y : Fin d → ℤ)) (-N) ω) ξ) ^ (2 * q)) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((4 * (3 : ℝ) ^ (γ * N) * (Ct * (1 + t) ^ 6) ^ 2) ^ q) *
        ((Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ * ∑ᶠ y : cellIndex d (-N) (0 - 2),
          ∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul
            ((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal⁻¹ •
              μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))) ξ)) 0 ^ q) ∂M.P.toMeasure) +
      ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ (2 * q)) * ENNReal.ofReal (Ct * Real.exp (-t)) := by
  obtain ⟨γa, Cf, ha, hCf, HB⟩ := extwo_cell_B d hd cstar hc
  obtain ⟨γb, hb, HL⟩ := extwo_B_limit d hd cstar hc
  obtain ⟨γc, hc', HY⟩ := extwo_Y_limit d hd cstar hc
  obtain ⟨Ct, γt, hCt, hγt, HT⟩ := extwo_tail d hd hc.1
  obtain ⟨γm, hm, HM⟩ := extwo_Y_moment d cstar hc.1
  refine ⟨min (min (min γa γb) (min γc γt)) γm, Cf, Ct, lt_min (lt_min (lt_min ha hb) (lt_min hc' hγt)) hm,
    hCf, hCt, fun γ hγ hle M hM hrot μ hμ ξ hξ N hN q hq t ht ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hle1, hle2⟩, hle3, hle4⟩, hle5⟩ := hle
  obtain ⟨B, hBt, HB'⟩ := HM γ hγ hle5 q (by linarith)
  have := ivlim_neBot
  have hSf : (cellIndex d (-N) (0 - 2)).Finite := finite_cellIndex d _ _
  have h0 : (cellIndex d (-N) (0 - 2)).Nonempty := ⟨0, by simp [cellIndex]⟩
  apply extwo_finavg_le hSf h0
  intro y
  have hy : (y : Fin d → ℤ) - 0 ∈ cellIndex d (-N) (0 - 2) := by simp
  have hz0 : latticePt (-N) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
  have hQ : cube (latticePt (-N) (y : Fin d → ℤ)) (-N) ⊆ cube 0 0 := by
    have := (gndesc_cell_subset (x := 0) (n := -N) (s := 0) (by omega) hy).2
    rwa [hz0] at this
  have hbl := HL γ hγ hle2 M hM hrot ξ hξ N hN _ hy (2 * q) (by linarith)
  have hyl := HY γ hγ hle3 M hM hrot μ hμ ξ hξ N hN _ hy q hq (ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBt) (fun ν ↦ HB' { M with nu := ν.1, nu_pos := ν.2 } hM hrot ξ hξ _ _ hQ)
  refine le_of_tendsto_of_tendsto' hbl ((ENNReal.Tendsto.const_mul hyl (Or.inr ENNReal.ofReal_ne_top)).add_const _)
    fun ν ↦ ?_
  set M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hM'
  exact HB γ hγ hle1 M' hM hrot ξ hξ N hN _ hy _ _ (HT γ M' hM hrot hle4 _ (-N) (by omega) t ht) q (by linarith)

/-- The cell average of the energy at `ν > 0` converges as `ν ↓ 0` to the cell average of the energy measure, and is
bounded by `(3^N)^d` to the `q` times a constant, for `N ≥ 2`. -/
theorem extwo_avgY_lim (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ q : ℝ, 1 ≤ q → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ), 2 ≤ N →
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ *
        ∑ᶠ y : cellIndex d (-N) (0 - 2), ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul (energyTensor
          { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) ξ) ^ q)
          ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] 0)) (𝓝 ((Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ *
        ∑ᶠ y : cellIndex d (-N) (0 - 2), ∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul
          ((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal⁻¹ •
            μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))) ξ)) 0 ^ q) ∂M.P.toMeasure)) ∧
      ∀ ν : {v : ℝ // 0 < v}, (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ *
        ∑ᶠ y : cellIndex d (-N) (0 - 2), ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul (energyTensor
          { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) ξ) ^ q)
          ∂M.P.toMeasure ≤ ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B := by
  obtain ⟨γc, hc', HY⟩ := extwo_Y_limit d hd cstar hc
  obtain ⟨γm, hm, HM⟩ := extwo_Y_moment d cstar hc.1
  refine ⟨min γc γm, lt_min hc' hm, fun γ hγ hle q hq ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨B1, hB1t, HB1⟩ := HM γ hγ hle.2 q (by linarith)
  refine ⟨B1, hB1t, fun M hM hrot μ hμ ξ hξ N hN ↦ ?_⟩
  have := ivlim_neBot
  have hSf : (cellIndex d (-N) (0 - 2)).Finite := finite_cellIndex d _ _
  have h0 : (cellIndex d (-N) (0 - 2)).Nonempty := ⟨0, by simp [cellIndex]⟩
  have hSfin := hSf.to_subtype
  have : Nonempty (cellIndex d (-N) (0 - 2)) := h0.to_subtype
  have hcard : (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := cellIndex d (-N) (0 - 2))).ne'
  have := Fintype.ofFinite (cellIndex d (-N) (0 - 2))
  have hQ : ∀ y : cellIndex d (-N) (0 - 2), cube (latticePt (-N) (y : Fin d → ℤ)) (-N) ⊆ cube 0 0 := fun y ↦ by
    have := (gndesc_cell_subset (x := 0) (n := -N) (s := 0) (by omega) (y := (y : Fin d → ℤ)) (by simp)).2
    rwa [TwoLevel.latticePt_zero] at this
  refine ⟨?_, fun ν ↦ ?_⟩
  · have hyl : ∀ y : cellIndex d (-N) (0 - 2), Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
        (vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
          (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) ξ) ^ q) ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] 0))
        (𝓝 (∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul ((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal⁻¹ •
          μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))) ξ)) 0 ^ q) ∂M.P.toMeasure)) := fun y ↦
      HY γ hγ hle.1 M hM hrot μ hμ ξ hξ N hN _ (by simp) q hq _
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB1t) (fun ν ↦
          HB1 { M with nu := ν.1, nu_pos := ν.2 } hM hrot ξ hξ _ _ (hQ y))
    simp only [finsum_eq_sum_of_fintype]
    exact ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun y _ ↦ hyl y) (Or.inr (ENNReal.inv_ne_top.2 hcard))
  · simpa using extwo_finavg_le hSf h0 (X := fun y : cellIndex d (-N) (0 - 2) ↦ ∫⁻ ω, ENNReal.ofReal (vecDot ξ
      (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)) ω) ξ) ^ q)
        ∂M.P.toMeasure) (Y := fun _ ↦ 0) (a := 0) (e := ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B1)
      (fun y ↦ by simpa using HB1 { M with nu := ν.1, nu_pos := ν.2 } hM hrot ξ hξ _ _ (hQ y))

/-- The sum of the lower integrals is bounded by the lower integral of the sum. -/
theorem extwo_lintegral_sum_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ Z, ∀ ω, 0 ≤ f i ω) :
    ∑ i ∈ Z, (∫⁻ ω, ENNReal.ofReal (f i ω) ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Z, f i ω) ∂P := by
  classical
  revert hf
  induction Z using Finset.induction_on with
  | empty => simp
  | insert i Z hi ih =>
    intro hf
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    refine (add_le_add le_rfl (ih hfs)).trans ((le_lintegral_add _ _).trans_eq ?_)
    exact lintegral_congr fun ω ↦
      (ENNReal.ofReal_add (hfi ω) (Finset.sum_nonneg fun j hj ↦ hfs j hj ω)).symm

/-- The average over the cells of the expected oscillations is at most the expectation of the weighted sum (no
measurability needed). -/
private theorem extwo_lintegral_cellAvg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set (Fin d → ℤ)}
    (hS : S.Finite) (F : S → Ω → ℝ) (hn : ∀ y ω, 0 ≤ F y ω) :
    (Nat.card S : ℝ≥0∞)⁻¹ * ∑ᶠ y : S, ∫⁻ ω, ENNReal.ofReal (F y ω) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ F y ω) ∂μ := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  rcases isEmpty_or_nonempty S with h | h
  · rw [finsum_of_isEmpty, mul_zero]; exact zero_le
  · have hc : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    simp_rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast, div_eq_mul_inv,
      mul_comm _ (_ : ℝ≥0∞)⁻¹]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_pos.ne'))]
    exact mul_le_mul_right (extwo_lintegral_sum_le Finset.univ F fun i _ ↦ hn i) _

/-- **(e.ex.cell), second bound, for one cell of `D` at `ν = 0`, before any averaging**: `U_Q = c_y + □_{2-N} ⊆ □_0`,
`N ≥ 2`. -/
theorem extwo_cell_Y_zero (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C₂ Ct : ℝ, 0 < γ₀ ∧ 0 < C₂ ∧ 0 < Ct ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ q : ℝ, 1 ≤ q → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ), 2 ≤ N → ∀ y : Fin d → ℤ,
      cube (latticePt (-N) y) (-N + 2) ⊆ cube 0 0 → ∀ t : ℝ, 1 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul
          ((volume (cube (latticePt (-N) y) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) y) (-N))) ξ)) 0 ^ q)
          ∂M.P.toMeasure ≤
      ENNReal.ofReal ((4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (Ct * (1 + t) ^ 6) ^ 4) ^ q) *
        ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt (-N) y) (-N + 2)) (-N + 2)
          (inviscidSolution 0 ξ ω) ^ (2 * q)) ∂M.P.toMeasure +
      ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (Real.sqrt (Ct * Real.exp (-t))) := by
  obtain ⟨γa, C₂, ha, hC₂, HY2⟩ := extwo_cell_Y_sub d hd cstar hc
  obtain ⟨Ct, γt, hCt, hγt, HT⟩ := extwo_tail d hd hc.1
  obtain ⟨γy, hy, HY⟩ := extwo_Y_limit_sub d hd cstar hc
  obtain ⟨γm, hm, HM⟩ := extwo_Y_moment d cstar hc.1
  obtain ⟨γr, hr, HR⟩ := ivpre_R_moments d cstar hc.1
  obtain ⟨γo, hγo, HO⟩ := exosc_sum_limit_cube d hd cstar hc.1
  refine ⟨min (min (min γa γt) (min γy γm)) (min γr γo), C₂, Ct, lt_min (lt_min (lt_min ha hγt) (lt_min hy hm))
    (lt_min hr hγo), hC₂, hCt, fun γ hγ hle q hq ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hle1, hle2⟩, hle3, hle4⟩, hle5, hle6⟩ := hle
  obtain ⟨B1, hB1t, HB1⟩ := HM γ hγ hle4 q (by linarith)
  obtain ⟨B, hBt, HB⟩ := HR γ hγ hle5 (4 * q)
  refine ⟨B, hBt, fun M hM hrot μ hμ ξ hξ N hN y hU t ht ↦ ?_⟩
  have := ivlim_neBot
  have hQ : cube (latticePt (-N) y) (-N) ⊆ cube 0 0 := (TwoLevel.chainA_cube_subset _ (by omega)).trans hU
  set η : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (Ct * Real.exp (-t))) with hη
  have hη2 : η ^ 2 = ENNReal.ofReal (Ct * Real.exp (-t)) := by
    rw [hη, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hlhs := HY γ hγ hle3 M hM hrot μ hμ ξ hξ N y hQ q hq (ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B1)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB1t) fun ν ↦
      HB1 { M with nu := ν.1, nu_pos := ν.2 } hM hrot ξ hξ _ _ hQ
  have hscale : (((2 : ℕ) : ℤ) - N) = -N + 2 := by omega
  have hosc := HO γ hγ hle6 M hM hrot (2 * q) (by linarith) 2 ξ N {y} (fun _ ↦ 1)
    (fun m hm ↦ ⟨zero_le_one, by simpa only [Finset.mem_singleton.1 hm, hscale] using hU⟩)
  simp only [hscale, Finset.sum_singleton, one_mul] at hosc
  have hev : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ν.1 ≤ profile 0 γ cstar ((-N + 2 : ℤ) : ℝ) :=
    eventually_comap.2 (((eventually_le_nhds (profile_pos hγ hc.1 ((-N + 2 : ℤ) : ℝ))).filter_mono
      nhdsWithin_le_nhds).mono fun _ hv _ e ↦ e ▸ hv)
  refine le_of_tendsto_of_tendsto hlhs ((ENNReal.Tendsto.const_mul hosc (Or.inr ENNReal.ofReal_ne_top)).add_const _)
    (hev.mono fun ν hν ↦ ?_)
  set M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hM'
  exact HY2 γ hγ hle1 M' hM hrot ξ hξ N (by omega) y hU hν _ η B q (by linarith)
    (by rw [hη2]; exact HT γ M' hM hrot hle2 _ (-N + 2) (by omega) t ht) (HB M' hM hrot ⟨M'.nu, M'.nu_pos⟩)

/-- **(e.ex.cell), second bound, averaged over the cells, at `ν = 0`**, for `N ≥ 3`. -/
theorem extwo_avg_Y (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C₂ Ct : ℝ, 0 < γ₀ ∧ 0 < C₂ ∧ 0 < Ct ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ q : ℝ, 1 ≤ q → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ), 3 ≤ N → ∀ t : ℝ, 1 ≤ t →
      (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ * ∑ᶠ y : cellIndex d (-N) (0 - 2),
          ∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul
            ((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal⁻¹ •
              μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))) ξ)) 0 ^ q) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (Ct * (1 + t) ^ 6) ^ 4) ^ q) *
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ (finite_cellIndex d (-N) (0 - 2)).toFinset,
          (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ * cubeOscillation (cube (latticePt (-N) m) (-N + 2))
            (-N + 2) (inviscidSolution 0 ξ ω) ^ (2 * q)) ∂M.P.toMeasure +
      ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B ^ (1 / 2 : ℝ) * ENNReal.ofReal (Real.sqrt (Ct * Real.exp (-t))) := by
  obtain ⟨γa, C₂, Ct, ha, hC₂, hCt, H⟩ := extwo_cell_Y_zero d hd cstar hc
  refine ⟨γa, C₂, Ct, ha, hC₂, hCt, fun γ hγ hle q hq ↦ ?_⟩
  obtain ⟨B, hBt, HB⟩ := H γ hγ hle q hq
  refine ⟨B, hBt, fun M hM hrot μ hμ ξ hξ N hN t ht ↦ ?_⟩
  have hSf : (cellIndex d (-N) (0 - 2)).Finite := finite_cellIndex d _ _
  have h0 : (cellIndex d (-N) (0 - 2)).Nonempty := ⟨0, by simp [cellIndex]⟩
  have hU : ∀ y : cellIndex d (-N) (0 - 2), cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2) ⊆ cube 0 0 :=
    fun y z hz ↦ by
      have := extwo_window (d := d) (N := N) hN (y := (y : Fin d → ℤ)) (by simp) hz
      rw [mem_cube_iff_norm_sub_lt]
      rw [mem_ball_zero_iff] at this
      norm_num at this ⊢
      linarith
  refine (extwo_finavg_le hSf h0 fun y ↦ HB M hM hrot μ hμ ξ hξ N (by omega) _ (hU y) t ht).trans ?_
  gcongr
  refine (extwo_lintegral_cellAvg_le (μ := M.P.toMeasure) hSf (fun (y : cellIndex d (-N) (0 - 2)) ω ↦
    cubeOscillation (cube (latticePt (-N) (y : Fin d → ℤ)) (-N + 2)) (-N + 2) (inviscidSolution 0 ξ ω) ^ (2 * q))
    fun y ω ↦ Real.rpow_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)) _).trans
    (le_of_eq (lintegral_congr fun ω ↦ ?_))
  rw [extwo_cellAvg_eq _ hSf (fun m ↦ cubeOscillation (cube (latticePt (-N) m) (-N + 2)) (-N + 2)
    (inviscidSolution 0 ξ ω) ^ (2 * q))]

end IntermittentField
