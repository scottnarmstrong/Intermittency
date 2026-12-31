module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Inviscid.Cells.Structure
import ScalarMultifractal.Cells.Enlarged
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Pressure.Energy.CellEnergy
import ScalarMultifractal.Pressure.Energy.CellGradient

/-!
# The two expectation bounds for the energy

The two bounds of (e.pr.energy), averaged over the cells of scale `-N` of `A_*` and in expectation, at zero viscosity
(Step 3 of the proof of Theorem 3.6(a), `sections/06-pressure.tex:135-140`). With `q = p/2`, uniformly in the unit
vector `ξ` and in `0 < p ≤ P`,
`𝔼 ⨍_Q |𝔹_Q ξ|^p ≤ C (N+3)^{12q} 3^{γqN} 𝔼 ⨍_Q (ξ·𝕐_Q ξ)^q + ε 3^{-LN}` and
`𝔼 ⨍_Q (ξ·𝕐_Q ξ)^q ≤ C (N+3)^{24q} 3^{-γqN} 𝔼 ⨍_Q M(9Q; u_ξ)^p + ε 3^{-LN}`,
for every `N ≥ 2`, every `L` and every `ε > 0`, with `C` depending also on `L` and `ε`. In the first bound `C` does not
depend on `γ`; in the second it does. The level of the ellipticity variable in the
one-cell bounds is a large multiple of `N + 3`.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency ScalarMultifractal.Cells
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Energy

variable {d : ℕ}

/-- The choice of the level: an exponential tail beats every geometric growth, with any constant. -/
private theorem exists_level (a L K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ τ : ℝ, 1 ≤ τ ∧ ∀ x : ℝ, 0 ≤ x →
      K * (3 : ℝ) ^ (a * x) * Real.exp (-(τ * (x + 3))) ≤ ε * (3 : ℝ) ^ (-(L * x)) := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hKε : 0 ≤ K / ε := by positivity
  refine ⟨1 + |a + L| * Real.log 3 + K / ε, by nlinarith [abs_nonneg (a + L)], fun x hx ↦ ?_⟩
  have h1 : K * Real.exp (-(K / ε)) ≤ ε := by
    have h := Real.add_one_le_exp (K / ε)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc K = ε * (K / ε) := by field_simp
      _ ≤ ε * Real.exp (K / ε) := by gcongr; linarith
  have h2 : Real.exp (-((1 + |a + L| * Real.log 3 + K / ε) * (x + 3))) ≤
      Real.exp (-(K / ε)) * (3 : ℝ) ^ (-((a + L) * x)) := by
    rw [Real.rpow_def_of_pos three_pos, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : (a + L) * x * Real.log 3 ≤ |a + L| * x * Real.log 3 := by
      gcongr
      exact le_abs_self _
    have h4 : 0 ≤ |a + L| * Real.log 3 := by positivity
    nlinarith [mul_nonneg hKε hx]
  calc K * (3 : ℝ) ^ (a * x) * Real.exp (-((1 + |a + L| * Real.log 3 + K / ε) * (x + 3)))
      ≤ K * (3 : ℝ) ^ (a * x) * (Real.exp (-(K / ε)) * (3 : ℝ) ^ (-((a + L) * x))) := by gcongr
    _ = K * Real.exp (-(K / ε)) * ((3 : ℝ) ^ (a * x) * (3 : ℝ) ^ (-((a + L) * x))) := by ring
    _ = K * Real.exp (-(K / ε)) * (3 : ℝ) ^ (-(L * x)) := by
        rw [← Real.rpow_add three_pos]
        ring_nf
    _ ≤ _ := by gcongr

/-- The factor of the one-cell bounds at the level `τ x`, with a constant uniform in the order. -/
private theorem factor_rpow_le {A τ x a q Q : ℝ} (k : ℕ) (hA : 1 ≤ A) (hτ : 0 ≤ τ) (hx : 1 ≤ x) (hq : 0 < q)
    (hqQ : q ≤ Q) :
    (A * (3 : ℝ) ^ a * (1 + τ * x) ^ k) ^ q ≤ (A * (1 + τ) ^ k) ^ Q * x ^ (k * q) * (3 : ℝ) ^ (a * q) := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : 1 ≤ A * (1 + τ) ^ k := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by linarith))
  calc (A * (3 : ℝ) ^ a * (1 + τ * x) ^ k) ^ q ≤ (A * (3 : ℝ) ^ a * ((1 + τ) * x) ^ k) ^ q := by
        gcongr
        nlinarith
    _ = (A * (1 + τ) ^ k * x ^ k * (3 : ℝ) ^ a) ^ q := by
        rw [mul_pow]
        ring_nf
    _ = (A * (1 + τ) ^ k) ^ q * x ^ (k * q) * (3 : ℝ) ^ (a * q) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast x k, ← Real.rpow_mul hx0, ← Real.rpow_mul three_pos.le]
    _ ≤ _ := by gcongr

/-- An average of bounds `f ≤ A g + R`. -/
private theorem sum_div_le {ι : Type*} {S : Finset ι} {f g : ι → ℝ≥0∞} {A R n : ℝ≥0∞} (hn : (S.card : ℝ≥0∞) = n)
    (hn0 : n ≠ 0) (h : ∀ y ∈ S, f y ≤ A * g y + R) : (∑ y ∈ S, f y) / n ≤ A * ((∑ y ∈ S, g y) / n) + R := by
  have hnt : n ≠ ⊤ := hn ▸ ENNReal.natCast_ne_top _
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum h) n).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hn, ENNReal.add_div, mul_div_assoc,
    mul_comm n R, mul_div_assoc, ENNReal.div_self hn0 hnt, mul_one]

/-- The number of cells, as a number of indices. -/
private theorem card_cellIndex_eq {n : ℤ} (hn : n ≤ -2) :
    (((finite_cellIndex d n (-2)).toFinset.card : ℕ) : ℝ≥0∞) = ((cubeCells (d := d) 0 (-2) n hn).card : ℝ≥0∞) ∧
      ((cubeCells (d := d) 0 (-2) n hn).card : ℝ≥0∞) ≠ 0 := by
  refine ⟨?_, Nat.cast_ne_zero.2 (cubeCells_nonempty _ _ _ _).card_pos.ne'⟩
  rw [Finset.card_eq_sum_ones (cubeCells _ _ _ _), sum_cubeCells, ← Finset.card_eq_sum_ones]

/-- **First expectation bound** (Step 3 of Theorem 3.6(a)): the mean of `⨍_Q |𝔹_Q ξ|^p` over the cells of scale `-N`
of `A_*` is bounded by that of the energy, uniformly in the unit vector `ξ` and in `0 < p ≤ P`. -/
theorem exists_mean_gradient_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ P L ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (ξ : {ξ : Vec d // vecNorm ξ = 1}) (p : ℝ) (hp : 0 < p), p ≤ P → ∀ (N : ℤ) (hN : 2 ≤ N),
        ∫⁻ ω, ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ.1 ω) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (12 * (p / 2)) * (3 : ℝ) ^ (γ * (p / 2) * N)) *
            ∫⁻ ω, cellDensityAvg (energyCellMass (some ξ) (μ ω)) (p / 2) (half_pos hp) 0 (-2) (-N) (by omega)
              ∂M.P.toMeasure +
          ENNReal.ofReal (ε * (3 : ℝ) ^ (-(L * N))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, C0, h1, hC0, H1⟩ := exists_cell_gradient_le d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun P L ε hε ↦ ?_⟩
  obtain ⟨τ, hτ, Hτ⟩ := exists_level P L (C0 ^ P * C0) ε (by positivity) hε
  refine ⟨(C0 * (1 + τ) ^ 12) ^ (P / 2), by positivity, fun γ hγ hle M hM hrot μ hμ ξ p hp hpP N hN ↦ ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hq := half_pos hp
  have hn : -N ≤ -2 := by omega
  have h2q : 2 * (p / 2) = p := by ring
  obtain ⟨hcard, hcard0⟩ := card_cellIndex_eq (d := d) hn
  have hm (y) (hy : y ∈ cellIndex d (-N) (-2)) : AEMeasurable (fun ω ↦ ENNReal.ofReal (vecNorm (matVecMul
      (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ.1) ^ p)) M.P.toMeasure := by
    have hc : Continuous fun A : Mat d ↦ vecNorm (matVecMul A ξ.1) ^ p := by
      refine Continuous.rpow_const ?_ fun _ ↦ Or.inr hp.le
      unfold vecNorm matVecMul
      fun_prop
    exact (H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot (-N) y (ivcells_cell_subset hn hy) _ hc).ennreal_ofReal
  have hL : ∫⁻ ω, ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ.1 ω) ∂M.P.toMeasure =
      (∑ y ∈ (finite_cellIndex d (-N) (-2)).toFinset, ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul
        (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ.1) ^ p) ∂M.P.toMeasure) /
        ((cubeCells (d := d) 0 (-2) (-N) hn).card : ℝ≥0∞) := by
    rw [← lintegral_finsetSum' _ fun y hy ↦ hm y ((Set.Finite.mem_toFinset _).1 hy), div_eq_mul_inv,
      ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hcard0)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← div_eq_mul_inv]
    exact ofReal_cellAvg_cellIndex hn (g := fun y ↦ vecNorm (matVecMul
      (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ.1) ^ p) fun y ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  rw [hL, (lintegral_cellDensityAvg hμ.2.1 M.P.toMeasure (some ξ) hq (-N) hn).2]
  refine sum_div_le hcard hcard0 fun y hy ↦ ?_
  have hcell := H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ ξ N hN y ((Set.Finite.mem_toFinset _).1 hy)
    (p / 2) (τ * (N + 3)) hq (by nlinarith)
  rw [h2q] at hcell
  refine hcell.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_))
  · gcongr
    have h := factor_rpow_le (a := γ * N) 12 hC0 (by linarith : 0 ≤ τ) (by linarith : (1 : ℝ) ≤ N + 3) hq
      (by linarith : p / 2 ≤ P / 2)
    refine h.trans_eq ?_
    rw [mul_right_comm γ]
    push_cast
    ring_nf
  · refine le_trans ?_ (Hτ N (by linarith))
    have h3 : (C0 * (3 : ℝ) ^ N) ^ p ≤ C0 ^ P * (3 : ℝ) ^ (P * N) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul three_pos.le]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC0 hpP)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)) (by positivity) (by positivity)
    calc (C0 * (3 : ℝ) ^ N) ^ p * (C0 * Real.exp (-(τ * (N + 3))))
        ≤ C0 ^ P * (3 : ℝ) ^ (P * N) * (C0 * Real.exp (-(τ * (N + 3)))) := by gcongr
      _ = _ := by ring

/-- **Second expectation bound** (Step 3 of Theorem 3.6(a)): the mean of the energy over the cells of scale `-N ≤ -2`
of `A_*` is bounded by that of the oscillations of `u_ξ` on the enlarged cells, uniformly in the unit vector `ξ` and in
`0 < p ≤ P`; `C` depends on `d, c⋆, γ, P, L, ε`. -/
theorem exists_mean_energy_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∀ P L ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (ξ : {ξ : Vec d // vecNorm ξ = 1}) (p : ℝ) (hp : 0 < p), p ≤ P → ∀ (N : ℤ) (hN : 2 ≤ N),
        ∫⁻ ω, cellDensityAvg (energyCellMass (some ξ) (μ ω)) (p / 2) (half_pos hp) 0 (-2) (-N) (by omega)
            ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * (p / 2)) * (3 : ℝ) ^ (-(γ * (p / 2) * N))) *
            ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
              cubeOscillation (cube (latticePt (-N) y) (-N + 2)) (-N + 2) (inviscidSolution 0 ξ.1 ω) ^ p)
              ∂M.P.toMeasure +
          ENNReal.ofReal (ε * (3 : ℝ) ^ (-(L * N))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, C0, h1, hC0, H1⟩ := exists_cell_energy_le d hd cstar hcstar
  refine ⟨min γ1 1, lt_min h1 one_pos, fun γ hγ hle P L ε hε ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H1 γ hγ (hle.trans (min_le_left _ _)) (P / 2)
  obtain ⟨τ, hτ, Hτ⟩ := exists_level (d * (P / 2)) L (C0 ^ (P / 2) * B) ε (by positivity) hε
  refine ⟨(9 * C0 * (1 + 2 * τ) ^ 24) ^ (P / 2), by positivity, fun M hM hrot μ hμ ξ p hp hpP N hN ↦ ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hq := half_pos hp
  have hn : -N ≤ -2 := by omega
  have h2q : 2 * (p / 2) = p := by ring
  obtain ⟨hcard, hcard0⟩ := card_cellIndex_eq (d := d) hn
  set O : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ω ↦
    cubeOscillation (cube (latticePt (-N) y) (-N + 2)) (-N + 2) (inviscidSolution 0 ξ.1 ω) ^ p with hO
  have hO0 (y ω) : 0 ≤ O y ω :=
    Real.rpow_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)) _
  have hR : (∑ y ∈ (finite_cellIndex d (-N) (-2)).toFinset, ∫⁻ ω, ENNReal.ofReal (O y ω) ∂M.P.toMeasure) /
        ((cubeCells (d := d) 0 (-2) (-N) hn).card : ℝ≥0∞) ≤
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦ O y ω) ∂M.P.toMeasure := by
    have hs (S : Finset (Fin d → ℤ)) : ∑ y ∈ S, ∫⁻ ω, ENNReal.ofReal (O y ω) ∂M.P.toMeasure ≤
        ∫⁻ ω, ∑ y ∈ S, ENNReal.ofReal (O y ω) ∂M.P.toMeasure := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        exact (add_le_add_right ih _).trans (le_lintegral_add _ _)
    rw [lintegral_congr fun ω ↦ ofReal_cellAvg_cellIndex hn (g := fun y ↦ O y ω) fun y ↦ hO0 y ω]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hcard0)]
    exact mul_le_mul_left (hs _) _
  rw [(lintegral_cellDensityAvg hμ.2.1 M.P.toMeasure (some ξ) hq (-N) hn).2]
  refine (sum_div_le hcard hcard0 (g := fun y ↦ ∫⁻ ω, ENNReal.ofReal (O y ω) ∂M.P.toMeasure)
    fun y hy ↦ ?_).trans (add_le_add_left (mul_le_mul_right hR _) _)
  have hcell := HB M hM hrot μ hμ ξ N hN y (enlarged_subset_unit hN ((Set.Finite.mem_toFinset _).1 hy))
    (p / 2) (2 * τ * (N + 3)) hq (by linarith) (by nlinarith)
  rw [h2q] at hcell
  refine hcell.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_))
  · gcongr
    have h9 : (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) ≤ 9 * (3 : ℝ) ^ (-(γ * N)) := by
      have e : (9 : ℝ) = 3 ^ (2 : ℝ) := by norm_num
      rw [e, ← Real.rpow_add three_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      nlinarith [hle.trans (min_le_right _ _)]
    have h := factor_rpow_le (a := -(γ * N)) 24 (by linarith : 1 ≤ 9 * C0) (by linarith : 0 ≤ 2 * τ)
      (by linarith : (1 : ℝ) ≤ N + 3) hq (by linarith : p / 2 ≤ P / 2)
    refine (Real.rpow_le_rpow (by positivity) ?_ hq.le).trans (h.trans_eq ?_)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc C0 * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) ≤ C0 * (9 * (3 : ℝ) ^ (-(γ * N))) := by gcongr
        _ = _ := by ring
    · rw [neg_mul, mul_right_comm γ]
      push_cast
      ring_nf
  · refine le_trans ?_ (Hτ N (by linarith))
    have e : -(2 * τ * ((N : ℝ) + 3)) / 2 = -(τ * (N + 3)) := by ring
    have h3 : (C0 * ((3 : ℝ) ^ N) ^ d) ^ (p / 2) ≤ C0 ^ (P / 2) * (3 : ℝ) ^ (d * (P / 2) * N) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_intCast, ← Real.rpow_natCast,
        ← Real.rpow_mul three_pos.le, ← Real.rpow_mul three_pos.le]
      have h5 : (0 : ℝ) ≤ N * d := by positivity
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC0 (by linarith))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)) (by positivity) (by positivity)
    rw [e]
    calc (C0 * ((3 : ℝ) ^ N) ^ d) ^ (p / 2) * (B * Real.exp (-(τ * (N + 3))))
        ≤ C0 ^ (P / 2) * (3 : ℝ) ^ (d * (P / 2) * N) * (B * Real.exp (-(τ * (N + 3)))) := by gcongr
      _ = _ := by ring

end ScalarMultifractal.Pressure.Energy
