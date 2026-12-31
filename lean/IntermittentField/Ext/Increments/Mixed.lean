module

public import IntermittentField.Frozen.Defs.incrementMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Ext.Increments.LowerBound
import IntermittentField.Ext.Increments.Rate
import IntermittentField.Ext.IncRate.BlockMixes
import IntermittentField.Ext.IncRate.Vectors
import IntermittentField.Exponents.Second.Pass2.Integrate

/-! Block mixing and the boundary-layer estimate give the lower depth rate for every pair. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- On the mixing window the increment lower exponent tolerance holds at large depths,
uniformly over the radius in the depth interval and over the two directions. -/
theorem inc_mixed_lower_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      0 < blockLength κ γ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ e' : Vec d, vecNorm e' = 1 →
      let S (n : ℕ) := inviscidStructureFn M e' p (n + 2) (by omega)
      (∀ n, 0 < S n ∧ S n < ⊤) →
      ∀ ξ : ℝ, 0 < ξ → ξ < p / 2 →
      Tendsto (fun n : ℕ ↦ Real.logb 3 (S n).toReal / ((n : ℝ) + 2)) atTop (𝓝 ξ) →
      ∀ (U : (ℤ → ShellField d) → Vec d → Vec d → ℝ),
      Measurable (fun z : (ℤ → ShellField d) × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ e, U ω e = inviscidSolution 0 e ω) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ e : Vec d, inviscidSolution 0 e ω =
        fun x ↦ ∑ i, e i * inviscidSolution 0 (Pi.single i 1) ω x) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))),
        (3 : ℝ) ^ (-((n : ℤ) + 2) - 1) ≤ r → r < (3 : ℝ) ^ (-((n : ℤ) + 2)) →
        ∀ e v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ENNReal.ofReal ((3 : ℝ) ^ ((ξ - ε) / p * ((n : ℝ) + 2))) ≤
            ENNReal.ofReal r⁻¹ * incrementMoment M p hp r hr e v ^ (1 / p : ℝ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨J₁, c, hc, HM⟩ := block_mixes d hd cstar hcstar κ hκ
  let J := J₁ + 1
  let j₀ := 2 * J + 2
  let j₁ := j₀ + J + 1
  obtain ⟨crg, γB, γmix, hcrg, _, hmix, hmixB, _, HM⟩ :=
    HM J j₀ j₁ (by dsimp [J]; omega) (by dsimp [J]; omega) le_rfl rfl
  obtain ⟨γv, hγv, HV⟩ := incrate_vectors d hd cstar hcstar
  obtain ⟨C, hC, HC⟩ := inc_projected_moment_le d hd
  refine ⟨min γmix γv, crg, lt_min hmix hγv, hcrg, ?_⟩
  intro γ hγ hγle hh M hM hrot p hp hp' e' he' S hS ξ hξ hξp hlim U hU hEq hlin ε hε
  let h := blockLength κ γ
  let K := ((j₁ : ℤ) + 1) * h + 2
  let H := ((j₀ : ℤ) + 1) * h
  have hK : 2 ≤ K := by
    have := mul_nonneg (show (0 : ℤ) ≤ (j₁ : ℤ) + 1 by positivity) hh.le
    dsimp only [K, h]
    omega
  have hmix' := (HM γ hγ ((hγle.trans (min_le_left _ _)).trans hmixB)).2
    (hγle.trans (min_le_left _ _)) M hM hrot p ⟨hp, hp'⟩
  have hvec := HV γ hγ (hγle.trans (min_le_right _ _)) M hM hrot e'
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let I (n : ℕ) := { r : ℝ // r ∈ Set.Ico ((3 : ℝ) ^ (-((n : ℤ) + 2) - 1)) ((3 : ℝ) ^ (-((n : ℤ) + 2))) }
    × Sph × Sph
  have hdom (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hlo : (3 : ℝ) ^ (-((n : ℤ) + 2) - 1) ≤ r)
      (hhi : r < (3 : ℝ) ^ (-((n : ℤ) + 2))) : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) :=
    ⟨(zpow_pos (by norm_num) _).trans_le hlo,
      hhi.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
  let X (n : ℕ) (i : I n) := if hn : 2 ≤ n then
    ENNReal.ofReal i.1.val⁻¹ * incrementMoment M p hp i.1.val
      (hdom _ hn _ i.1.property.1 i.1.property.2) i.2.1 i.2.2 ^ (1 / p : ℝ) else 0
  have hγh : 0 < γ * (h : ℝ) := mul_pos hγ (by exact_mod_cast hh)
  have hc' : 0 < c * (γ * (h : ℝ)) ^ (1 / 2 : ℝ) := by positivity
  have hC' : 0 < C * Real.sqrt d := by positivity
  have Hrate := inc_lower_rate_of_series S X hp hξ hξp hc' hC' hS hlim K H ?_ hε
  · filter_upwards [Hrate, eventually_ge_atTop 2] with n hn hn₂ r hr hrlo hrhi e v
    simpa only [X, dite_eq_left hn₂] using hn (⟨r, hrlo, hrhi⟩, e, v)
  · intro n k hn hk hnK i
    let N : ℤ := n + 2
    let D : ℤ := N + 1 - k
    have hD : K ≤ D := by simpa [D, N, add_assoc] using hnK
    have hd2 : 2 ≤ D := hK.trans hD
    have hn₂ : 2 ≤ n := by omega
    let e := i.2.1
    let v := i.2.2
    let r := i.1.val
    have hr := hdom n hn₂ r i.1.property.1 i.1.property.2
    have he := extwo_vecNorm_sphere e
    have hv := extwo_vecNorm_sphere v
    obtain ⟨_, _, _, _, _, hmix⟩ := hmix' (WithLp.ofLp e.val) (WithLp.ofLp v.val) e' he hv he' D hD
    have Hvec (L : ℤ) (hL : 2 ≤ L) := (hvec _ _ he' he hv p hp L hL).2.2
    have hlow := HC M U hU hEq hlin p hp e v e' Hvec N k hn hk (by omega) r hr
      i.1.property.1 i.1.property.2
    have hshift : (((n : ℤ) + 1 - k - H).toNat : ℤ) + 2 = D - H := by
      have hh' : H ≤ D - 2 := by
        have hprod := mul_le_mul_of_nonneg_right
          (show (j₀ : ℤ) + 1 ≤ (j₁ : ℤ) + 1 by dsimp [j₁]; omega) hh.le
        dsimp only [K, H, h] at hD ⊢
        omega
      omega
    have hEqL : -D = -N - 1 + k := by dsimp [D]; ring
    simp only [X, dite_eq_left hn₂]
    have hscale (s : ℕ) : (N + (s : ℤ)) = ((n + s : ℕ) : ℤ) + 2 := by push_cast; dsimp [N]; ring
    simp_rw [hscale] at hlow
    let Proj (L : ℤ) := (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d L (-2)) fun y ↦
      |vecDot (WithLp.ofLp v.val)
        (matVecMul (inviscidCellMatrix 0 (latticePt L y) L ω) (WithLp.ofLp e.val))| ^ p)
      ∂M.P.toMeasure) ^ (1 / p : ℝ)
    change _ ≤ Proj (-D) at hmix
    change Proj (-N - 1 + k) ≤ _ at hlow
    rw [hEqL] at hmix
    have hlink := hmix.trans hlow
    simpa only [S, hshift, H] using hlink

end IntermittentField
