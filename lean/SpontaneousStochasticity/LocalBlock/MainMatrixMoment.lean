module

public import SpontaneousStochasticity.LocalBlock.TruncatedMatrixMean
import SpontaneousStochasticity.LocalBlock.TruncatedMatrixMoment
import SpontaneousStochasticity.LocalBlock.MatrixGroupMoment
import SpontaneousStochasticity.LocalBlock.ChildFailure
public import SpontaneousStochasticity.LocalBlock.TriadicColors
import SpontaneousStochasticity.Pairing.Moments

/-! # The complete good-child matrix average on a reference parent -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Interfaces.Dirmean Interfaces.Common Interfaces.Contract Pairing
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

/-- The good-child matrix average has the sensitivity term, the cutoff
mean error, the finite-color fluctuation, and the exponentially small
omitted mean. The constants for the first two errors are fixed before
choosing the cell spacings. -/
theorem localBlock_mainMatrixMoment (d : ℕ) (hd : 2 ≤ d) (cstar Creg Cψ : ℝ)
    (hcs : 0 < cstar) (hCψ : 0 < Cψ) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ α A B : ℝ, 0 < α ∧ 0 < A ∧ 0 < B ∧
    ∀ (k : ℤ) (hk : dirichletCellMinScale d ≤ k) (δ : ℝ), 0 < δ →
    ∃ γ₀ C c : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧ 0 < c ∧
    ∀ {γ : ℝ} (_hγ : 0 < γ), γ ≤ γ₀ →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m k1 : ℤ) (_hk1 : 3 ≤ k1),
      Creg * Real.sqrt γ ≤ 1 / 4 →
      ∀ ψ : Vec d → ℝ, ∀ hψ : isDirichletCellBump (m + k) Cψ ψ,
      ∀ N : ℕ, 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1) →
      let S := localBlock_parentGrid d N
      let z (a : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m + k - 1) • fun i => (a i : ℝ)
      let M (ω : ShellSequence d) := (localBlock_childGood hP ν Creg δ 40 m k
        (localBlock_childScale_range hd hk).1 0).indicator
          (localBlock_cellMatrix m k ν (effectiveDiffusivity P hP m ν) Cψ ψ hψ) ω
      let F (ω : ShellSequence d) := ((S.card : ℝ)⁻¹) •
        (∑ a ∈ S, M (ShellField.translateSequence (z a) ω))
      eLpNorm (fun ω => matrixOperatorNorm (F ω)) 4 P.toMeasure ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-(d : ℤ)) * cutoffSensitivity P hP m ν) +
        ENNReal.ofReal (A * (3 : ℝ) ^ (-α * (k : ℝ)) +
          B * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ)) *
            (3 : ℝ) ^ (-(d : ℝ) / 2 * ((k1 : ℝ) - 3)) +
          C * Real.exp (-c / Real.sqrt γ)) * localPairingFourthMoment hP Creg m ν := by
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨gB, α, A, D, hgB, hgB₁, hα, hA, hD, HB⟩ :=
    localBlock_truncatedMatrixMean d hd cstar Creg Cψ hcs hCψ hreg
  obtain ⟨gM, B₀, hgM, _, hB₀, HM⟩ := localBlock_truncatedMatrixMoment d hd cstar Creg hcs hreg
  let B := (d : ℝ) ^ 2 * (3 * B₀ * Cψ)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨α, A, B, hα, hA, by dsimp only [B]; positivity, ?_⟩
  intro k hk δ hδ
  have hk₂ : 2 ≤ k := (localBlock_childScale_range hd hk).1
  obtain ⟨gT, D₀, c₀, hgT, _, hD₀, hc₀, HT⟩ := localBlock_childGood_tail d cstar Creg δ hcs hreg hδ k hk₂
  let C := D * D₀ ^ (3 / 8 : ℝ)
  let c := c₀ * (3 / 8)
  refine ⟨min gB (min gM gT), C, c, lt_min hgB (lt_min hgM hgT),
    (min_le_left _ _).trans hgB₁, by dsimp only [C]; positivity, by dsimp only [c]; positivity, ?_⟩
  intro γ hγ hsmall P hP ν m k1 hk1 hβ ψ hψ N hN S z M F
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact zero_le_one.trans h
  have hβ₀ : 0 ≤ Creg * Real.sqrt γ := mul_nonneg hCreg (Real.sqrt_nonneg _)
  have hβ' : Creg * Real.sqrt γ < 1 / 2 := hβ.trans_lt (by norm_num)
  let Z := localBlock_childGood hP ν Creg δ 40 m k hk₂ 0
  let ρ := localPairingFourthMoment hP Creg m ν
  let K := B₀ * Cψ * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ)) * ρ.toReal
  let M₀ : Mat d := fun i j => ∫ ω, M ω i j ∂P.toMeasure
  have hρ : ρ < ⊤ := localPairingFourthMoment_lt_top hP Creg hβ₀ hβ' m ν
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hZtail := HT hγ (hsmall.trans (min_le_of_right_le (min_le_right _ _))) hP ν m (0 : Fin d → ℤ)
  have hZtail' : P.toMeasure.real Zᶜ ≤ D₀ * Real.exp (-c₀ / Real.sqrt γ) := by
    have hz : ((3 : ℝ) ^ (m - 1) • fun i : Fin d => (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = (0 : Vec d) := by
      funext i
      change (3 : ℝ) ^ (m - 1) * ((0 : ℤ) : ℝ) = 0
      simp
    simpa only [Z, hz] using hZtail
  have hZtail'' : D * (P.toMeasure.real Zᶜ) ^ (3 / 8 : ℝ) ≤ C * Real.exp (-c / Real.sqrt γ) := by
    have hh := Real.rpow_le_rpow (measureReal_nonneg (μ := P.toMeasure)) hZtail' (by norm_num : (0 : ℝ) ≤ 3 / 8)
    refine (mul_le_mul_of_nonneg_left hh hD.le).trans_eq ?_
    rw [Real.mul_rpow hD₀.le (Real.exp_nonneg _), Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    dsimp only [C, c]
    rw [show (-c₀ / Real.sqrt γ) * (3 / 8) = -(c₀ * (3 / 8)) / Real.sqrt γ by ring]
    ring
  have hMean : matrixOperatorNorm M₀ ≤
      (3 : ℝ) ^ (-(d : ℤ)) * cutoffSensitivity P hP m ν +
        (A * (3 : ℝ) ^ (-α * (k : ℝ)) + C * Real.exp (-c / Real.sqrt γ)) * ρ.toReal := by
    refine (HB hγ (hsmall.trans (min_le_left _ _)) hP ν m k hk hk₂ δ ψ hψ).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl hZtail'')
      ENNReal.toReal_nonneg)
  have hMeas := localBlock_truncatedCellMatrix_measurable hP ν Creg δ 40 hCreg
    (hβ'.trans (by norm_num)) m k hk₂ Cψ ψ hψ
  have hMom (i j : Fin d) : MemLp (fun ω => M ω i j) 4 P.toMeasure ∧
      lpNorm (fun ω => M ω i j) 4 P.toMeasure ≤ K := by
    obtain ⟨hh, hb⟩ := HM hγ (hsmall.trans (min_le_of_right_le (min_le_left _ _))) hP ν m k hk₂ δ hδ.le
      hβ Cψ ψ hψ i j
    refine ⟨hh, ?_⟩
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hρ.ne) hb
    rwa [toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), max_eq_left hCψ.le] at ht
  let J := (3 : ℕ) ^ (k1 - 3).toNat
  have hJR : (J : ℝ) = (3 : ℝ) ^ (k1 - 3) := by
    dsimp only [J]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hNJ : 2 * (N : ℤ) + 1 = (3 ^ 4 : ℤ) * (J : ℤ) := by
    have hh : 2 * (N : ℝ) + 1 = (3 ^ 4 : ℝ) * (J : ℝ) := by
      rw [hN, hJR, ← show (3 : ℝ) ^ (4 : ℤ) = 3 ^ (4 : ℕ) by norm_num,
        ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 1
      omega
    exact_mod_cast hh
  have hAvg := localBlock_matrixGroupMoment hd hP m k hk N J hNJ M hMeas K hK
    (fun i j => (hMom i j).1) (fun i j => (hMom i j).2)
  have hRate : ((J ^ d : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) =
      (3 : ℝ) ^ (-(d : ℝ) / 2 * ((k1 : ℝ) - 3)) := by
    rw [Nat.cast_pow, hJR, ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Int.cast_sub, Int.cast_ofNat]
    congr 1
    ring
  refine hAvg.trans ?_
  rw [hRate]
  refine (ENNReal.ofReal_le_ofReal (add_le_add hMean le_rfl)).trans_eq ?_
  have hSens : 0 ≤ cutoffSensitivity P hP m ν := by
    unfold cutoffSensitivity
    exact div_nonneg (mul_nonneg ν.2.le (abs_nonneg _)) (effectiveDiffusivity P hP m ν).2.le
  have h₀ : 0 ≤ (3 : ℝ) ^ (-(d : ℤ)) * cutoffSensitivity P hP m ν := by positivity
  have h₁ : 0 ≤ A * (3 : ℝ) ^ (-α * (k : ℝ)) +
      B * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ)) * (3 : ℝ) ^ (-(d : ℝ) / 2 * ((k1 : ℝ) - 3)) +
      C * Real.exp (-c / Real.sqrt γ) := by positivity
  have hρeq : localPairingFourthMoment hP Creg m ν = ENNReal.ofReal ρ.toReal :=
    (ENNReal.ofReal_toReal hρ.ne).symm
  conv_rhs => rhs; rhs; rw [hρeq]
  rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_add h₀ (by positivity)]
  congr 1
  dsimp only [K, B]
  ring

end SpontaneousStochasticity.LocalBlock
