module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Frozen.exists_inviscidExponent
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Zero.Limits.Bridge
import ScalarMultifractal.OrderOne.Validity.Main
import ScalarMultifractal.Pressure.Exponent.Main
import ScalarMultifractal.Pressure.Join.Joining

/-!
# The exponent `ξ_p` at the orders from one on

Step 2 of the proof of Theorem 3.6(a) of *The multifractal structure* (`sections/06-pressure.tex:132`), without
hypotheses: the clauses of `pressure_fixed_intensity` on the exponent, and its identification with the exponent of
*The intermittent field*, Theorem 3.4(b).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Join

/-- **Theorem 3.6(a), the exponent.** The first five clauses of `pressure_fixed_intensity`, for every interval `[p0, P]`
with `p0 ≥ 1`. For `1 < p0 < 2 < P` it applies to `[p0, P]` and to the larger interval `[(1 + p0) / 2, P + 1]` of the
proof; by the uniqueness in the first clause the two functions agree on `[p0, P]`. -/
theorem exists_pressure_exponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, 1 ≤ p0 → ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        (∀ p ∈ Set.Icc p0 P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
          AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)) M.P.toMeasure ∧
          0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤) ∧
        (∀ p ∈ Set.Icc p0 P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξe p))) ∧
        ConvexOn ℝ (Set.Icc p0 P) ξe ∧
        (∀ p ∈ Set.Icc p0 P, |ξe p - γ * growthExponent d p| ≤ C * γ / h) := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P hp0
  obtain ⟨γ₁, C, hγ₁, hC, HE⟩ := Exponent.exists_exponent_of_join_cond d hd cstar hcstar κ hκ P
  obtain ⟨γ₂, hγ₂, HJ⟩ := exists_inviscidStructureFn_joining d hd cstar hcstar κ hκ (max P 1) (le_max_right _ _)
  obtain ⟨γ₃, hγ₃, HV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), C, lt_min hγ₁ (lt_min hγ₂ hγ₃), hC, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨h₁, h₂, h₃⟩ := hle
  obtain ⟨Cγ, hCγ, HJ⟩ := HJ γ hγ h₂
  intro h M hM hrot
  obtain ⟨ξ, huniq, hlim, hconv, hbound⟩ := HE γ hγ h₁ M hM hrot p0 Cγ Cγ hp0 hCγ hCγ.le
    fun p hp ↦ HJ M hM hrot p ⟨hp0.trans hp.1, hp.2.trans (le_max_left _ _)⟩
  exact ⟨ξ, huniq, fun p hp e' he ↦ (HV γ hγ h₃ M hM hrot e' he p (by linarith only [hp0, hp.1])).2,
    fun p hp e' he ↦ (hlim p hp e' he).1, hconv, fun p hp ↦ (hbound p hp).1⟩

/-- **The exponent is that of *The intermittent field*, Theorem 3.4(b).** The function `ξ` of
`IntermittentField.exists_inviscidExponent`, with all its properties, has as its value at every order `p ∈ [2, p_*]`
the one number `x` with `IsInviscidExponent M p x`, and `[2, p_*]` contains any given `[2, P₁]` for small `γ`. So it
is the function of `exists_pressure_exponent` wherever both are defined. -/
theorem exists_isInviscidExponent_iff (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ crg C : ℝ, 0 < crg ∧ 0 < C ∧ ∀ P₁ : ℝ, ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      P₁ ≤ pstar ∧
      ∃ Cpγ : ℝ → ℝ,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξ : ℝ → ℝ,
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ x : ℝ, IsInviscidExponent M p x ↔ x = ξ p) ∧
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p → p ≤ pstar →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξ p)) ∧
          ∀ (N : ℤ) (hN : 2 ≤ N),
            N * ξ p * Real.log 3 - Cpγ p * Real.log (N + 2) ≤
              Real.log (inviscidStructureFn M e' p N hN).toReal) ∧
        ConvexOn ℝ (Set.Icc 2 pstar) ξ ∧
        MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 pstar) ∧
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar →
          max (p * γ / 2) (γ * growthExponent d p * (1 - C / h)) ≤ ξ p ∧
          ξ p ≤ γ * growthExponent d p * (1 + C / h)) ∧
        ∀ x : ℝ, 0 < x → x ≤ h ^ (-(1 / 2 : ℝ)) →
          ξ (2 + x) - γ * growthExponent d (2 + x) ≤ C * γ * x * h ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨γ₁, crg, C, hγ₁, hcrg, hC, H⟩ := exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, HV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  obtain ⟨e₀, he₀⟩ := exexist_unit_vec d hd
  refine ⟨crg, C, hcrg, hC, fun P₁ ↦ ?_⟩
  have hP : 0 < max P₁ 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨γ₃, hγ₃, -, HT⟩ := exconv_blockLength_threshold hκ.1 1 (c := (max P₁ 1 / crg) ^ (-2 : ℝ)) (by positivity)
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨h₁, h₂, h₃⟩ := hle
  obtain ⟨-, Cpγ, H⟩ := H γ hγ h₁
  obtain ⟨hh, hγh⟩ := HT γ hγ h₃
  have hh0 : (0 : ℝ) < blockLength κ γ := zero_lt_one.trans_le hh
  refine ⟨(le_max_left P₁ 1).trans ?_, Cpγ, fun M hM hrot ↦ ?_⟩
  · have h := Real.rpow_le_rpow_of_nonpos (by positivity) hγh (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, Real.rpow_one,
      div_le_iff₀' hcrg] at h
  obtain ⟨ξ, hlim, hrest⟩ := H M hM hrot
  refine ⟨ξ, fun p hp hpP x ↦ ⟨fun hx ↦ ?_, ?_⟩, hlim, hrest⟩
  · exact Zero.qizero_eq_of_logRate (hx e₀ he₀) (hlim e₀ he₀ p hp hpP).1
  · rintro rfl e' he
    exact Common.qicommon_tendsto_logRate
      (.of_forall fun k ↦ ((HV γ hγ h₂ M hM hrot e' he p (by linarith only [hp])).2 _ _).2) (hlim e' he p hp hpP).1

end ScalarMultifractal.Pressure.Join
