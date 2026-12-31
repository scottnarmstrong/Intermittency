module

public import IntermittentField.Exponents.Second.Pass2.UpperBound
public import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Exponents.Oscillation.Sum.Main
import IntermittentField.Exponents.Conventions.Step.Short
import IntermittentField.Exponents.Conventions.Face
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Second.Lower

/-!
# Theorem 3.4(c), (e.ex.two): `𝒟_q(N) ≈ 3^{-γqN} 𝒮⁰_{2q}(N)` for `q ∈ [1, p*/2]` (08:240-266)

For every `crg ≤ crg₀` and small `γ`,
`p* = crg (γ h)^{-1/2} ≥ 4`, and for `1 ≤ q ≤ p*/2` there are `c, C > 0` such that for every `N ≥ 2`
`c (N+3)^{-12q} 3^{-γqN} 𝒮⁰_{2q}(N) ≤ 𝒟_q(N) ≤ C (N+3)^{24q} 3^{-γqN} 𝒮⁰_{2q}(N)`, `0 < 𝒟_q(N) < ⊤`.
The bounds are `extwo_core_lower` and `extwo_core_upper`; the oscillation bound is `exosc_sum`.
The shared bookkeeping (`p* ≥ 4`, the oscillation bound and the moment hypothesis) is `extwo_two_inputs`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The hypotheses of the cell bounds for `q ∈ [1, p*/2]`: `𝒮⁰_{2q}` is finite and at least `(3/4)^{2q}`, and the
window oscillations are at most `C_os 𝒮⁰_{2q}`; `p* ≥ 4`. -/
theorem extwo_two_inputs (d : ℕ)
    (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ crg₀ : ℝ, 0 < crg₀ ∧ ∀ crg : ℝ, 0 < crg → crg ≤ crg₀ →
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧ ∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∃ Cos : ℝ, 0 < Cos ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        ENNReal.ofReal ((3 / 4 : ℝ) ^ (2 * q)) ≤ inviscidStructureFn M e' (2 * q) N hN ∧
          inviscidStructureFn M e' (2 * q) N hN < ⊤) ∧
      (∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ (N : ℤ) (hN : 3 ≤ N),
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ (finite_cellIndex d (-N) (0 - 2)).toFinset,
          (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ * cubeOscillation (cube (latticePt (-N) m) (-N + 2))
            (-N + 2) (inviscidSolution 0 ξ ω) ^ (2 * q)) ∂M.P.toMeasure ≤
          ENNReal.ofReal Cos * inviscidStructureFn M e' (2 * q) N (by omega)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γo, crgo, hγo, hcrgo, HO⟩ := exosc_sum d hd cstar hcstar κ hκ
  obtain ⟨γs, crgs, Cs, hγs, hcrgs, hCs, HS⟩ := exconv_short d hd cstar hcstar κ hκ
  obtain ⟨γf, hγf, HF⟩ := exconv_face d hd cstar hcstar
  refine ⟨min crgo crgs, lt_min hcrgo hcrgs, fun crg hcrg hle ↦ ?_⟩
  obtain ⟨γt, hγt, -, HT⟩ := exconv_blockLength_threshold hκ.1 1 (c := (crg / 4) ^ 2) (by positivity)
  refine ⟨min (min γo γs) (min γf γt), lt_min (lt_min hγo hγs) (lt_min hγf hγt), fun γ hγ hγle ↦ ?_⟩
  simp only [le_min_iff] at hγle
  obtain ⟨⟨hγ3, hγ4⟩, hγ5, hγ6⟩ := hγle
  obtain ⟨hbl1, hbl2⟩ := HT γ hγ hγ6
  have hx : 0 < γ * (blockLength κ γ : ℝ) := mul_pos hγ (by linarith)
  have hp4 : 4 ≤ crg * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have h1 : ((crg / 4) ^ 2) ^ (-(1 / 2 : ℝ)) = 4 / crg := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one]; field_simp
    have h2 := Real.rpow_le_rpow_of_nonpos hx hbl2 (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
    rw [h1] at h2
    calc (4 : ℝ) = crg * (4 / crg) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hcrg.le
  refine ⟨hp4, fun q hq hqp ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hxr := Real.rpow_nonneg hx.le (-(1 / 2 : ℝ))
  have hpq : 2 * q ≤ crgo * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_right (hle.trans (min_le_left _ _)) hxr
    linarith
  have hpq' : 2 * q ≤ crgs * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_right (hle.trans (min_le_right _ _)) hxr
    linarith
  obtain ⟨Cos, hCos, HOs⟩ := HO γ hγ hγ3 (2 * q) (by linarith) hpq 2 ((3 : ℝ) ^ (2 * d))
    (one_le_pow₀ (by norm_num))
  refine ⟨Cos, hCos, fun M hM hrot ↦ ⟨fun e' he N hN ↦ ?_, fun e' ξ he hξ N hN ↦ ?_⟩⟩
  · refine ⟨(HF γ hγ hγ5 M hM hrot e' he (2 * q) (by linarith)).2 N hN, ?_⟩
    obtain ⟨-, Cp, -, HSp⟩ := HS γ hγ hγ4 (2 * q) (by linarith) hpq'
    exact (HSp M hM hrot e' he N hN 0).2.1
  · have h := HOs M hM hrot e' ξ he hξ N (by omega) _ (fun _ ↦ (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹)
      (fun m hm ↦ extwo_weights hN hm)
    have e : (((2 : ℕ) : ℤ) - N) = -N + 2 := by push_cast; ring
    simp only [e] at h
    exact h

/-- **(e.ex.two)** (08:266). -/
theorem extwo_two (d : ℕ)
    (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ crg₀ : ℝ, 0 < crg₀ ∧ ∀ crg : ℝ, 0 < crg → crg ≤ crg₀ →
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧ ∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        0 < dissipationMoment M μ q N hN ∧ dissipationMoment M μ q N hN < ⊤ ∧
        ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-12 * q) * (3 : ℝ) ^ (-(γ * q * N))) *
            inviscidStructureFn M e' (2 * q) N hN ≤ dissipationMoment M μ q N hN ∧
        dissipationMoment M μ q N hN ≤
          ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))) *
            inviscidStructureFn M e' (2 * q) N hN := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γl, hγl, HLow⟩ := extwo_core_lower d hd cstar hcstar
  obtain ⟨γu, hγu, HUp⟩ := extwo_core_upper d hd cstar hcstar
  obtain ⟨crg₀, hcrg₀, HI⟩ := extwo_two_inputs d hd cstar hcstar κ hκ
  refine ⟨crg₀, hcrg₀, fun crg hcrg hle ↦ ?_⟩
  obtain ⟨γI, hγI, HI'⟩ := HI crg hcrg hle
  refine ⟨min (min γl γu) γI, lt_min (lt_min hγl hγu) hγI, fun γ hγ hγle ↦ ?_⟩
  simp only [le_min_iff] at hγle
  obtain ⟨⟨hγ1, hγ2⟩, hγ3⟩ := hγle
  obtain ⟨hp4, HIq⟩ := HI' γ hγ hγ3
  refine ⟨hp4, fun q hq hqp ↦ ?_⟩
  obtain ⟨Cos, hCos, HIM⟩ := HIq q hq hqp
  obtain ⟨c, hc, HL⟩ := HLow γ hγ hγ1 q hq
  obtain ⟨C, hC, HU⟩ := HUp γ hγ hγ2 q hq Cos hCos
  refine ⟨c, C, hc, hC, fun M hM hrot μ hμ e' he N hN ↦ ?_⟩
  obtain ⟨hS, hosc⟩ := HIM M hM hrot
  have hlow := HL M hM hrot hS μ hμ e' he N hN
  obtain ⟨hfin, hup⟩ := HU M hM hrot hS hosc μ hμ e' he N hN
  refine ⟨?_, hfin, hlow, hup⟩
  refine lt_of_lt_of_le (ENNReal.mul_pos ?_ ?_) hlow
  · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) (hS e' he N hN).1).ne'

end IntermittentField
