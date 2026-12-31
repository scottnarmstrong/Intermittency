module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Conventions.Mean
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Conventions.Step.Step
import IntermittentField.Frozen.integral_cubeMatrix_eq_meanFactor
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Inviscid.Limit.Dict

/-!
# (e.ex.step) as `ν ↓ 0` (08:36-37)

In `exconv_step` (at `n = 0`), `𝒮^ν_p(m; 0) → 𝒮⁰_p(m)` (`exconv_limit`) and the mean factors
`b_m^ν = 1 + β → b_γ` for both `m` and `m + h` (`exconv_limit_mean`, `integral_cubeMatrix_eq_meanFactor`),
so `𝒮⁰_p(m + h) ≤ (3^{γ A_d(p) h} + C p² γ) 𝒮⁰_p(m)` for `m = 2 + g`, `g ≥ (j₁ - 1) h`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- (e.ex.step) at `ν = 0` (08:36-37): `𝒮⁰_p(m + h) ≤ (3^{γ A_d(p) h} + C p² γ) 𝒮⁰_p(m)`, `m = 2 + g`. -/
theorem exconv_step_zero (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∃ j₁ : ℕ, 1 ≤ j₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ g : ℕ, (j₁ - 1) * (blockLength κ γ).toNat ≤ g →
        inviscidStructureFn M e' p (2 + g) (by omega) < ⊤ ∧
        inviscidStructureFn M e' p (2 + ((g + (blockLength κ γ).toNat : ℕ) : ℤ)) (by omega) < ⊤ ∧
        (inviscidStructureFn M e' p (2 + ((g + (blockLength κ γ).toNat : ℕ) : ℤ)) (by omega)).toReal ≤
          ((3 : ℝ) ^ (γ * growthExponent d p * (blockLength κ γ : ℝ)) + C * p ^ 2 * γ) *
            (inviscidStructureFn M e' p (2 + g) (by omega)).toReal := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γS, crg, C, hγS, hcrg, hC, j₁, hj₁, HS⟩ := exconv_step d hd cstar hcstar κ hκ
  obtain ⟨γL, hγL, HL⟩ := exconv_limit d hd cstar hcstar
  obtain ⟨γM, hγM, HM⟩ := exconv_limit_mean d hd cstar hcstar
  obtain ⟨γE, hγE, HE⟩ := inviscidStructureFn_eq d hd cstar hcstar
  obtain ⟨γT, hγT, -, HT⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  refine ⟨min (min (min γS γL) (min γM γE)) γT, crg, C,
    lt_min (lt_min (lt_min hγS hγL) (lt_min hγM hγE)) hγT, hcrg, hC, j₁,
    hj₁, fun γ hγ hle M hM hrot e' he p hp hpc g hg ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hγS', hγL'⟩, hγM', hγE'⟩, hγT'⟩ := hle
  set h : ℕ := (blockLength κ γ).toNat with hhd
  have := ivlim_neBot
  set F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0) with hF
  have hcongr : ∀ (a b : ℤ) (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
      inviscidStructureFn M e' p a ha = inviscidStructureFn M e' p b hb := by
    rintro a b rfl _ _
    rfl
  have hn0 : ∀ s : ℤ, s = 0 + 2 + (s - 2) := fun s ↦ by ring
  -- finiteness and convergence of the structure functions at the two scales
  have hfin : ∀ s : ℤ, ∀ hs : 2 ≤ s, inviscidStructureFn M e' p s hs < ⊤ ∧
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p s 0
        (by omega)) F (𝓝 (inviscidStructureFn M e' p s hs)) := fun s hs ↦ by
    have h1 := HL γ hγ hγL' M hM hrot e' he p hp s 0 (by omega)
    have h2 := (HE γ hγ hγE' M hM hrot e' he p hp s 0 (by omega)).2
    rw [hcongr (s - 0) s (sub_zero s) _ hs] at h1 h2
    exact ⟨h2, h1⟩
  obtain ⟨b, hb, -, hbm⟩ := HM γ hγ hγM' M hM hrot
  have hb0 : 0 < b := by linarith [(abs_le.1 hb).1]
  -- the mean factors converge to `b`
  have hmf : ∀ s : ℤ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      meanFactor { M with nu := ν.1, nu_pos := ν.2 } s) F (𝓝 b) := fun s ↦ by
    let i0 : Fin d := ⟨0, by omega⟩
    have := (hbm s i0 i0)
    simp only [Matrix.one_apply_eq, mul_one] at this
    refine this.congr fun ν ↦ ?_
    obtain ⟨hint, hmean⟩ := integral_cubeMatrix_eq_meanFactor { M with nu := ν.1, nu_pos := ν.2 } s
    have h1 := (hmean (meanFactor { M with nu := ν.1, nu_pos := ν.2 } s)).2 rfl
    have h2 := ((Matrix.entryLinearMap ℝ ℝ i0 i0).toContinuousLinearMap.integral_comp_comm hint)
    have h3 : ∫ ω, cubeMatrix ν.2 s 0 (cube 0 (s - 2)) ω i0 i0 ∂M.P.toMeasure =
        (∫ ω, cubeMatrix ν.2 s 0 (cube 0 (s - 2)) ω ∂M.P.toMeasure) i0 i0 := h2
    rw [h3, h1]
    simp
  have hh1 : 0 < (blockLength κ γ : ℝ) := by linarith [(HT γ hγ hγT').1]
  have hmol : ∀ᶠ ν in F, molecularRatio ν.1 γ cstar (0 + 2) < 1 / (blockLength κ γ : ℝ) := by
    have hc : Continuous fun x : ℝ ↦ molecularRatio x γ cstar (0 + 2) := by
      unfold molecularRatio; fun_prop
    have h0 : molecularRatio 0 γ cstar (0 + 2) = 0 := by simp [molecularRatio]
    have hval : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) F (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have := (hc.tendsto 0).comp hval
    rw [h0] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  set s0 : ℤ := 0 + 2 + g with hs0
  set s1 : ℤ := 0 + 2 + ((g + h : ℕ) : ℤ) with hs1
  obtain ⟨hf0, hl0⟩ := hfin s0 (by omega)
  obtain ⟨hf1, hl1⟩ := hfin s1 (by omega)
  have hb0p : 0 < b ^ p := Real.rpow_pos_of_pos hb0 p
  set ρ' : ℝ := (3 : ℝ) ^ (γ * growthExponent d p * (blockLength κ γ : ℝ)) + C * p ^ 2 * γ with hρ'
  have hA := ((ENNReal.tendsto_toReal hf1.ne).comp hl1).div
    ((hmf s1).rpow_const (Or.inl hb0.ne')) hb0p.ne'
  have hB := (((ENNReal.tendsto_toReal hf0.ne).comp hl0).div
    ((hmf s0).rpow_const (Or.inl hb0.ne')) hb0p.ne').const_mul ρ'
  have hev : ∀ᶠ ν in F, (structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p s1 0 (by omega)).toReal /
        meanFactor { M with nu := ν.1, nu_pos := ν.2 } s1 ^ p ≤
      ρ' * ((structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p s0 0 (by omega)).toReal /
        meanFactor { M with nu := ν.1, nu_pos := ν.2 } s0 ^ p) := by
    filter_upwards [hmol] with ν hν
    have hMν : IsShellModel { M with nu := ν.1, nu_pos := ν.2 } γ cstar := hM
    have hrotν : IsRotationInvariant { M with nu := ν.1, nu_pos := ν.2 } := hrot
    exact (HS γ hγ hγS' { M with nu := ν.1, nu_pos := ν.2 } hMν hrotν e' he p hp hpc 0 hν.le g hg).2.2.2.2.2.2
  have key := le_of_tendsto_of_tendsto hA hB hev
  have key' : (inviscidStructureFn M e' p s1 (by omega)).toReal ≤
      ρ' * (inviscidStructureFn M e' p s0 (by omega)).toReal := by
    rw [div_le_iff₀ hb0p] at key
    refine key.trans (le_of_eq ?_)
    field_simp
  have q0 : inviscidStructureFn M e' p (2 + g) (by omega) = inviscidStructureFn M e' p s0 (by omega) := by
    congr 1
  have q1 : inviscidStructureFn M e' p (2 + ((g + h : ℕ) : ℤ)) (by omega) =
      inviscidStructureFn M e' p s1 (by omega) := by
    congr 1
  rw [q0, q1]
  exact ⟨hf0, hf1, key'⟩

end IntermittentField
