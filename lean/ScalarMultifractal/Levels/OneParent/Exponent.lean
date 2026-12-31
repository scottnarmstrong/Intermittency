module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Ext.Join.StructureLimit
import ScalarMultifractal.Levels.OneParent.Inviscid
import ScalarMultifractal.Pressure.Join.Exponent

/-!
# The structure functions at small viscosity between two powers

Source: `sections/07-levels.tex:109, 124` (proof of Proposition 7.5, Steps 3 and 5). For small `γ` the exponents
`ξ_p`, `1 ≤ p ≤ P`, are positive and small, and for every `θ > 0` and every pair of scales at distance `N ≥ 2` the
structure functions at small `ν`
lie between `A⁻¹ 3^{(ξ_p-θ)N}` and `A 3^{(ξ_p+θ)N}`, with `A` independent of the scales.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

/-- `0 < γ g_p - Cγ/h` and `γ g_p + Cγ/h ≤ s` for small `γ` and large `h`. -/
private theorem exponent_small {d : ℕ} (hd : 2 ≤ d) {p P C γ h s x : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hγ : 0 < γ) (hh : 0 < h)
    (hC : 4 * C ≤ h) (hs : γ * (P * (P + d) + 1) ≤ s) (hx : |x - γ * growthExponent d p| ≤ C * γ / h) : 0 < x ∧ x ≤ s := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : C * γ / h ≤ γ / 4 := by
    rw [div_le_div_iff₀ hh (by norm_num)]
    nlinarith
  have h2 : 3 / 8 ≤ growthExponent d p := by
    rw [growthExponent, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h3 : growthExponent d p ≤ P * (P + d) := by
    rw [growthExponent, div_le_iff₀ (by positivity)]
    have h4 : p * (p + d) ≤ P * (P + d) := by gcongr; linarith
    have h5 : 0 ≤ P * (P + d) := by nlinarith
    nlinarith
  obtain ⟨h4, h5⟩ := abs_le.1 hx
  have h6 := mul_le_mul_of_nonneg_left h2 hγ.le
  have h7 := mul_le_mul_of_nonneg_left h3 hγ.le
  constructor <;> linarith

/-- **The exponents and the structure functions at small viscosity.** -/
theorem exists_level_exponents (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1)
    (P : ℝ) {s : ℝ} (hs : 0 < s) : ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξ : ℝ → ℝ, (∀ p ∈ Set.Icc 1 P, 0 < ξ p ∧ ξ p ≤ s ∧ ∀ x : ℝ, IsInviscidExponent M p x → x = ξ p) ∧
        ∀ p ∈ Set.Icc 1 P, ∀ θ : ℝ, 0 < θ → ∃ A : ℝ, 1 ≤ A ∧ ∀ (a : Fin d) (m n : ℤ) (hmn : n + 2 ≤ m),
          ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
            ENNReal.ofReal (A⁻¹ * (3 : ℝ) ^ ((ξ p - θ) * (m - n : ℤ))) ≤ structureFn { M with nu := ν.1, nu_pos := ν.2 } (Pi.single a 1) p m n hmn ∧
              structureFn { M with nu := ν.1, nu_pos := ν.2 } (Pi.single a 1) p m n hmn ≤ ENNReal.ofReal (A * (3 : ℝ) ^ ((ξ p + θ) * (m - n : ℤ))) := by
  obtain ⟨γ₁, C, hγ₁, hC, H⟩ := Pressure.Join.exists_pressure_exponent d hd cstar hcstar κ hκ 1 P le_rfl
  obtain ⟨γ₂, hγ₂, HL⟩ := exjoin_structure_limit d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, -, HB⟩ := Range.exists_block_length_threshold hκ.1 (4 * C + 1) one_pos 1 one_pos
  have hP : 0 < |P| * (|P| + d) + 1 := by positivity
  refine ⟨min γ₁ (min γ₂ (min γ₃ (s / (|P| * (|P| + d) + 1)))), by positivity, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨h1, h2, h3, h4⟩ := hle
  obtain ⟨ξ, huniq, hpos, hlim, -, hbd⟩ := H γ hγ h1 M hM hrot
  have hcast : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hB := (HB γ hγ h3 _ hcast).1
  rw [← Int.cast_natCast, hcast] at hB
  refine ⟨ξ, fun p hp ↦ ?_, fun p hp θ hθ ↦ ?_⟩
  · have h5 := exponent_small hd hp.1 (hp.2.trans (le_abs_self P)) hγ (by linarith : (0 : ℝ) < blockLength κ γ) (by linarith)
      ((le_div_iff₀ hP).1 h4) (hbd p hp)
    exact ⟨h5.1, h5.2, (huniq p hp).2⟩
  · obtain ⟨A, hA, HA⟩ := exists_inviscid_bounds M hθ (fun e' he N hN ↦ (hpos p hp e' he N hN).2) (hlim p hp)
    refine ⟨2 * A, by linarith, fun a m n hmn ↦ ?_⟩
    have ha : Book.Ch02.vecNorm (Pi.single a 1 : Vec d) = 1 := by simp [Book.Ch02.vecNorm]
    have ht := HL γ hγ h2 M hM hrot _ ha p (by linarith [hp.1]) m n hmn
    obtain ⟨h5, h6⟩ := HA a (m - n) (by omega)
    have h3 (t : ℝ) : 0 < (3 : ℝ) ^ t := by positivity
    have hA0 : 0 < A := by linarith
    have h7 : ENNReal.ofReal ((2 * A)⁻¹ * (3 : ℝ) ^ ((ξ p - θ) * (m - n : ℤ))) < inviscidStructureFn M (Pi.single a 1) p (m - n) (by omega) := by
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (mul_lt_mul_of_pos_right ?_ (h3 _))) h5
      exact inv_strictAnti₀ hA0 (by linarith)
    have h8 : inviscidStructureFn M (Pi.single a 1) p (m - n) (by omega) < ENNReal.ofReal (2 * A * (3 : ℝ) ^ ((ξ p + θ) * (m - n : ℤ))) := by
      refine lt_of_le_of_lt h6 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (mul_lt_mul_of_pos_right ?_ (h3 _)))
      linarith
    exact (ht.eventually_const_le h7).and (ht.eventually_le_const h8)

end ScalarMultifractal.Levels.OneParent
