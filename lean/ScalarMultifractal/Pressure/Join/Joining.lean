module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Ext.Join.Main
import IntermittentField.Ext.Max.Condition
import ScalarMultifractal.Growth.Short.Main
import ScalarMultifractal.Oscillation.Recursion.Joining

/-!
# The joining inequality for the inviscid structure functions, from the order one

Step 1 of the proof of Theorem 3.6(a) of *The multifractal structure* (`sections/06-pressure.tex:130`). *The
intermittent field*'s binary joining is used with its three inputs: the conditional bound (11.17), the short growth of
Lemma 6.4(a), and the window oscillation from Proposition 6.5(a).
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Pressure.Join

/-- **The joining inequality.** `𝒮⁰_p(N₁ + N₂) ≤ C_γ (N₁ + N₂ + 3)^{C_γ} 𝒮⁰_p(N₁) 𝒮⁰_p(N₂)` for all orders
`p ∈ [1, P₁]`, all depths `N₁, N₂ ≥ 2` and every unit vector. `γ₀` depends on the data and `P₁`, and `C_γ` also on
`γ`. -/
theorem exists_inviscidStructureFn_joining (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (P₁ : ℝ) (hP₁ : 1 ≤ P₁) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ Cγ : ℝ, 0 < Cγ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p ∈ Set.Icc 1 P₁, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
          inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
            ENNReal.ofReal (Cγ * ((N₁ + N₂ : ℝ) + 3) ^ Cγ) * inviscidStructureFn M e' p N₁ h₁ *
              inviscidStructureFn M e' p N₂ h₂ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨csg, hcsg, jd, -, Cδ, -, HM⟩ := exmax_cond_of_one_le d hd hcstar hκ
  obtain ⟨γ₁, hγ₁, HM⟩ := HM Cδ le_rfl P₁
  obtain ⟨γ₂, Cg, hγ₂, -, HG⟩ := Growth.exists_inviscidStructureFn_short_growth d hd cstar hcstar κ hκ 1 P₁ le_rfl hP₁
  obtain ⟨γ₃, hγ₃, HO⟩ := Oscillation.Recursion.exists_window_oscillation_le d hd cstar hcstar P₁ hP₁
  obtain ⟨γ₄, hγ₄, HJ⟩ := inviscidStructureFn_joining_of_cond_growth_oscillation d hd cstar hcstar κ hκ.1 1 P₁ le_rfl
    hP₁ csg hcsg.1 jd (jd + 6) (by omega) Cδ
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁.1 hγ₂) (lt_min hγ₃ hγ₄), fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hle
  obtain ⟨Cpg, hCpg, HM⟩ := HM γ hγ h₁
  obtain ⟨hξ, Cp, hCp, HG⟩ := HG γ hγ h₂
  obtain ⟨Co, q, hCo, hq, HO⟩ := HO γ hγ h₃ jd
  obtain ⟨Cγ, hCγ, H⟩ := HJ γ hγ h₄ Cg Cp Cpg Co q hCp hCpg hCo hq HM
    (fun p hp hpP ↦ ⟨hξ p ⟨hp, hpP⟩, fun M hM hrot ↦ HG M hM hrot p ⟨hp, hpP⟩⟩) HO
  exact ⟨Cγ, hCγ, fun M hM hrot p hp ↦ H p hp.1 hp.2 M hM hrot⟩

end ScalarMultifractal.Pressure.Join
