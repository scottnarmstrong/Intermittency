module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.tau
public import IntermittentField.Frozen.Defs.structureFn
import QuenchedIntermittency.Moments.Scales.Residue.Main
import QuenchedIntermittency.Moments.Scales.Near.Main

/-! # Proof of `structureFn_scale_comparison`

Source: *Quenched intermittency*, `sections/03-moments.tex:110-132`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Provider

/-- Lemma 5.5, with a single constant for the residue estimate, comparison within one block,
and almost monotonicity between ordered scales. -/
theorem structureFn_scale_comparison (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C cw : ℝ, 1 ≤ C ∧ cw ∈ Set.Ioc 0 1 ∧
    ∀ Cmol ≥ (0 : ℝ), ∃ γflat ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ cflat ∈ Set.Ioc 0 cw, ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ cflat γflat →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, vecNorm e' = 1 →
      let h := blockLength κ γ
      (∀ r : ℕ, (r : ℤ) < h → ∀ b₁ b : ℕ, b₁ ≤ b →
        let m₁ := residueScale n h r b₁
        let m := residueScale n h r b
        ∀ (hm₁ : n + 2 ≤ m₁) (hm : n + 2 ≤ m),
          0 < structureFn M e' p m₁ n hm₁ ∧ structureFn M e' p m₁ n hm₁ < ⊤ ∧
          0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
          |Real.log ((structureFn M e' p m n hm).toReal / (structureFn M e' p m₁ n hm₁).toReal) -
              growthExponent d p * tau M.nu γ cstar m₁ (m - m₁).toNat| ≤
            C * p * Real.sqrt γ + C * ((b : ℝ) - b₁) * p ^ 2 * γ) ∧
      (∀ s s' : ℤ, ∀ (hs : n + 2 ≤ s) (hs' : n + 2 ≤ s'), |s - s'| ≤ h →
        ENNReal.ofReal (C ^ (-p)) * structureFn M e' p s' n hs' ≤ structureFn M e' p s n hs ∧
        structureFn M e' p s n hs ≤ ENNReal.ofReal (C ^ p) * structureFn M e' p s' n hs') ∧
      (∀ s₁ s₂ : ℤ, ∀ (h₁ : n + 2 ≤ s₁) (h₂ : s₁ ≤ s₂),
        structureFn M e' p s₁ n h₁ ≤
          2 * ENNReal.ofReal (C ^ p) * structureFn M e' p s₂ n (h₁.trans h₂)) := by
  obtain ⟨c1, C1, hc1, -, hC1, H1⟩ := Moments.qiscaleA_residue d hd cstar ⟨hcstar.1, hcstar.2⟩ κ ⟨hκ.1, hκ.2⟩
  obtain ⟨c2, C2, hc2, -, hC2, H2⟩ := Moments.qiscaleB_near d hd hcstar hκ
  obtain ⟨c3, C3, hc3, hc3', hC3, H3⟩ := Moments.qiscaleB_monotone d hd hcstar hκ
  refine ⟨max C1 (max C2 C3), min c1 (min c2 c3), hC1.trans (le_max_left _ _),
    ⟨lt_min hc1 (lt_min hc2 hc3), (min_le_right _ _).trans ((min_le_right _ _).trans hc3')⟩,
    fun Cmol hCmol ↦ ?_⟩
  obtain ⟨γ1, hγ1, hγ1', H1⟩ := H1 Cmol hCmol
  obtain ⟨γ2, ⟨hγ2, -⟩, H2⟩ := H2 Cmol hCmol
  obtain ⟨γ3, ⟨hγ3, -⟩, H3⟩ := H3 Cmol hCmol
  refine ⟨min γ1 (min γ2 γ3), ⟨lt_min hγ1 (lt_min hγ2 hγ3), (min_le_left _ _).trans hγ1'⟩, ?_⟩
  intro cflat hcflat γ p hγp M hM hR n hn e' he
  obtain ⟨hγ0, hγle, hp2, hpc⟩ := hγp
  dsimp only at hγ0 hγle hp2 hpc
  have hh0 : (0 : ℝ) ≤ γ * (blockLength κ γ : ℝ) := mul_nonneg hγ0.le (by
    exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _)))
  have hpow := Real.rpow_nonneg hh0 (-(1 / 2 : ℝ))
  have hpc' : ∀ c', min c1 (min c2 c3) ≤ c' → p ≤ c' * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    fun c' hc' ↦ hpc.trans (mul_le_mul_of_nonneg_right (hcflat.2.trans hc') hpow)
  have hC1C : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have hC2C : C2 ≤ max C1 (max C2 C3) := (le_max_left _ _).trans (le_max_right _ _)
  have hC3C : C3 ≤ max C1 (max C2 C3) := (le_max_right _ _).trans (le_max_right _ _)
  have hp0 : 0 ≤ p := by linarith
  have hPR := hM.2.2
  have hr2 : (γ, p) ∈ admissibleRange κ c2 γ2 :=
    ⟨hγ0, hγle.trans ((min_le_right _ _).trans (min_le_left _ _)), hp2,
      hpc' c2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hr3 : (γ, p) ∈ admissibleRange κ c3 γ3 :=
    ⟨hγ0, hγle.trans ((min_le_right _ _).trans (min_le_right _ _)), hp2,
      hpc' c3 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr b₁ b hb m₁ m hm₁ hm
    obtain ⟨h1, h2, h3, h4, h5⟩ := H1 γ hγ0 (hγle.trans (min_le_left _ _)) M hM hR p hp2
      (hpc' c1 (min_le_left _ _)) n hn e' he r hr b₁ b hb m₁ m hm₁ hm rfl rfl
    refine ⟨h1, h2, h3, h4, h5.trans ?_⟩
    have hbb : (0 : ℝ) ≤ (b : ℝ) - b₁ := by
      have : (b₁ : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    gcongr
  · intro s s' hs hs' hss
    obtain ⟨h1, h2⟩ := H2 hr2 M hM hR hPR n hn e' he s s' hs hs' hss
    refine ⟨le_trans ?_ h1, h2.trans ?_⟩
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (by linarith) hC2C (neg_nonpos.2 hp0))) _
    · gcongr
  · intro s₁ s₂ h₁ h₂
    refine (H3 hr3 M hM hR hPR n hn e' he s₁ s₂ h₁ h₂).trans ?_
    gcongr

end QuenchedIntermittency.Provider
