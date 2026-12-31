module

public import AnomalousScaling.Exports.RobustMaxRoot
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Order.CompletePartialOrder
public import QuenchedIntermittency.Frozen.Defs.Moments_cubeOscAvg
public import QuenchedIntermittency.Frozen.Defs.Moments_windowCellAvg
import QuenchedIntermittency.Moments.Window.Max.Window
import QuenchedIntermittency.Moments.Window.Spatial.WindowMoment
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Quenched.Cells

/-! # Proof of `window_moments_le`

Source: *Quenched intermittency*, `sections/03-moments.tex:69-81, sections/03-moments.tex:90-94`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra
open AnomalousScaling.Weighted IntermittentField QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency.Provider

/-- Proposition 5.4, both window estimates with a common constant, including the product
estimate for one or two separated windows. -/
theorem window_moments_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C Cδ cw : ℝ, 1 ≤ C ∧ 1 ≤ Cδ ∧ cw ∈ Set.Ioc 0 1 ∧
    ∀ Cmol ≥ (0 : ℝ), ∃ γflat ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ cflat ∈ Set.Ioc 0 cw, ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ cflat γflat →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, vecNorm e' = 1 →
    ∀ (l : ℤ) (hl : n + 2 ≤ l),
      (∀ w : Window d, w.rot = 1 → w.scale = l →
        ∀ lbar : ℤ, l ≤ lbar → ∀ e'' : Vec d, vecNorm e'' = 1 →
          (∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e'' p lbar w ω ∂M.P.toMeasure) ≤
            ENNReal.ofReal (C ^ p) * structureFn M e' p l n hl) ∧
      (∀ jd : ℕ, IsLeast {j : ℕ | 4 ≤ j ∧
          1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ j / 2} jd →
        ∀ m : ℤ, l ≤ m → ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
        ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
          ∀ hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l,
          (∀ a, (∃ k : Fin d → ℤ, x a = latticePt l k) ∧
            ∀ k : Fin d → ℤ, ‖(w a).centre - x a‖ ≤ ‖(w a).centre - latticePt l k‖) →
          Pairwise (fun a b ↦ (3 : ℝ) ^ (l + jd + 5) < ‖(w a).centre - (w b).centre‖) →
          ∀ hcl : ∀ a, closure (cube (x a) (l + jd + 4)) ⊆ cube 0 m,
          ∀ hI : ∀ a, cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m,
          ∀ ξ : Vec d, vecNorm ξ = 1 →
            (∫⁻ ω, ∏ a, windowCellAvg M n m p (w a) (hl.trans_eq (hw a).2.symm) (hI a) ξ ω
              ∂M.P.toMeasure) ≤
              ENNReal.ofReal (C ^ p) * structureFn M e' p l n hl ^ r *
                ∑ b, (∫⁻ ω, cubeOscAvg M (l + jd) m (x b) ξ (subset_closure.trans (hcl b)) ω ^
                  (10 / 7 * ((r : ℝ) * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  let S : Set ℕ := {j : ℕ | 4 ≤ j ∧ 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ j / 2}
  have hne : S.Nonempty := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * (1 + (rhoC d + 4) * Real.sqrt d))
      (by norm_num : (1 : ℝ) < 3)
    refine ⟨j + 4, le_add_self, ?_⟩
    have : (3 : ℝ) ^ j ≤ 3 ^ (j + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hleast : IsLeast S (sInf S) := ⟨Nat.sInf_mem hne, fun j hj ↦ Nat.sInf_le hj⟩
  obtain ⟨Cδa, hCδa, Ha⟩ := qiwinA_window_max d hd cstar ⟨hcstar.1, hcstar.2⟩ κ ⟨hκ.1, hκ.2⟩
  obtain ⟨Cδb, hCδb, Hb⟩ := qiwinB2_multi d hd hcstar hκ hleast.1.2
  obtain ⟨c₀a, Ca, hc0a, hc0a1, hCa, Ha⟩ := Ha (max Cδa Cδb) (le_max_left _ _)
  obtain ⟨Cb, hCb, c₀b, hc0b, Hb⟩ := Hb (max Cδa Cδb) (le_max_right _ _)
  have hCa0 : 0 ≤ Ca * Real.sqrt d := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  refine ⟨max (Ca * Real.sqrt d) Cb, max Cδa Cδb, min c₀a c₀b, hCb.trans (le_max_right _ _),
    hCδa.trans (le_max_left _ _), ⟨lt_min hc0a hc0b.1, (min_le_left _ _).trans hc0a1⟩,
    fun Cmol hCmol ↦ ?_⟩
  obtain ⟨γa, hγa, hγa', Ha⟩ := Ha c₀a hc0a le_rfl Cmol hCmol
  obtain ⟨γb, ⟨hγb, -⟩, Hb⟩ := Hb c₀b ⟨hc0b.1, le_rfl⟩ Cmol hCmol
  refine ⟨min γa γb, ⟨lt_min hγa hγb, (min_le_left _ _).trans hγa'⟩, ?_⟩
  intro cflat hcflat γ p hγp M hM hR n hn e' he l hl
  obtain ⟨hγ0, hγle, hp2, hpc⟩ := hγp
  dsimp only at hγ0 hγle hp2 hpc
  have hh0 : (0 : ℝ) ≤ γ * (blockLength κ γ : ℝ) := mul_nonneg hγ0.le (by
    exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _)))
  have hpow := Real.rpow_nonneg hh0 (-(1 / 2 : ℝ))
  have hpc' : ∀ c', min c₀a c₀b ≤ c' → p ≤ c' * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    fun c' hc' ↦ hpc.trans (mul_le_mul_of_nonneg_right (hcflat.2.trans hc') hpow)
  have hp0 : 0 ≤ p := by linarith
  refine ⟨?_, ?_⟩
  · intro w _ hscale lbar hlbar e'' he''
    subst hscale
    have h1 := Ha γ hγ0 (hγle.trans (min_le_left _ _)) M hM hR p hp2 (hpc' c₀a (min_le_left _ _))
      n hn e'' he'' w hl lbar hlbar
    obtain ⟨-, -, -, hY''⟩ := columns_signedPerm_moment_bounds hd ⟨hcstar.1, hcstar.2⟩ M hM hR hl hp2 e'' he''
    obtain ⟨-, -, hY', -⟩ := columns_signedPerm_moment_bounds hd ⟨hcstar.1, hcstar.2⟩ M hM hR hl hp2 e' he
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hcancel : ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd0,
        show p / 2 + -p / 2 = (0 : ℝ) by ring, Real.rpow_zero, ENNReal.ofReal_one]
    have hZ := mul_le_mul' (le_refl (ENNReal.ofReal ((d : ℝ) ^ (p / 2)))) hY'
    rw [← mul_assoc, hcancel, one_mul] at hZ
    refine h1.trans ?_
    calc ENNReal.ofReal (Ca ^ p) * structureFn M e'' p w.scale n hl
        ≤ ENNReal.ofReal (Ca ^ p) * (ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * structureFn M e' p w.scale n hl) :=
          mul_le_mul' le_rfl (hY''.trans hZ)
      _ = ENNReal.ofReal ((Ca * Real.sqrt d) ^ p) * structureFn M e' p w.scale n hl := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by linarith)
            (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hd0.le]
          ring_nf
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow hCa0 (le_max_left _ _) hp0)) le_rfl
  · intro jd hjd m hlm r hr1 hr2 w x hw hx hsep hcl _ ξ hξ
    have hjdeq : jd = sInf S := hjd.unique hleast
    subst hjdeq
    have hx' : ∀ a, ‖(w a).centre - x a‖ ≤ (3 : ℝ) ^ l / 2 := by
      intro a
      obtain ⟨k, hk⟩ := IntermittentField.quenched_round (w a).centre l
      exact ((hx a).2 k).trans hk
    have hr : (γ, p) ∈ admissibleRange κ c₀b γb :=
      ⟨hγ0, hγle.trans (min_le_right _ _), hp2, hpc' c₀b (min_le_right _ _)⟩
    refine (Hb hr M hM hR hM.2.2 n hn e' he m l hl hlm r (by omega) hr2 w x hw hx' hsep hcl ξ hξ).trans ?_
    gcongr
    exact le_max_right _ _

end QuenchedIntermittency.Provider
