module

public import AnomalousScaling.Ext.Increment.Recurrence.WindowObservable
public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Ext.Increment.Recurrence.BaseMoment
import AnomalousScaling.Ext.Increment.Recurrence.Semicontinuity

/-!
# The increment observable satisfies the hypotheses of the tree lemmas

AZ, proof of Lemma 14.17 (`sections/14-increments.tex:230`): `𝒞'` is an observable of the windows
(Definition 14.1(c)) and has the base moments of Lemma `l.inc.tree`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

/-- `𝒞'` is an observable of the windows, at the cell scale `n` and the order `p`, for the children
of every step `h`. -/
theorem isWindowObservable_increment {d : ℕ} [NeZero d] (hd : 2 ≤ d) {n : ℤ} {h : ℕ}
    (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : vecNorm e' = 1) {p : ℝ} (hp : 1 ≤ p) :
    Weighted.IsWindowObservable n h p (incrementObservable n ϑ r e' p) where
  congr_add_const hV _ _ hv k h := incrementObservable_congr_add_const hV hr he' hv k h
  smul _ u _ _ hc := incrementObservable_const_mul (zero_le_one.trans hp) u hc
  add_le hV _ _ hu hv := incrementObservable_add_le hV hr he' hp hu hv
  tiling hw u _ := incrementObservable_eq_average_children ϑ r e' p hw u
  pullback _ u _ := incrementObservable_pullback u
  lsc hV _ hν _ _ ha hb hac hbc has hbs hab ξ _ hc :=
    incrementObservable_affine_lsc hd ϑ hr he' (zero_le_one.trans hp) hV hν ha hb hac hbc has hbs
      hab ξ hc

/-- The base moments of `𝒞'`. The constant does not depend on the shift, the separation and the
direction. -/
theorem exists_increment_observableBase (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cb ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ κ : ℝ, 2 / 3 < κ →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ c →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ p : ℝ, 1 ≤ p → p ≤ c / (γ * (h : ℝ) ^ 3) →
      ∀ cT : ℝ, 0 < cT → cT ≤ 1 →
      ∀ (n : ℤ) (ϑ : cube (0 : Vec d) 0) (r : ℝ),
      (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1) → ∀ e' : Vec d, vecNorm e' = 1 →
      Weighted.ObservableBase M (incrementObservable n ϑ r e' p) n h p
        (Weighted.thetaOne cT cstar γ h) Cb := by
  obtain ⟨Cb, hCb, c, hc, H⟩ := exists_increment_base_majorant d hd cstar hcstar
  refine ⟨Cb, hCb, c, hc, ?_⟩
  intro κ hκ γ M hM hrot hγ h hh p hp hpc cT hcT hcT1 n ϑ r hr e' he' top w hn htop hgap
  obtain ⟨F, hF, hle, hcond⟩ := H κ hκ γ M hM hrot hγ h hh p hp hpc 1 le_rfl cT hcT hcT1 n ϑ r hr
    e' he' top w hn htop hgap
  refine ⟨F, hF, hle.mono fun ω hω ↦ ?_, ?_⟩
  · exact Finset.sup_le fun l hl ↦ iSup₂_le fun u g ↦ iSup₂_le fun hu hs ↦ hω l hl u g hu hs
  · rw [hM.1]
    exact hcond

end AnomalousScaling
