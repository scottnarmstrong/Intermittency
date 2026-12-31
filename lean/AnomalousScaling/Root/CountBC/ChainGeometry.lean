module

public import AnomalousScaling.Root.CountBC.Locality
public import AnomalousScaling.Root.ChainCount.LastBand
import AnomalousScaling.Root.CountA.Regions
import Mathlib.Tactic.Linarith

/-!
# Geometry of the terminal root

The scale and outside σ-algebra comparisons in sections/07-root.tex:435,443,454–456.
-/

public section

open MeasureTheory Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Root

/-- All edge children are at most the initial span above the terminal
root, and their outside σ-algebras are contained in the terminal one. -/
theorem count_chain_geometry {d : ℕ} (M : ABKModel d) {h Nstar b : ℕ} {T : Finset ℤ}
    (V : ℕ → Window d) (hh : 2 ≤ h) (hhρ : rhoC d + 3 ≤ (3 : ℝ) ^ h)
    (hchain : IsWindowChain h Nstar T b (fun k ↦ (V k).scale) (fun k ↦ (V k).centre))
    (hrot : ∀ k < b, (V k).rot = (V (k + 1)).rot) :
    b ≤ Nstar ∧ IsRoot h Nstar (V b) (V (b - 1)).scale T ∧
      ∀ k < b, (V b).rot = (V (k + 1)).rot ∧ (V b).scale ≤ (V (k + 1)).scale ∧
        (V (k + 1)).scale - (V b).scale ≤ (Nstar : ℤ) * h ∧
        (V (k + 1)).scale + 2 ≤ (V k).scale ∧
        outsideSigma M (V (k + 1)) ≤ outsideSigma M (V b) := by
  obtain ⟨hb, hT, hTV, hgap, hspan, _, hy⟩ := hchain
  have hg k (hk : k < b) : (h : ℤ) ≤ (V k).scale - (V (k + 1)).scale := hgap ⟨k, hk⟩
  have hdiff : ∀ j ≤ b, ∀ k ≤ j, ((j - k : ℕ) : ℤ) * h ≤ (V k).scale - (V j).scale := by
    intro j hj k hk
    induction j with
    | zero =>
      have : k = 0 := by omega
      subst k
      simp
    | succ j ih =>
      by_cases hkj : k ≤ j
      · have he : j + 1 - k = (j - k) + 1 := by omega
        rw [he, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have hprev := ih (by omega) hkj
        have hgap := hg j (by omega)
        omega
      · have : k = j + 1 := by omega
        subst k
        simp
  have hscale j (hj : j ≤ b) k (hk : k ≤ j) : (V j).scale ≤ (V k).scale :=
    sub_nonneg.mp ((by positivity : 0 ≤ ((j - k : ℕ) : ℤ) * h).trans (hdiff j hj k hk))
  have hbN : b ≤ Nstar := by
    have H := hdiff b le_rfl 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at H
    exact_mod_cast (mul_le_mul_iff_left₀ (show (0 : ℤ) < h by omega)).mp (H.trans hspan)
  have hcV : (V b).scale ≤ (V (b - 1)).scale := hscale b le_rfl _ (Nat.sub_le ..)
  refine ⟨hbN, ⟨hcV, ?_, hTV (Fin.last b), hT⟩, ?_⟩
  · have H := hscale (b - 1) (Nat.sub_le ..) 0 (Nat.zero_le _)
    change (V 0).scale - (V b).scale ≤ (Nstar : ℤ) * h at hspan
    omega
  · have hstep k (hk : k < b) :
        outsideSigma M (V k) ≤ outsideSigma M (V (k + 1)) := by
      have hlarge : rhoC d + 3 ≤ (3 : ℝ) ^ ((V k).scale - (V (k + 1)).scale) := hhρ.trans (by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) (hg k hk))
      have hgeo := (Window.countA_child_nbhd_subset (hrot k hk)
        (by have := hg k hk; omega) (hy ⟨k, hk⟩) hlarge).2
      have hrho : 1 ≤ rho2 d := by
        unfold rho2
        have hz : (0 : ℝ) ≤ 3 ^ cG d := by positivity
        linarith only [hz]
      exact outsideSigma_le_of_nbhd_subset M (hscale _ (by omega) k (by omega))
        (((V (k + 1)).nbhd_mono (by unfold rhoC; linarith)).trans
          (hgeo.trans ((V k).nbhd_mono hrho)))
    have hmono : ∀ j ≤ b, ∀ k ≤ j, (V j).rot = (V k).rot ∧
        outsideSigma M (V k) ≤ outsideSigma M (V j) := by
      intro j hj k hk
      induction j with
      | zero =>
        have : k = 0 := by omega
        subst k
        exact ⟨rfl, le_rfl⟩
      | succ j ih =>
        by_cases hkj : k ≤ j
        · obtain ⟨hrot', hsigma⟩ := ih (by omega) hkj
          exact ⟨(hrot j (by omega)).symm.trans hrot', hsigma.trans (hstep j (by omega))⟩
        · have : k = j + 1 := by omega
          subst k
          exact ⟨rfl, le_rfl⟩
    intro k hk
    obtain ⟨hrot', hsigma⟩ := hmono b le_rfl (k + 1) (by omega)
    have hsum : (V (k + 1)).scale - (V b).scale ≤ (Nstar : ℤ) * h :=
      (sub_le_sub_right (hscale (k + 1) (by omega) 0 (by omega)) _).trans hspan
    exact ⟨hrot', hscale b le_rfl _ (by omega), hsum, by have := hg k hk; omega, hsigma⟩

end AnomalousScaling.Root
