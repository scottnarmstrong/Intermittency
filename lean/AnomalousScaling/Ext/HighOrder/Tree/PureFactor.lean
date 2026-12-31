module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Weighted.Split.CountMoment

/-!
# Pure factors at high orders

The moment bound for the pure factors (`sections/08-weighted.tex:485–489`) at the orders `p` with
`√(pγ) ≤ γ ^ β`, from its form with explicit budgets.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The pure-factor moment bound at the orders with `√(pγ) ≤ γ ^ β`. -/
theorem exists_eLpNorm_pureFactor_le_profile_of_rarePower (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar κ s₀ β : ℝ} (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hβ : 0 < β)
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {ε₀ δcnt CX : ℝ} (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hCX : 0 ≤ CX) (D aStar : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT Ct : ℝ}, 0 < cT → Cfr ≤ Ct →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (T : Finset ℤ) (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
        let rs := rStar cT cstar γ h
        eLpNorm (i.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw)
          (rootError M.nu M.gamma (sigmaBar M) w cw s₀ rs))
          (ENNReal.ofReal (4 * p)) (completedLaw M) ≤ i.profile CX (radiusProfile Ct p γ rs) := by
  obtain ⟨Cfr, Cmom, η, γa, hCfr, hCmom, hη, hγa, H⟩ :=
    exists_eLpNorm_pureFactor_le_profile_of_budgets d hd hcstar hs₀ hε₀ hδ hCX D
  let K : ℝ := ((aStar : ℝ) * CX + 1) * (((D : ℝ) + 1) * 4)
  let L : ℝ := 3 * (((D : ℝ) + 1) * 4) * Cmom
  have hK : 0 < K := by positivity
  have hL : 0 < L := by positivity
  obtain ⟨γb, hγb, hbudget⟩ :=
    exists_rarePower_budget_threshold hκ hβ (lt_min (div_pos hη hK) (inv_pos.2 hL))
  refine ⟨Cfr, min γa γb, hCfr, ⟨lt_min hγa.1 hγb.1, (min_le_left ..).trans hγa.2⟩, ?_⟩
  intro γ p hγ hp hpow M hM hrot cT Ct hcT hCt h hh T w cw hw i hi ha
  have hγ₀ : 0 < γ := hγ.1
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hb := (hbudget ⟨hγ₀, hγ.2.trans (min_le_right ..)⟩ hp₀.le hpow hh).1
  refine H ⟨hγ₀, hγ.2.trans (min_le_left ..)⟩ hp M hM hrot hcT hCt h T w hw i hi ?_ ?_
  · calc
      _ ≤ ((aStar : ℝ) * CX + 1) * (((D : ℝ) + 1) * (4 * p)) * γ := by
        gcongr
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ha) hCX).trans
          (le_add_of_nonneg_right zero_le_one)
      _ = K * (p * γ) := by dsimp only [K]; ring
      _ ≤ η := (le_div_iff₀' hK).1 (hb.trans (min_le_left ..))
  · calc
      _ ≤ (3 * (((D : ℝ) + 1) * (4 * p))) * (Cmom * γ) := by gcongr
      _ = L * (p * γ) := by dsimp only [L]; ring
      _ ≤ 1 := (mul_le_mul_of_nonneg_left (hb.trans (min_le_right ..)) hL.le).trans_eq
        (mul_inv_cancel₀ hL.ne')

end AnomalousScaling.Weighted
