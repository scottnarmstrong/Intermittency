module

public import AnomalousScaling.Interfaces.WeightedMoments
import AnomalousScaling.Weighted.Split.CountMoment

/-! # Pure-factor moments at the root of a residue window -/

public section

open MeasureTheory Algsuperdiff.Section3
open AnomalousScaling.Interfaces AnomalousScaling.Root AnomalousScaling.Root.Algebra

open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The pure-factor moment bound of AZ Theorem 8.2(d) from order one. -/
theorem weightedMomentsD_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  -- (Q1)
  ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  -- (Q2)
  ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
  -- (Q3), (Q4)
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  -- (Q5)
  ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
  -- the statement in the range
  ∃ c₀ : ℝ, c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p →
    p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
  ∀ V : Window d, V.scale = residueScale n (blockLength κ M.gamma) r b →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
    ∀ ι : PureIndex RootAtom, ι.factors.length ≤ D → ι.rate ≤ aStar →
      eLpNorm (ι.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
          (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs))
        (ENNReal.ofReal (4 * p)) (completedLaw M) ≤
        ι.profile CX (radiusProfile Ct p M.gamma rs) := by
  intro d hd₀ hd cstar κ hcstar hκ
  refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
  intro cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨0, ?_⟩
  intro Estar N D hEstar hN hN₄ hD
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, hmom⟩ :=
    exists_eLpNorm_pureFactor_le_profile_of_one_le d hd hcstar.1 hκ.1 hs₀
      ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩ hδcnt (zero_le_one.trans hCX) D aStar
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩⟩
  intro c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hγ hγle hp hpc M hM hrot n r b hb V hV h rs T cV hT hroot i hi ha
  have hm := hmom hc.2 ⟨hγ, hγle, hp, hpc⟩ M hM hrot hcT.1 hCt h T V hroot.1 i hi ha
  rwa [← hM.1] at hm

/-- The order-two range of clause (d). -/
theorem weightedMomentsD : WeightedMomentsDStmt := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨cb, hcb, H⟩ := weightedMomentsD_of_one_le d hd cstar κ hcstar hκ
  refine ⟨cb, hcb, fun cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀ ↦ ?_⟩
  obtain ⟨E₀, H⟩ := H cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨E₀, fun Estar N D hEstar hN hN₄ hD ↦ ?_⟩
  obtain ⟨Cfr, hCfr, H⟩ := H Estar N D hEstar hN hN₄ hD
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H Ct hCt
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  exact ⟨γ₀, hγ₀, fun γ p hr ↦ H γ p hr.1 hr.2.1 (one_le_two.trans hr.2.2.1) hr.2.2.2⟩

end AnomalousScaling.Weighted
