module

public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Moments.Normalization
import AnomalousScaling.Weighted.Basic.Means

/-! # Weighted moments of the cell matrices -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Interfaces AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- Theorem t.wt.moments(c), by pointwise domination and the identity for the cell mean. -/
theorem t_wt_moments_c_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
  ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (K : ℝ), K ∈ Set.Icc 1 2 →
    AlmostMonotone M n e e' p κ r K b →
  ∀ (V : Window d) (z : Fin d → ℤ) (hl : n + 2 ≤ V.scale),
    V.scale = residueScale n (blockLength κ M.gamma) r b → (V.rot : Mat d) = 1 →
    V.centre = (3 : ℝ) ^ n • (fun i ↦ (z i : ℝ)) →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let Q := fun ω ↦ ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω)
    (0 < ∫⁻ ω, Q ω ∂M.P.toMeasure ∧
      ∫⁻ ω, Q ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p * normalization e' p) * structureFunction M n e e' p V.scale) ∧
    (∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
      ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
        (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
        (∀ α, (E.index α).Admissible D aStar) →
        ∫⁻ ω, Y ω ^ p * Q ω ∂completedLaw M ≤
          (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p M.gamma rs)
              (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))) ^ p *
            ∫⁻ ω, Q ω ∂M.P.toMeasure) ∧
    ∫⁻ ω, Q ω ∂M.P.toMeasure = structureFunction M n e e' p V.scale := by
  intro d hd₀ hd cstar κ hcstar hκ
  obtain ⟨Cδ₀, cb, -, hcb, hB⟩ := t_wt_moments_b_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨H, hH, hHaar⟩ := exists_normalization_bounds d
  refine ⟨cb, hcb, ?_⟩
  intro cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀
  obtain ⟨E₀, hB⟩ := hB Cδ₀ le_rfl cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨E₀, ?_⟩
  intro Estar N D hE hN hN₄ hD
  obtain ⟨Cfr, hCfr, hB⟩ := hB Estar N D hE hN hN₄ hD
  refine ⟨Cfr, hCfr, ?_⟩
  intro Ct hCt
  obtain ⟨C, c₀, hC, hc₀, hB⟩ := hB Ct hCt
  let A := (d : ℝ) * chiConstant d
  let L := max H (A * C * C)
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg d)
    (add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hC₀ := zero_le_one.trans hC
  refine ⟨L, c₀, hH.trans (le_max_left ..), hc₀, ?_⟩
  intro c hc
  obtain ⟨γ₀, hγ₀, hB⟩ := hB c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b K hK hmon V z hl hV hrot hz h rs Q
  let P := structureFunction M n e e' p V.scale
  let S := fun ω ↦ maximalObservable (sigmaBar M) Cδ₀ n e' p V (coeffField M.nu V.scale ω)
  let ES := ∫⁻ ω, S ω ∂M.P.toMeasure
  have hp₁ := hr.2.2.1
  have hp₀ := zero_le_one.trans hp₁
  have hQ : (∫⁻ ω, Q ω ∂M.P.toMeasure) = P :=
    lintegral_windowCellMatrixMoment_of_pos hd hcstar ⟨hr.1, hr.2.1.trans hγ₀.2⟩
      M hM hR hl z he he' (zero_lt_one.trans_le hp₁)
  have hQP : 0 < P := by
    dsimp only [P]
    rw [hV]
    exact (hmon b b le_rfl le_rfl).1
  have hprod := (hHaar he' hp₁).1
  have hnorm₀ : 0 ≤ normalization e' p :=
    (pos_of_mul_pos_right (zero_lt_one.trans_le hprod)
      (Real.rpow_nonneg (zero_le_one.trans hH) p)).le
  have hH' : 1 ≤ L ^ p * normalization e' p :=
    hprod.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (zero_le_one.trans hH) (le_max_left ..) hp₀) hnorm₀)
  refine ⟨⟨hQ.symm ▸ hQP, ?_⟩, ?_, hQ⟩
  · rw [hQ]
    exact (one_mul P).ge.trans (mul_le_mul' (ENNReal.one_le_ofReal.mpr hH') le_rfl)
  obtain ⟨⟨-, hS⟩, hweighted⟩ := hB γ p hr M hM hR n e e' he he' r b K hK hmon V hV
  change ES ≤ _ at hS
  have hES : ES ≤ ENNReal.ofReal C ^ p * P := by
    rw [ENNReal.ofReal_rpow_of_nonneg hC₀ hp₀]
    exact hS.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
      (Real.rpow_nonneg hC₀ _) (hHaar he' hp₁).2)) le_rfl)
  intro T cV hT hRootV ι hι Y E hE
  let F := E.norm CX (radiusProfile Ct p M.gamma rs) (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))
  have hpoint (ω : ℤ → ShellField d) : Q ω ≤ ENNReal.ofReal (A ^ p) * S ω :=
    ofReal_windowCellMatrixMoment_le M.nu_pos (sigmaBar M) Cδ₀ hl (Subtype.ext hrot) hz e' hp₁ ω
  have hY := hweighted T cV hT hRootV ι Y E hE
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (A ^ p) * (Y ω ^ p * S ω) ∂completedLaw M := by
      refine lintegral_mono fun ω ↦ (mul_le_mul' le_rfl (hpoint ω)).trans_eq ?_
      ac_rfl
    _ ≤ ENNReal.ofReal (A ^ p) * ((ENNReal.ofReal C * F) ^ p * ES) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl hY
    _ ≤ ENNReal.ofReal (A ^ p) * ((ENNReal.ofReal C * F) ^ p * (ENNReal.ofReal C ^ p * P)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hES)
    _ = (ENNReal.ofReal (A * C * C) * F) ^ p * P := by
      rw [ENNReal.ofReal_mul (mul_nonneg hA hC₀), ENNReal.ofReal_mul hA]
      simp only [← mul_assoc, ← ENNReal.ofReal_rpow_of_nonneg hA hp₀,
        ← ENNReal.mul_rpow_of_nonneg _ _ hp₀]
      congr 2
      ac_rfl
    _ ≤ _ := by
      rw [hQ]
      exact mul_le_mul' (ENNReal.rpow_le_rpow
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) le_rfl) hp₀) le_rfl

/-- The order-two specialization of Theorem t.wt.moments(c). -/
theorem weightedMomentsC_of_if (hLeaf : wtLeafStmt) (hTree : wtTreeStmt) :
    WeightedMomentsCStmt := by
  have := And.intro hLeaf hTree
  intro d _ hd cstar κ hcstar hκ
  have H := t_wt_moments_c_of_one_le d hd cstar κ hcstar hκ
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Weighted
