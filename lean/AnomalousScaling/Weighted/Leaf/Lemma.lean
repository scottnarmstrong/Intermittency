module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Ext.Increment.Tree.LeafIntegration
import AnomalousScaling.Weighted.Leaf.Child
import AnomalousScaling.Weighted.Leaf.Sample
import AnomalousScaling.Weighted.Leaf.Tiling
import AnomalousScaling.Weighted.Basic.Means
import AnomalousScaling.Weighted.Defs.Measurability
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.RootCor.Corollary
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Field

/-!
# Robust means

AZ Lemma 8.15, `l.wt.leaf`, sections/08-weighted.tex:652–697.
The root moment bound uses the integration theorem for the tree, and the integration over the
children is `leaf_integrated_of_root`, which holds for general observables.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.Root.Algebra

/-- The integer threshold `N` in the proof of the leaf estimate at the orders with
`√(pγ) ≤ γ ^ β`: the exponent of the rare events is paid by `β N`. -/
theorem leaf_choose_threshold_rarePower {κ s₀ E β : ℝ} (hs₀ : 0 < s₀) (hβ : 0 < β) :
    ∃ N : ℕ, E + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 ∧
      E * κ / Real.log 3 + 20 < β * N ∧ E / Real.log 3 + 2 < (N : ℝ) / 4 := by
  have hp : 0 < s₀ * Real.log 3 := mul_pos hs₀ (Real.log_pos (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((E + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))
    (max ((E * κ / Real.log 3 + 20) / β) ((E / Real.log 3 + 2) * 4)))
  obtain ⟨h₁, h₂, h₃⟩ : _ ∧ _ ∧ _ := by simpa only [max_lt_iff] using hN
  exact ⟨N, by simpa only [mul_assoc] using (div_lt_iff₀ hp).1 h₁, (div_lt_iff₀' hβ).1 h₂,
    (lt_div_iff₀ (by norm_num)).2 h₃⟩

/-- AZ Lemma 8.15 (`l.wt.leaf`, `sections/08-weighted.tex:652–697`): the integer threshold `N`
used in the proof of `wtLeaf`, where it is passed to the root-expansion and bad-expansion bounds
(`exists_leaf_bad_expansion` and `wtRoot_of_rarePower`). For every `s₀ > 0` (and real `κ`, `E`)
there is a natural number `N` with the two inequalities `E + max 1 (20 log 3 / κ) < N s₀ log 3` and
`max (E κ / log 3 + 20) (E / log 3 + 2) < N / 4`:
`N` is large enough for the scale gain `N s₀ log 3` to beat `E` plus the margin
`max 1 (20 log 3 / κ)`, and for `N / 4` to beat both exponent thresholds. -/
theorem leaf_choose_threshold_power {κ s₀ E : ℝ} (hs₀ : 0 < s₀) :
    ∃ N : ℕ, E + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 ∧
      max (E * κ / Real.log 3 + 20) (E / Real.log 3 + 2) < (N : ℝ) / 4 := by
  obtain ⟨N, h₁, h₂, h₃⟩ := leaf_choose_threshold_rarePower (κ := κ) (E := E) hs₀
    (β := 1 / 4) (by norm_num)
  exact ⟨N, h₁, max_lt (by simpa only [one_div_mul_eq_div] using h₂) h₃⟩

/-- The robust mean at a scale is bounded by the structure function at
the preceding scale and half the earlier maximal robust mean, at the orders with `√(pγ) ≤ γ ^ β`. -/
theorem wtLeaf_of_rarePower :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {β : ℝ}, β ∈ Set.Ioc 0 (1 / 4) → ∀ cT ∈ Set.Ioc 0 cb,
  ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
  ∀ a : ℤ, 1 ≤ a →
    let θ₁ := thetaOne cT cstar γ h
    robustMean M M.nu γ θ₁ n e' p (residueScale n h r a) ^ (1 / p) ≤
      ENNReal.ofReal (chiConstant d * Csl) *
          structureFunction M n e e' p (residueScale n h r (a - 1)) ^ (1 / p) +
        2⁻¹ * robustMax M M.nu γ θ₁ n h r e' p (a - 2) ^ (1 / p) := by
  classical
  intro d _ hd cstar hcstar
  obtain ⟨Csl, Cex, cb, γG, Hmin, ε₀, δcnt, CX, Cdr, hCsl, hCex, hcb, hγG, hHmin, hε₀, hδcnt, hCX,
    hCdr, hchild⟩ := exists_leaf_child_bound d hd hcstar.1
  obtain ⟨Ctr, hCtr, cbR, hcbR, Cδ₀, hCδ₀, hroot⟩ := wtRoot_of_rarePower d hd hcstar
  refine ⟨Csl, hCsl, min cb cbR, ⟨lt_min hcb.1 hcbR.1, (min_le_left ..).trans hcb.2⟩, ?_⟩
  intro κ hκ β hβ
  obtain ⟨N, hNs, hNβ, hNcap⟩ := leaf_choose_threshold_rarePower (κ := κ) (s₀ := 1 / 65536)
    (E := splitRareExponent d CX 32) (by norm_num) hβ.1
  obtain ⟨CfrR, hCfrR, hroot⟩ := hroot hκ (s₀ := 1 / 65536) (by norm_num) hCX hδcnt hε₀ 1 32
    (4096 * N + 8) N le_rfl (by omega) le_rfl hNs hβ hNβ hNcap
  obtain ⟨Cδ, hCδ, Ct, hCt, γI, hγI, hleaf⟩ := leaf_integrated_of_root_of_rarePower d hd hcstar
    (Csl := Csl)    (Hmin := Hmin) (CfrR := CfrR) hCex hcb hε₀ hδcnt hCX hCdr hCtr hCδ₀ hκ hNs hβ
    hNβ hNcap
  intro cT hcT
  have hcTG : cT ∈ Set.Ioc (0 : ℝ) cb := ⟨hcT.1, hcT.2.trans (min_le_left ..)⟩
  have hcTR : cT ∈ Set.Ioc (0 : ℝ) cbR := ⟨hcT.1, hcT.2.trans (min_le_right ..)⟩
  obtain ⟨γR, hγR, hroot⟩ := hroot hCδ hcTR hCt
  refine ⟨min γR (min γI γG), ⟨lt_min hγR.1 (lt_min hγI.1 hγG.1), (min_le_left ..).trans hγR.2⟩, ?_⟩
  intro γ p hr hp hpow M hM hrot h hh n r hrh e e' he he' a ha
  have hγ := hr.1
  obtain ⟨hγr, hγi, hγg⟩ : γ ≤ γR ∧ γ ≤ γI ∧ γ ≤ γG := by
    simpa only [le_min_iff] using hr.2
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have he'₀ : e' ≠ 0 := by
    intro hz
    rw [hz] at he'
    simp [vecNorm] at he'
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = (b : ℤ) + 1 := ⟨(a - 1).toNat, by omega⟩
  obtain ⟨hhmin, hthree, hgeom, hΩ, H⟩ := hleaf cT hcTG ⟨hγ, hγi⟩ hp hpow M hM hrot h hh n r b
  let w := baseWindow d (residueScale n h r ((b : ℤ) + 1))
  let v := childWindow h w
  let σ := sigmaBar M
  let θ := thetaOne cT cstar γ h
  have hn : n + 2 ≤ w.scale - h := (hgeom 0).2.1
  have hn' : n + 2 ≤ w.scale := hn.trans (sub_le_self _ (Int.natCast_nonneg h))
  have hentry (l : ℤ) (x : Vec d) (i j : Fin d) : Measurable fun ω ↦ coeffField M.nu l ω x i j :=
    (measurable_apply_entry x i j).comp (measurable_coeffField M.nu l)
  have hAm (j : Fin d → ℤ) : Measurable fun ω ↦
      affineObservable n e' p (v j) (coeffField M.nu (v j).scale ω) :=
    measurable_affineObservable M.nu_pos e' (hgeom j).2.1 hp0.le
      (fun ω ↦ (continuous_coeffField M.nu (v j).scale ω).matrix_elem)
      (coeffField_add_swap M.nu (v j).scale) (fun x _ i k ↦ hentry (v j).scale x i k)
  have hSm (j : Fin d → ℤ) : Measurable fun ω ↦
      maximalObservable σ Cδ n e' p (v j) (coeffField M.nu (v j).scale ω) :=
    measurable_maximalObservable M.nu_pos σ Cδ e' (hgeom j).2.1 hp0.le
      (fun ω ↦ (continuous_coeffField M.nu (v j).scale ω).matrix_elem)
      (coeffField_add_swap M.nu (v j).scale) (fun x _ i k ↦ hentry (v j).scale x i k)
  have H := H (fun j ω ↦ affineObservable n e' p (v j) (coeffField M.nu (v j).scale ω))
    (fun j ω ↦ maximalObservable σ Cδ n e' p (v j) (coeffField M.nu (v j).scale ω))
    (fun ω ↦ robustObservable M.nu γ θ n e' p w ω)
    (structureFunction M n e e' p (residueScale n h r b))
    (robustMax M M.nu γ θ n h r e' p ((b : ℤ) - 1))
    (fun j _ ↦ (hAm j).mono (pi_le_completedSigma M) le_rfl)
    (fun j _ ↦ (hSm j).mono (pi_le_completedSigma M) le_rfl)
    (fun j _ ↦ by
      rw [leaf_lintegral_completedLaw M (hAm j), ← (hgeom j).1]
      exact lintegral_affineObservable_le_structureFunction_of_pos M hrot he he' hp0 (hgeom j).2.1)
    (fun j _ Y ι _ E hE ↦ by
      have hhR := hroot ⟨hγ, hγr⟩ hp hpow M hM hrot h hh n r hrh e' he' b (v j) (hgeom j).1
        _ _ (hgeom j).2.2.1 (hgeom j).2.2.2 Y ι E hE
      rwa [show residueScale n h r b = (v j).scale from (hgeom j).1.symm] at hhR)
    (fun hfin ↦ by
      filter_upwards [hfin] with ω hω
      refine leaf_robust_root_le_children M.nu_pos σ hn e' hp ω _ ?_
      intro j hj K hK u hu hNu
      exact hchild hκ ⟨hγ, hγg⟩ M hM (hCδ₀.trans hCδ) hcTG hh hhmin hthree
        (hgeom j).2.2.1.2.2.2 w j hj ω (hΩ j hj) (hω j ((Set.Finite.mem_toFinset _).2 hj))
        (hgeom j).2.1 he'₀ hp K hK u hu hNu)
  rw [leaf_lintegral_completedLaw M (measurable_robustObservable M.nu_pos γ θ e' hn' hp0.le
    (fun x _ i j ↦ hentry _ x i j))] at H
  rw [show (b : ℤ) + 1 - 1 = b by ring, show (b : ℤ) + 1 - 2 = b - 1 by ring]
  exact H

/-- `wtLeaf_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem wtLeaf_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ cT ∈ Set.Ioc 0 cb,
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
  ∀ a : ℤ, 1 ≤ a →
    let θ₁ := thetaOne cT cstar γ h
    robustMean M M.nu γ θ₁ n e' p (residueScale n h r a) ^ (1 / p) ≤
      ENNReal.ofReal (chiConstant d * Csl) *
          structureFunction M n e e' p (residueScale n h r (a - 1)) ^ (1 / p) +
        2⁻¹ * robustMax M M.nu γ θ₁ n h r e' p (a - 2) ^ (1 / p) := by
  intro d _ hd cstar hcstar
  obtain ⟨Csl, hCsl, cb, hcb, H⟩ := wtLeaf_of_rarePower d hd hcstar
  exact ⟨Csl, hCsl, cb, hcb, fun hκ cT hcT ↦ exists_pressureRange_of_rarePower hκ.1
    (H hκ ⟨by norm_num, le_rfl⟩ cT hcT)⟩

/-- The order-two specialization. -/
theorem wtLeaf : AnomalousScaling.Interfaces.wtLeafStmt := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨Csl, hCsl, cb, hcb, H⟩ := wtLeaf_of_one_le d hd hcstar
  refine ⟨Csl, hCsl, cb, hcb, fun cT hcT ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H hκ cT hcT
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H c hc
  exact ⟨γ₀, hg, fun hr ↦ H (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
