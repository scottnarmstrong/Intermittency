module

import AnomalousScaling.Ext.Roots.LowOrderProfile
public import AnomalousScaling.Root.ExpB.LevelGeometry
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Root.ExpB.AboveLevel
import AnomalousScaling.Root.ExpB.BelowExpansion
import AnomalousScaling.Root.ExpB.Range
import AnomalousScaling.Root.ExpB.MomentRange

/-! # The near contribution at a test level -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal Pointwise Classical

namespace AnomalousScaling.Root

private def rootRetarget {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} {outside : MeasurableSpace Ω}
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y Z : Ω → ℝ≥0∞}
    (E : Expansion ι μ outside countExp error Z) (h : ∀ ω, Y ω = Z ω) :
    Expansion ι μ outside countExp error Y :=
  ⟨E.coeff, E.measurable_coeff, E.index, by
    filter_upwards [E.dominates] with ω hω
    exact h ω ▸ hω⟩

private theorem rootRetarget_norm {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} {outside : MeasurableSpace Ω}
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y Z : Ω → ℝ≥0∞}
    (E : Expansion ι μ outside countExp error Z) (h : ∀ ω, Y ω = Z ω)
    (CX : ℝ) (prof : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    (rootRetarget E h).norm CX prof q = E.norm CX prof q := rfl

private theorem rootExpB_near_discount {s : ℝ} (hs' : s ≤ 1 / 32)
    {c l l₁ : ℤ} (hl : l < c) (hc : c < l₁) :
    (3 : ℝ) ^ (s * ((c - l : ℤ) : ℝ)) ≤ (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Int.cast_sub]
  have hcl : (l : ℝ) ≤ c := by exact_mod_cast hl.le
  have hc' : (c : ℝ) ≤ l₁ := by exact_mod_cast hc.le
  calc
    _ ≤ (1 / 8) * ((c : ℝ) - l) := mul_le_mul_of_nonneg_right
      (hs'.trans (by norm_num)) (sub_nonneg.2 hcl)
    _ ≤ _ := by linarith only [hc', le_max_right 0 ((l₁ : ℝ) - l)]

/-- The near square-root cost at a test level is bounded by the geometric envelope,
including the root level where the lattice gives the cardinality bound. -/
theorem root_nearLevel_expansion_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (cT : ℝ) (hcT : cT ∈ Set.Ioc (0 : ℝ) 1) (Ct : ℝ) (hCt : 1 ≤ Ct) :
    ∃ (C : ℝ → ℝ) (c₀ : ℝ), (∀ C_Q ≥ 1, 0 ≤ C C_Q) ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ (γ p : ℝ), (γ, p) ∈ pressureRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
            ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
              let h := (blockLength κ γ).toNat
              IsRoot h Nstar V cV T → ∀ (L : ℤ), V.scale ≤ L →
                ∀ (C_Q : ℝ), 1 ≤ C_Q → ∀ (l l₁ : ℤ), V.scale < l₁ →
                  l ≤ V.scale + (Nstar : ℤ) * h + 9 →
                  ∀ (Q : Finset (Vec d)),
                    (∀ x ∈ Q, l + 1 ≤ L - 1 ∧
                      ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (if l ≤ V.scale then l else V.scale - 2) •
                        fun i ↦ (z i : ℝ)) →
                    (V.scale < l → ((rootLevelNear V l Q).card : ℝ) ≤ C_Q) →
                    ∀ (CX δcnt ε₀ : ℝ),
                      let rs := rStar cT cstar γ h
                      let Y := fun ω ↦ rootLevelMaximum M V l L (rootLevelNear V l Q) ω ^ (1 / 2 : ℝ)
                      ∃ (ι : Type) (hι : Countable ι),
                        let : Countable ι := hι
                        ∃ E : RootExpansion M M.nu γ (fun k ↦ Annealed.sigmaBar M k)
                            CX δcnt ε₀ h T V cV s₀ rs ι Y,
                          (∀ j, (E.index j).rate = 0 ∧
                            ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (C C_Q * (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8)) := by
  obtain ⟨CA, c₀, hCA, hc₀, hAbove⟩ :=
    root_nearAbove_expansion_of_one_le d hd cstar κ hcstar hκ Nstar s₀ hs₀ cT hcT Ct hCt
  obtain ⟨CB, γB, _, hγB, hBelow⟩ := root_nearBelow_expansion d hd hcstar.1 hs₀.1 hs₀.2
  obtain ⟨γP, hγP, hProf⟩ := tProfile_rStar_le_of_one_le hκ.1 hcstar.1
  obtain ⟨BN, hCount⟩ := root_nearCentres_card_at_scale d
  let A₀ := 2 + CB * (1 + 3 * ((4 * Ct) + (4 * Ct) ^ 2 + (4 * Ct) ^ 3))
  let AN (C_Q : ℝ) := A₀ + (C_Q + BN) * CA
  have hAN {C_Q : ℝ} (hCQ : 1 ≤ C_Q) : 0 ≤ AN C_Q := by dsimp [AN, A₀]; positivity
  refine ⟨AN, c₀, fun _ ↦ hAN, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γA, hγA, hAbove⟩ := hAbove c hc
  let γ₀ := min γA (min γB γP)
  refine ⟨γ₀, ⟨lt_min hγA.1 (lt_min hγB hγP), (min_le_left _ _).trans hγA.2⟩, ?_⟩
  intro γ p hr M hM hrot V cV T h hRoot L hL C_Q hCQ l l₁ hc₁ hspan Q hgrid hQnear CX δ ε rs Y
  obtain ⟨hγA', hγB', hγP'⟩ : γ ≤ γA ∧ γ ≤ γB ∧ γ ≤ γP := by
    simpa only [γ₀, le_min_iff] using hr.2.1
  have hrA : (γ, p) ∈ pressureRange κ c γA := ⟨hr.1, hγA', hr.2.2⟩
  have hγ : 0 < γ := hr.1
  have hγmax := hγA'.trans hγA.2
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hh₁ : (1 : ℝ) ≤ h := by
    have := Range.four_le_block_length hγ hγmax hκ.1 hh
    exact_mod_cast (show 1 ≤ h by omega)
  let m := rootTestScale V.scale l
  let P := rootTestCentres V.scale l Q
  let S := rootLevelNear V l Q
  let Ψ := rootLevelMaximum M V l L S
  let G := (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8)
  let prof := radiusProfile Ct p γ rs
  let cExp := rootCountExp M.nu (fun k ↦ Annealed.sigmaBar M k) CX δ ε h T V cV
  let error := rootError M.nu γ (fun k ↦ Annealed.sigmaBar M k) V cV s₀ rs
  have hG : 1 ≤ G := Real.one_le_rpow (by norm_num) (by positivity)
  by_cases hl : l < V.scale
  · have hγeq := hM.1.symm
    subst γ
    have hm : m = l := by simp only [m, rootTestScale, ite_eq_left hl]
    have hLat (x : Vec d) (hx : x ∈ S) :
        ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ l • fun i ↦ (z i : ℝ) :=
      rootTestCentres_mem_lattice_below hl
        (fun y hy ↦ by simpa only [ite_eq_left hl.le] using (hgrid y hy).2)
        (Finset.mem_filter.1 hx).1
    have hN (x : Vec d) (hx : x ∈ S) :
        V.IsNear (rotCube (V.rot : Mat d) x l) := hm ▸ (Finset.mem_filter.1 hx).2
    have hrs : 0 ≤ rs := by
      have hcT0 := hcT.1
      have hcstar0 := hcstar.1
      dsimp only [rs, rStar]
      positivity
    have hpγ := root_range_p_mul_gamma_le_of_one_le hr (hc.2.trans hc₀.2)
      (hγmax.trans (by norm_num)) hh hh₁
    have hprof : prof 0 ≤ ENNReal.ofReal (4 * Ct) := by
      change ENNReal.ofReal (tProfile Ct p M.gamma ((2 : ℝ) ^ (0 : ℕ) * rs)) ≤ _
      rw [pow_zero, one_mul]
      exact ENNReal.ofReal_le_ofReal ((hProf M.gamma hγ hγP' h hh cT hcT.1.le hcT.2 Ct p
        (zero_le_one.trans hCt) hr.2.2.1).trans
        (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 hpγ)))
    obtain ⟨E, hE, hn⟩ := hBelow M hM.2.1 hγB' V cV L l hRoot.1 hL hl S hLat hN CX δ ε rs hrs h T
    have hYeq : (fun ω ↦ Ψ ω ^ (1 / 2 : ℝ)) =
        (fun ω ↦ (⨆ x : S, rootInverseEllipticity M (V.rot : Mat d) x l l L ω) ^ (1 / 2 : ℝ)) := by
      simp only [Ψ, rootLevelMaximum, show rootTestScale V.scale l = l from hm]
    let E' := rootRetarget E (congrFun hYeq)
    refine ⟨Option (Fin 3), inferInstance, E', hE, ?_⟩
    intro q hq
    have hqγ := rootExpB_moment_mul_gamma_le hγ hh₁ (zero_le_one.trans hq.1) hq.2
    have hb := hn (4 * Ct) prof (by positivity) hprof q hq.1 (hqγ.trans hc₀.2)
    change (rootRetarget E (congrFun hYeq)).norm CX prof (ENNReal.ofReal q) ≤ _
    rw [rootRetarget_norm]
    refine hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul ?_
      (rootExpB_near_discount hs₀.2 hl hc₁) (by positivity) (hAN hCQ)))
    dsimp only [AN, A₀]
    exact le_add_of_nonneg_right (by positivity)
  · have hm : m = l + 1 := by simp only [m, rootTestScale, ite_eq_right hl]
    have hP : P = Q := by simp only [P, rootTestCentres, ite_eq_right hl]
    have hS (x : Vec d) (hx : x ∈ S) : l + 1 ≤ L - 1 ∧
        ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun i ↦ (z i : ℝ) := by
      have hxQ : x ∈ Q := hP ▸ (Finset.mem_filter.1 hx).1
      obtain ⟨hxCut, hxgrid⟩ := hgrid x hxQ
      refine ⟨hxCut, ?_⟩
      rcases lt_or_eq_of_le (le_of_not_gt hl) with hc | hc
      · simpa only [ite_eq_right (not_le_of_gt hc)] using hxgrid
      · exact root_grid_at_root V.scale x (by simpa only [← hc, ite_eq_left le_rfl] using hxgrid)
    have hNcard : (S.card : ℝ) ≤ C_Q + BN := by
      rcases lt_or_eq_of_le (le_of_not_gt hl) with hc | hc
      · exact (hQnear hc).trans (le_add_of_nonneg_right (Nat.cast_nonneg BN))
      · have hGrid (x : Vec d) (hx : x ∈ S) :
            ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ V.scale • fun i ↦ (z i : ℝ) := by
          have hx' : x ∈ Q := hP ▸ (Finset.mem_filter.1 hx).1
          simpa only [← hc, ite_eq_left le_rfl] using (hgrid x hx').2
        have hNear (x : Vec d) (hx : x ∈ S) :
            V.IsNear (rotCube (V.rot : Mat d) x (V.scale + 1)) := by
          have hn := (Finset.mem_filter.1 hx).2
          change V.IsNear (rotCube (V.rot : Mat d) x m) at hn
          rwa [hm, ← hc] at hn
        have hb := hCount V S hGrid hNear
        exact (show (S.card : ℝ) ≤ BN by exact_mod_cast hb).trans
          (le_add_of_nonneg_left (zero_le_one.trans hCQ))
    obtain ⟨ι, hι, E, hE, hn⟩ := hAbove γ p hrA M hM hrot V cV T hRoot l L
      (le_of_not_gt hl) hspan hL S hS CX δ ε
    have hYeq : (fun ω ↦ Ψ ω ^ (1 / 2 : ℝ)) =
        (fun ω ↦ (⨆ x : S, rootInverseEllipticity M (V.rot : Mat d) x l (l + 1) L ω) ^ (1 / 2 : ℝ)) := by
      simp only [Ψ, rootLevelMaximum, show rootTestScale V.scale l = l + 1 from hm]
    let E' := rootRetarget E (congrFun hYeq)
    refine ⟨ι, hι, E', hE, ?_⟩
    intro q hq
    change (rootRetarget E (congrFun hYeq)).norm CX prof (ENNReal.ofReal q) ≤ _
    rw [rootRetarget_norm]
    refine (hn q hq).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (C_Q + BN) * CA := mul_le_mul_of_nonneg_right hNcard (zero_le_one.trans hCA)
      _ ≤ AN C_Q := le_add_of_nonneg_left (by dsimp only [A₀]; positivity)
      _ ≤ _ := le_mul_of_one_le_right (hAN hCQ) hG

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem root_nearLevel_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (cT : ℝ) (hcT : cT ∈ Set.Ioc (0 : ℝ) 1) (Ct : ℝ) (hCt : 1 ≤ Ct) :
    ∃ (C : ℝ → ℝ) (c₀ : ℝ), (∀ C_Q ≥ 1, 0 ≤ C C_Q) ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ (γ p : ℝ), (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
            ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
              let h := (blockLength κ γ).toNat
              IsRoot h Nstar V cV T → ∀ (L : ℤ), V.scale ≤ L →
                ∀ (C_Q : ℝ), 1 ≤ C_Q → ∀ (l l₁ : ℤ), V.scale < l₁ →
                  l ≤ V.scale + (Nstar : ℤ) * h + 9 →
                  ∀ (Q : Finset (Vec d)),
                    (∀ x ∈ Q, l + 1 ≤ L - 1 ∧
                      ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (if l ≤ V.scale then l else V.scale - 2) •
                        fun i ↦ (z i : ℝ)) →
                    (V.scale < l → ((rootLevelNear V l Q).card : ℝ) ≤ C_Q) →
                    ∀ (CX δcnt ε₀ : ℝ),
                      let rs := rStar cT cstar γ h
                      let Y := fun ω ↦ rootLevelMaximum M V l L (rootLevelNear V l Q) ω ^ (1 / 2 : ℝ)
                      ∃ (ι : Type) (hι : Countable ι),
                        let : Countable ι := hι
                        ∃ E : RootExpansion M M.nu γ (fun k ↦ Annealed.sigmaBar M k)
                            CX δcnt ε₀ h T V cV s₀ rs ι Y,
                          (∀ j, (E.index j).rate = 0 ∧
                            ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (C C_Q * (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8)) := by
  have H := root_nearLevel_expansion_of_one_le d hd cstar κ hcstar hκ Nstar s₀ hs₀ cT hcT Ct hCt
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
