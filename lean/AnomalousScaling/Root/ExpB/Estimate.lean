module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Root.ExpB.LevelExpansion
import AnomalousScaling.Root.ExpB.Split
import AnomalousScaling.Root.ExpB.Weights
import AnomalousScaling.Root.ExpB.Assembly

/-! # The expansion of the weighted inverse ellipticities (07:108–116) -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal Pointwise Classical

namespace AnomalousScaling.Root

private theorem rootExpB_split_one_level {d : ℕ} [NeZero d] (M : ABKModel d)
    (V : Window d) (l L : ℤ) (Q : Finset (Vec d)) (ω : ℤ → ShellField d) :
    (⨆ x : Q, rootInverseEllipticity M (V.rot : Mat d) x l (l + 1) L ω) ≤
      ENNReal.ofReal (1 + (3 : ℝ) ^ d) *
        max (rootLevelMaximum M V l L (rootLevelFar V l Q) ω)
          (rootLevelMaximum M V l L (rootLevelNear V l Q) ω) := by
  refine (root_inverseEllipticity_test_le M V.rot.2 V.scale l L Q ω).trans ?_
  refine mul_le_mul_right (iSup_le fun x ↦ ?_) _
  by_cases hn : V.IsNear (rotCube (V.rot : Mat d) x (rootTestScale V.scale l))
  · exact le_max_of_le_right (le_iSup_of_le
      (⟨x, Finset.mem_filter.2 ⟨x.property, hn⟩⟩ : rootLevelNear V l Q) le_rfl)
  · exact le_max_of_le_left (le_iSup_of_le
      (⟨x, Finset.mem_filter.2 ⟨x.property, hn⟩⟩ : rootLevelFar V l Q) le_rfl)

/-- **t.root.expansion(b)** (07:108–116). The expansion has one coefficient
at each degree from zero through three, and works throughout the moment range. -/
theorem root_expansion_b_pressure (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (cT : ℝ) (hcT : cT ∈ Set.Ioc (0 : ℝ) 1) (Ct : ℝ) (hCt : 1 ≤ Ct) :
    ∃ (Cb : ℝ → ℝ) (c₀ : ℝ), (∀ C_Q ≥ 1, 1 ≤ Cb C_Q) ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ (γ p : ℝ), (γ, p) ∈ pressureRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
            ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
              let h := (blockLength κ γ).toNat
              IsRoot h Nstar V cV T →
              let rs := rStar cT cstar γ h
              let R : Mat d := V.rot
              ∀ (L : ℤ), V.scale ≤ L → ∀ C_Q : ℝ, 1 ≤ C_Q →
                ∀ (l₁ l₂ l₃ : ℤ), l₁ ≤ l₂ → V.scale < l₁ →
                  l₂ ≤ V.scale + (Nstar : ℤ) * h + 9 → l₁ ≤ l₃ → l₃ ≤ l₁ + (Nstar : ℤ) * h →
                  ∀ (Q : ℤ → Finset (Vec d)),
                    (∀ l ≤ l₂, ∀ x ∈ Q l, l + 1 ≤ L - 1 ∧
                      ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (if l ≤ V.scale then l else V.scale - 2) •
                        fun i ↦ (z i : ℝ)) →
                    (∀ l ≤ l₂, ((Q l).card : ℝ) ≤ C_Q *
                      (3 : ℝ) ^ ((d : ℝ) * max 0 ((l₃ : ℝ) - l))) →
                    (∀ l, V.scale < l → l ≤ l₂ →
                      (((Q l).filter fun x ↦ V.IsNear (rotCube R x (l + 1))).card : ℝ) ≤ C_Q) →
                    ∀ (w : ℤ → ℝ), (∀ l ≤ l₂, 0 ≤ w l) →
                      (∀ l ≤ l₁, w l ≤ 9 * (3 : ℝ) ^ (-((l₁ - l : ℤ) : ℝ))) →
                      (∀ l, l₁ < l → l ≤ l₂ → w l ≤ 9 * (3 : ℝ) ^ (-((l₂ - l : ℤ) : ℝ))) →
                      ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 3 ≤ D →
                        let Y := fun ω ↦ (1 + ∑' l : Set.Iic l₂, ENNReal.ofReal (w l) *
                          ⨆ x : Q l, rootInverseEllipticity M R x l (l + 1) L ω) ^ (1 / 2 : ℝ)
                        ∃ E : RootExpansion M M.nu γ (fun l ↦ Annealed.sigmaBar M l)
                            CX δcnt ε₀ h T V cV s₀ rs (Fin 4) Y,
                          (∀ j, (E.index j).Admissible D aStar ∧ (E.index j).rate = 0 ∧
                            (E.index j).factors = List.replicate j.val ((.plus, true), 0)) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (Cb C_Q) := by
  obtain ⟨C, c₀, hC, hc₀, hLevel⟩ :=
    root_testLevel_expansion_of_one_le d hd cstar κ hcstar hκ Nstar s₀ hs₀ cT hcT Ct hCt
  obtain ⟨CW, hCW, hWeight⟩ := root_sqrt_weights_tsum_le
  let K := 1 + (3 : ℝ) ^ d
  let Cb (C_Q : ℝ) := 1 + Real.sqrt K * C C_Q * CW.toReal
  have hCb (C_Q : ℝ) (hCQ : 1 ≤ C_Q) : 1 ≤ Cb C_Q :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hC C_Q hCQ))
      ENNReal.toReal_nonneg)
  refine ⟨Cb, c₀, hCb, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hLevel⟩ := hLevel c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot V cV T h hRoot rs R L hL C_Q hCQ l₁ l₂ l₃ _ hc₁ h₂ _ h₃' Q
    hgrid hQ hQnear w hw hw₁ hw₂ CX δ ε D aStar hD Y
  let I := Set.Iic l₂
  let Φ (l : I) := rootLevelMaximum M V l L (rootLevelFar V l (Q l))
  let Ψ (l : I) := rootLevelMaximum M V l L (rootLevelNear V l (Q l))
  let G (l : I) := (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l.val) / 8)
  let prof := radiusProfile Ct p γ rs
  let cExp := rootCountExp M.nu (fun k ↦ Annealed.sigmaBar M k) CX δ ε h T V cV
  let error := rootError M.nu γ (fun k ↦ Annealed.sigmaBar M k) V cV s₀ rs
  have hE (l : I) :
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : Algebra.Expansion ι (completedLaw M) (outsideSigma M V) cExp error
            (fun ω ↦ Φ l ω ^ (1 / 2 : ℝ) + Ψ l ω ^ (1 / 2 : ℝ)),
          (∀ j, (E.index j).rate = 0 ∧
            ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
            E.norm CX prof (ENNReal.ofReal q) ≤ ENNReal.ofReal (C C_Q * G l) := by
    have hspan : (l : ℤ) ≤ V.scale + (Nstar : ℤ) * h + 9 := l.property.trans h₂
    exact hLevel γ p hr M hM hrot V cV T hRoot L hL C_Q hCQ l l₁ l₃ hc₁ hspan h₃'
      (Q l) (hgrid l l.property) (hQ l l.property) (fun hl ↦ by
        simpa only [rootLevelNear, rootTestCentres, rootTestScale, ite_eq_right (not_lt_of_ge hl.le)]
          using hQnear l hl l.property) CX δ ε
  choose ι hι E hIndex hNorm using hE
  let : ∀ i, Countable (ι i) := hι
  let b (l : I) := ENNReal.ofReal (Real.sqrt K * Real.sqrt (w l))
  have hsplit : ∀ ω, Y ω ≤ 1 + ∑' l : I, b l * (Φ l ω ^ (1 / 2 : ℝ) + Ψ l ω ^ (1 / 2 : ℝ)) := by
    intro ω
    refine (root_sqrt_weighted_split (fun l : I ↦ ENNReal.ofReal (w l))
      (fun l ↦ ⨆ x : Q l, rootInverseEllipticity M R x l (l + 1) L ω)
      (fun l ↦ Φ l ω) (fun l ↦ Ψ l ω) (ENNReal.ofReal K)
      (fun l ↦ rootExpB_split_one_level M V l L (Q l) ω)).trans_eq ?_
    have hpow (x : ℝ) (hx : 0 ≤ x) :
        ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt x) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
    rw [hpow K (by dsimp [K]; positivity), ← ENNReal.tsum_mul_left]
    have hw' (l : I) := hpow (w l) (hw l l.property)
    simp only [hw', b, ENNReal.ofReal_mul (Real.sqrt_nonneg K), mul_assoc]
  obtain ⟨F, hF, hn⟩ := Expansion.exists_weighted_cubic (outsideSigma_le_completedSigma M V) E b
    (ae_of_all _ hsplit) (.plus, true) hIndex
  refine ⟨F, fun j ↦ ?_, ?_⟩
  · rw [hF]
    refine ⟨⟨?_, Nat.zero_le _, ?_⟩, rfl, rfl⟩
    · rw [List.length_replicate]
      exact (show j.val ≤ 3 by omega).trans hD
    · intro k hk
      exact (List.eq_of_mem_replicate hk) ▸ rfl
  · intro q hq
    refine (hn CX prof q hq.1).trans ?_
    have hsum : (∑' l : I, ENNReal.ofReal (Real.sqrt (w l) * G l)) ≤ CW :=
      hWeight l₁ l₂ w hw₁ hw₂
    let B := ENNReal.ofReal (Real.sqrt K * C C_Q)
    have hKC : 0 ≤ Real.sqrt K * C C_Q := mul_nonneg (Real.sqrt_nonneg _) (hC C_Q hCQ)
    have hB (l : I) :
        b l * (E l).norm CX prof (ENNReal.ofReal q) ≤
          B * ENNReal.ofReal (Real.sqrt (w l) * G l) := by
      refine (mul_le_mul_right (hNorm l q hq) _).trans_eq ?_
      dsimp only [b, B]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg (w l))),
        ← ENNReal.ofReal_mul hKC]
      exact congrArg ENNReal.ofReal (by ring)
    have htotal : (∑' l : I, b l * (E l).norm CX prof (ENNReal.ofReal q)) ≤ B * CW := by
      refine (ENNReal.tsum_le_tsum hB).trans ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hsum _
    refine (add_le_add_right htotal 1).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hCW, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hKC,
      ← ENNReal.ofReal_add (by norm_num) (mul_nonneg hKC ENNReal.toReal_nonneg)]

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem root_expansion_b (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (cT : ℝ) (hcT : cT ∈ Set.Ioc (0 : ℝ) 1) (Ct : ℝ) (hCt : 1 ≤ Ct) :
    ∃ (Cb : ℝ → ℝ) (c₀ : ℝ), (∀ C_Q ≥ 1, 1 ≤ Cb C_Q) ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ (γ p : ℝ), (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
            ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
              let h := (blockLength κ γ).toNat
              IsRoot h Nstar V cV T →
              let rs := rStar cT cstar γ h
              let R : Mat d := V.rot
              ∀ (L : ℤ), V.scale ≤ L → ∀ C_Q : ℝ, 1 ≤ C_Q →
                ∀ (l₁ l₂ l₃ : ℤ), l₁ ≤ l₂ → V.scale < l₁ →
                  l₂ ≤ V.scale + (Nstar : ℤ) * h + 9 → l₁ ≤ l₃ → l₃ ≤ l₁ + (Nstar : ℤ) * h →
                  ∀ (Q : ℤ → Finset (Vec d)),
                    (∀ l ≤ l₂, ∀ x ∈ Q l, l + 1 ≤ L - 1 ∧
                      ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (if l ≤ V.scale then l else V.scale - 2) •
                        fun i ↦ (z i : ℝ)) →
                    (∀ l ≤ l₂, ((Q l).card : ℝ) ≤ C_Q *
                      (3 : ℝ) ^ ((d : ℝ) * max 0 ((l₃ : ℝ) - l))) →
                    (∀ l, V.scale < l → l ≤ l₂ →
                      (((Q l).filter fun x ↦ V.IsNear (rotCube R x (l + 1))).card : ℝ) ≤ C_Q) →
                    ∀ (w : ℤ → ℝ), (∀ l ≤ l₂, 0 ≤ w l) →
                      (∀ l ≤ l₁, w l ≤ 9 * (3 : ℝ) ^ (-((l₁ - l : ℤ) : ℝ))) →
                      (∀ l, l₁ < l → l ≤ l₂ → w l ≤ 9 * (3 : ℝ) ^ (-((l₂ - l : ℤ) : ℝ))) →
                      ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 3 ≤ D →
                        let Y := fun ω ↦ (1 + ∑' l : Set.Iic l₂, ENNReal.ofReal (w l) *
                          ⨆ x : Q l, rootInverseEllipticity M R x l (l + 1) L ω) ^ (1 / 2 : ℝ)
                        ∃ E : RootExpansion M M.nu γ (fun l ↦ Annealed.sigmaBar M l)
                            CX δcnt ε₀ h T V cV s₀ rs (Fin 4) Y,
                          (∀ j, (E.index j).Admissible D aStar ∧ (E.index j).rate = 0 ∧
                            (E.index j).factors = List.replicate j.val ((.plus, true), 0)) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (Cb C_Q) := by
  have H := root_expansion_b_pressure d hd cstar κ hcstar hκ Nstar s₀ hs₀ cT hcT Ct hCt
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
