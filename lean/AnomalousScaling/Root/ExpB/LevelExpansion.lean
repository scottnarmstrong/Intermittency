module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.ExpB.LevelGeometry
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Root.ExpB.NearLevel
import AnomalousScaling.Root.ExpB.FarLevel
import AnomalousScaling.Root.ExpB.Range
import AnomalousScaling.Root.ExpB.MomentRange
import AnomalousScaling.Root.Algebra.Calculus

/-! # The expansion of one level of the weighted inverse ellipticities -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal Pointwise Classical

namespace AnomalousScaling.Root

private theorem rootExpB_far_order {d N h : ℕ} {C γ q : ℝ}
    (hC : 0 < C) (hγ : 0 < γ) (hh : (1 : ℝ) ≤ h)
    (hq : q * γ ≤ (2 * C)⁻¹)
    (hsmall : γ * (h : ℝ) ≤ (2 * C * (2 * d * N + 16 * d + 1))⁻¹)
    (b : Prop) [Decidable b] :
    (if b then q + 2 * d * (N * h : ℕ) else q + 16 * d) ≤ (C * γ)⁻¹ := by
  let A : ℝ := 2 * d * N + 16 * d + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hbound : A * (γ * h) ≤ (2 * C)⁻¹ := calc
    _ ≤ A * (2 * C * A)⁻¹ := mul_le_mul_of_nonneg_left hsmall hA.le
    _ = _ := by field_simp
  have hOne : 2 * (d : ℝ) * N ≤ A := by
    dsimp only [A]
    have : 0 ≤ 16 * (d : ℝ) := by positivity
    linarith only [this]
  have hTwo : 16 * (d : ℝ) ≤ A := by
    dsimp only [A]
    have : 0 ≤ 2 * (d : ℝ) * N := by positivity
    linarith only [this]
  have hadd :
      (if b then 2 * (d : ℝ) * (N * h : ℕ) else 16 * d) ≤ A * h := by
    split
    · push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hOne (Nat.cast_nonneg h)
    · exact (le_mul_of_one_le_right (by positivity) hh).trans
        (mul_le_mul_of_nonneg_right hTwo (Nat.cast_nonneg h))
  have he : (C * γ)⁻¹ * γ = C⁻¹ := by field_simp
  apply (le_of_mul_le_mul_right · hγ)
  rw [he]
  have hadd' := mul_le_mul_of_nonneg_right hadd hγ.le
  rw [mul_right_comm A, mul_assoc A] at hadd'
  have htwo : (2 * C)⁻¹ + (2 * C)⁻¹ = C⁻¹ := by field_simp; norm_num
  rw [← htwo]
  by_cases hb : b <;> simp only [hb, ite_true, ite_false, add_mul] at hadd' ⊢ <;>
    exact add_le_add hq (hadd'.trans hbound)

/-- The sum of the far and near square-root costs at one level has a cubic
expansion with the common geometric envelope used in the summation at 07:344. -/
theorem root_testLevel_expansion_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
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
                ∀ (C_Q : ℝ), 1 ≤ C_Q → ∀ (l l₁ l₃ : ℤ), V.scale < l₁ →
                  l ≤ V.scale + (Nstar : ℤ) * h + 9 → l₃ ≤ l₁ + (Nstar : ℤ) * h →
                  ∀ (Q : Finset (Vec d)),
                    (∀ x ∈ Q, l + 1 ≤ L - 1 ∧
                      ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (if l ≤ V.scale then l else V.scale - 2) •
                        fun i ↦ (z i : ℝ)) →
                    (Q.card : ℝ) ≤ C_Q * (3 : ℝ) ^ ((d : ℝ) * max 0 ((l₃ : ℝ) - l)) →
                    (V.scale < l → ((rootLevelNear V l Q).card : ℝ) ≤ C_Q) →
                    ∀ (CX δcnt ε₀ : ℝ),
                      let rs := rStar cT cstar γ h
                      let Y := fun ω ↦ rootLevelMaximum M V l L (rootLevelFar V l Q) ω ^ (1 / 2 : ℝ) +
                        rootLevelMaximum M V l L (rootLevelNear V l Q) ω ^ (1 / 2 : ℝ)
                      ∃ (ι : Type) (hι : Countable ι),
                        let : Countable ι := hι
                        ∃ E : RootExpansion M M.nu γ (fun k ↦ Annealed.sigmaBar M k)
                            CX δcnt ε₀ h T V cV s₀ rs ι Y,
                          (∀ j, (E.index j).rate = 0 ∧
                            ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (C C_Q * (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8)) := by
  obtain ⟨AN, cA, hAN, hcA, hNear⟩ :=
    root_nearLevel_expansion_of_one_le d hd cstar κ hcstar hκ Nstar s₀ hs₀ cT hcT Ct hCt
  obtain ⟨CF, γF, hCF, hγF, hFar⟩ := root_farLevel_sqrt_moment d cstar hcstar.1
  let c₀ := min cA (2 * CF)⁻¹
  have hc₀ : c₀ ∈ Set.Ioc 0 1 :=
    ⟨lt_min hcA.1 (by positivity), (min_le_left _ _).trans hcA.2⟩
  let A := 2 * (d : ℝ) * Nstar + 16 * d + 1
  obtain ⟨γH, hγH, _, hSmall⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 0
    (by norm_num : (0 : ℝ) < 1) 1 (show 0 < (2 * CF * A)⁻¹ by dsimp [A]; positivity)
  let AF (C_Q : ℝ) := (3 : ℝ) ^ d * C_Q * CF * 3
  have hAF {C_Q : ℝ} (hCQ : 1 ≤ C_Q) : 0 ≤ AF C_Q := by dsimp [AF]; positivity
  refine ⟨fun C_Q ↦ AF C_Q + AN C_Q, c₀, fun _ hCQ ↦ add_nonneg (hAF hCQ) (hAN _ hCQ),
    hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γA, hγA, hNear⟩ := hNear c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  let γ₀ := min γA (min γF γH)
  refine ⟨γ₀, ⟨lt_min hγA.1 (lt_min hγF.1 hγH),
    (min_le_left _ _).trans hγA.2⟩, ?_⟩
  intro γ p hr M hM hrot V cV T h hRoot L hL C_Q hCQ l l₁ l₃ hc₁ hspan h₃ Q
    hgrid hQ hQnear CX δ ε rs Y
  obtain ⟨hγA', hγF', hγH'⟩ :
      γ ≤ γA ∧ γ ≤ γF ∧ γ ≤ γH := by
    simpa only [γ₀, le_min_iff] using hr.2.1
  have hrA : (γ, p) ∈ pressureRange κ c γA := ⟨hr.1, hγA', hr.2.2⟩
  have hγ := hr.1
  have hγmax := hγA'.trans hγA.2
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hh₁ : (1 : ℝ) ≤ h := by
    have := Range.four_le_block_length hγ hγmax hκ.1 hh
    exact_mod_cast (show 1 ≤ h by omega)
  have hγh : γ * (h : ℝ) ≤ (2 * CF * A)⁻¹ := by
    simpa only [Real.rpow_one] using (hSmall γ hγ hγH' h hh).2
  have hqA {q : ℝ} (hq : q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2))) :
      q ∈ Set.Icc 1 (cA / (γ * (h : ℝ) ^ 2)) :=
    ⟨hq.1, hq.2.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))⟩
  let m := rootTestScale V.scale l
  let P := rootTestCentres V.scale l Q
  let U := rootLevelFar V l Q
  let Φ := rootLevelMaximum M V l L U
  let G := (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8)
  let prof := radiusProfile Ct p γ rs
  let cExp := rootCountExp M.nu (fun k ↦ Annealed.sigmaBar M k) CX δ ε h T V cV
  let error := rootError M.nu γ (fun k ↦ Annealed.sigmaBar M k) V cV s₀ rs
  have hcut (x : Vec d) (hx : x ∈ P) : l + 1 ≤ L - 1 := by
    by_cases hl : l < V.scale
    · simp only [P, rootTestCentres, ite_eq_left hl, Finset.mem_biUnion] at hx
      obtain ⟨y, hy, _⟩ := hx
      exact (hgrid y hy).1
    · have hP : P = Q := by simp only [P, rootTestCentres, ite_eq_right hl]
      exact (hgrid x (hP ▸ hx)).1
  have hU (x : Vec d) (hx : x ∈ U) : ¬ V.IsNear (rotCube (V.rot : Mat d) x m) :=
    (Finset.mem_filter.1 hx).2
  have hPhi : Measurable[outsideSigma M V] Φ := measurable_root_farMaximum M V l m L U hU
  have hFarNorm (q : ℝ) (hq : q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2))) :
      eLpNorm (fun ω ↦ Φ ω ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) (completedLaw M) ≤
        ENNReal.ofReal (AF C_Q * G) := by
    by_cases hf : U.Nonempty
    · obtain ⟨x, hx⟩ := hf
      have hcut' := hcut x (Finset.mem_filter.1 hx).1
      have hm : l ≤ m ∧ m ≤ l + 1 := by
        dsimp only [m, rootTestScale]
        split <;> omega
      have hUP : U.card ≤ P.card := Finset.card_filter_le _ _
      have hn := hUP.trans (rootTestCentres_card_le V.scale l Q)
      have hcard : (U.card : ℝ) ≤ (3 : ℝ) ^ d * C_Q *
          (3 : ℝ) ^ ((d : ℝ) * max 0 ((l₃ : ℝ) - l)) := by
        refine (show (U.card : ℝ) ≤ (3 : ℝ) ^ d * (Q.card : ℝ) by exact_mod_cast hn).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hQ (by positivity)
      have horder := rootExpB_far_order (d := d) (N := Nstar) (h := h)
        (zero_lt_one.trans_le hCF) hγ hh₁ ((rootExpB_moment_mul_gamma_le hγ hh₁ (zero_le_one.trans hq.1) hq.2).trans (min_le_right _ _)) hγh
        (l₁ - (Nstar * h : ℕ) ≤ l)
      exact hFar γ M hM hrot hγF' l m L l₁ l₃ (Nstar * h) hm.1 hm.2
        (by omega) (by exact_mod_cast h₃) q hq.1 horder V U C_Q hCQ hU hcard
    · have hz : (fun ω ↦ Φ ω ^ (1 / 2 : ℝ)) = 0 := by
        have : IsEmpty U := ⟨fun x ↦ hf ⟨x, x.property⟩⟩
        funext ω
        simp [Φ, rootLevelMaximum]
      rw [hz, eLpNorm_zero]
      exact zero_le
  obtain ⟨ι, hι, E, hE, hEn⟩ := hNear γ p hrA M hM hrot V cV T hRoot L hL
    C_Q hCQ l l₁ hc₁ hspan Q hgrid hQnear CX δ ε
  let F := Expansion.ofOutside (μ := completedLaw M) (countExp := cExp)
    (error := error) (hPhi.pow_const (1 / 2 : ℝ))
  refine ⟨Unit ⊕ ι, inferInstance, F.add E, ?_, ?_⟩
  · intro j
    rcases j with u | j
    · exact ⟨rfl, 0, by decide, rfl⟩
    · exact hE j
  · intro q hq
    rw [Expansion.norm_add, Expansion.norm_ofOutside]
    refine (add_le_add (hFarNorm q hq) (hEn q (hqA hq))).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (hAF hCQ) (Real.rpow_nonneg three_pos.le _))
      (mul_nonneg (hAN C_Q hCQ) (Real.rpow_nonneg three_pos.le _)), ← add_mul]

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem root_testLevel_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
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
                ∀ (C_Q : ℝ), 1 ≤ C_Q → ∀ (l l₁ l₃ : ℤ), V.scale < l₁ →
                  l ≤ V.scale + (Nstar : ℤ) * h + 9 → l₃ ≤ l₁ + (Nstar : ℤ) * h →
                  ∀ (Q : Finset (Vec d)),
                    (∀ x ∈ Q, l + 1 ≤ L - 1 ∧
                      ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (if l ≤ V.scale then l else V.scale - 2) •
                        fun i ↦ (z i : ℝ)) →
                    (Q.card : ℝ) ≤ C_Q * (3 : ℝ) ^ ((d : ℝ) * max 0 ((l₃ : ℝ) - l)) →
                    (V.scale < l → ((rootLevelNear V l Q).card : ℝ) ≤ C_Q) →
                    ∀ (CX δcnt ε₀ : ℝ),
                      let rs := rStar cT cstar γ h
                      let Y := fun ω ↦ rootLevelMaximum M V l L (rootLevelFar V l Q) ω ^ (1 / 2 : ℝ) +
                        rootLevelMaximum M V l L (rootLevelNear V l Q) ω ^ (1 / 2 : ℝ)
                      ∃ (ι : Type) (hι : Countable ι),
                        let : Countable ι := hι
                        ∃ E : RootExpansion M M.nu γ (fun k ↦ Annealed.sigmaBar M k)
                            CX δcnt ε₀ h T V cV s₀ rs ι Y,
                          (∀ j, (E.index j).rate = 0 ∧
                            ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (C C_Q * (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8)) := by
  have H := root_testLevel_expansion_of_one_le d hd cstar κ hcstar hκ Nstar s₀ hs₀ cT hcT Ct hCt
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
