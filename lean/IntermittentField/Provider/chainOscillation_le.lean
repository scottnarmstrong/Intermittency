module

public import AnomalousScaling.SecondOrder.Crude.Chain
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeError
import IntermittentField.Dissipation.Chain.Iteration
import IntermittentField.Dissipation.Chain.Top
import IntermittentField.Dissipation.ChainStep.Comparison
import IntermittentField.Dissipation.ChainStep.Crude

/-! Proof of `IntermittentField.chainOscillation_le`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Lemma 4.5, `e.chain`. -/
theorem chainOscillation_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ (kb : ℕ) (Kb ε : ℝ), 4 ≤ kb ∧ 1 ≤ Kb ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 →
    ∃ γσ : ℝ, 0 < γσ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γσ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
    ∀ n m : ℤ, n + kb + 6 ≤ m → ∀ y ∈ cellIndex d n (m - 2), ∀ ω : ℤ → ShellField d,
      haveI := neZero_of_model M
      let Hb : ℕ := kb + 2
      let Jb : ℤ := m - kb - 3
      let g : ℤ → Vec d := fun i ↦ AnomalousScaling.cubeAverage M.nu_pos m 0 ω
        (cube (latticePt n (SecondOrder.soCentre n (i - 1) y)) (i - 3)) e
      ∀ j : ℤ, n + 3 ≤ j → j ≤ Jb →
        let N : ℤ → ℕ := fun i ↦
          ((Finset.Icc j (i + Hb)).filter fun l ↦ ε < cubeError M m (latticePt n y) l (1 / 32) ω).card
        chainOscillation M m e n y j ω ≤
          ∑ i ∈ Finset.Icc j Jb, (4 : ℝ) ^ (-((i - j : ℤ) : ℝ) / Hb) * (4 * Kb) ^ (4 * N i) *
              Book.Ch02.vecNorm (g i) +
            Real.sqrt d * (3 : ℝ) ^ Hb * Kb * (4 : ℝ) ^ (-((Jb + 1 - j : ℤ) : ℝ) / Hb) *
              (4 * Kb) ^ (4 * N Jb) := by
  classical
  obtain ⟨k, C₀, C₁, C₂, ε₀, hk, hC₀, hC₁, hC₂, hε₀, hε₀one, hcmp⟩ :=
    chainStep_comparison d hd
  let p : ℝ := 1 / (8 * (1 + C₀))
  let ε : ℝ := min ε₀ (p / (16 * (1 + C₁ + C₂)))
  let R : ℝ := (3 : ℝ) ^ (2 + d)
  let K : ℝ := max 1 (max (3 / p) (6 * R / p))
  have hp : 0 < p := by dsimp [p]; positivity
  have hpC₀ : p * C₀ ≤ 1 / 8 := by
    dsimp [p]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only
  have hpone : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one₀ (by positivity)]
    linarith only [hC₀]
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hsmall : ε * (16 * (1 + C₁ + C₂)) ≤ p :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hsmall₁ : C₁ * ε ≤ p / 16 := by
    nlinarith only [hsmall, mul_nonneg hC₂.le hε.le, hε.le]
  have hsmall₂ : C₂ * ε ≤ p / 16 := by
    nlinarith only [hsmall, mul_nonneg hC₁.le hε.le, hε.le]
  have hK : 1 ≤ K := le_max_left _ _
  have hKtop : 3 ≤ K * p := (div_le_iff₀ hp).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hKcrude : 2 * R ≤ K * p :=
    (by linarith only [hR] : 2 * R ≤ 6 * R).trans
      ((div_le_iff₀ hp).mp ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨k, K, ε, hk, hK, hε, hεle.trans hε₀one, ?_⟩
  intro cstar hcstar κ _hκ
  obtain ⟨γσ, hγσ, hcompare⟩ := hcmp cstar hcstar
  refine ⟨γσ, hγσ, ?_⟩
  intro γ hγ hγle M hM hrot e he n m _hnm y hy ω Hb Jb g j hjn hj N
  let _ : NeZero d := neZero_of_model M
  let H : ℤ := (k : ℤ) + 2
  have hH : (Hb : ℤ) = H := by simp only [Hb, H, Nat.cast_add, Nat.cast_ofNat]
  have htop : Jb + H = m - 1 := by dsimp [Jb, H]; omega
  have hJ : Jb + k = m - 3 := by dsimp [Jb]; omega
  have hkZ : (4 : ℤ) ≤ k := by exact_mod_cast hk
  let U := cube (0 : Vec d) m
  let u := TwoLevel.solutionFun U (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0
  let O (i : ℤ) := chainOscillation M m e n y i ω
  -- The comparison uses excess only through scale m - 3.
  let E (i : ℤ) := if i ≤ m - 3 then affineExcess (cube (latticePt n y) i) u else 0
  let Z (i : ℤ) := E i + p * O i
  let f (i : ℤ) := Book.Ch02.vecNorm (g i)
  let bad (i : ℤ) := ε < cubeError M m (latticePt n y) i (1 / 32) ω
  let T : ℝ := Real.sqrt d * (3 : ℝ) ^ Hb * K
  have hT : 0 ≤ T := mul_nonneg (by positivity) (zero_le_one.trans hK)
  have hE (i : ℤ) : 0 ≤ E i := by
    dsimp only [E]
    split_ifs
    · exact affineExcess_nonneg _ _
    · exact le_rfl
  have hO (i : ℤ) : 0 ≤ O i :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hZ (i : ℤ) : 0 ≤ Z i := add_nonneg (hE i) (mul_nonneg hp.le (hO i))
  have hpO (i : ℤ) : p * O i ≤ Z i := le_add_of_nonneg_left (hE i)
  have hEZ (i : ℤ) : E i ≤ Z i := le_add_of_nonneg_right (mul_nonneg hp.le (hO i))
  have hZO (i : ℤ) : Z i ≤ 2 * O i := by
    have hEO : E i ≤ O i := by
      by_cases hi : i ≤ m - 3
      · simpa only [E, ite_eq_left hi] using (chainStep_crude M e n m y hy ω i hi).1
      · simpa only [E, ite_eq_right hi] using hO i
    have hh := mul_le_mul_of_nonneg_right hpone (hO i)
    unfold Z
    linarith only [hEO, hh]
  have hterminal (i : ℤ) (hi : Jb < i) (hi' : i ≤ Jb + H) : Z i / p ≤ T := by
    have hpow : (3 : ℝ) ^ (m - i) ≤ 3 ^ Hb := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have htopO : O i ≤ (3 / 2) * Real.sqrt d * (3 : ℝ) ^ Hb :=
      (chainPath_top_le M e he n m y hy ω i (hi'.trans_eq htop)).trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))
    rw [div_le_iff₀ hp]
    calc
      _ ≤ 2 * ((3 / 2) * Real.sqrt d * (3 : ℝ) ^ Hb) :=
        (hZO i).trans (mul_le_mul_of_nonneg_left htopO (by norm_num))
      _ = Real.sqrt d * (3 : ℝ) ^ Hb * 3 := by ring
      _ ≤ Real.sqrt d * (3 : ℝ) ^ Hb * (K * p) :=
        mul_le_mul_of_nonneg_left hKtop (by positivity)
      _ = T * p := by dsimp only [T]; ring
  have hstep (i : ℤ) (hji : j ≤ i) (hi : i ≤ Jb) :
      ∃ t, i + 2 ≤ t ∧ t ≤ i + H ∧ Z i / p ≤ f i +
        (if bad i ∨ bad (i + 2) ∨ bad (i + k) ∨ bad (i + H) then K else 1 / 4) * (Z t / p) := by
    have him : i ≤ m - 3 := by omega
    by_cases hbad : bad i ∨ bad (i + 2) ∨ bad (i + k) ∨ bad (i + H)
    · refine ⟨i + 2, le_rfl, by omega, ?_⟩
      rw [ite_eq_left hbad, div_le_iff₀ hp]
      have hcrude : O i ≤ R * O (i + 2) := (chainStep_crude M e n m y hy ω i him).2
      calc
        Z i ≤ 2 * (R * O (i + 2)) :=
          (hZO i).trans (mul_le_mul_of_nonneg_left hcrude (by norm_num))
        _ = (2 * R) * O (i + 2) := by ring
        _ ≤ (K * p) * O (i + 2) := mul_le_mul_of_nonneg_right hKcrude (hO _)
        _ ≤ K * Z (i + 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hpO _) (zero_le_one.trans hK)
        _ ≤ _ := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
          exact le_add_of_nonneg_left (mul_nonneg (Book.Ch02.vecNorm_nonneg _) hp.le)
    · have hgood := hbad
      push Not at hgood
      obtain ⟨h₀, h₂, hk', hH'⟩ := hgood
      have hik : i + (k : ℤ) ≤ m - 3 := by omega
      have hosc : O i ≤ f i + C₀ * E i + C₁ * ε * O (i + 2) := by
        simpa only [O, f, E, ite_eq_left him] using
          (hcompare γ hγ hγle M hM hrot e he n m y hy ω ε hε hεle i him
            (le_of_not_gt h₀) (le_of_not_gt h₂)).1 (hjn.trans hji)
      have hdecay : E i ≤ 1 / 16 * E (i + k) + C₂ * ε * O (i + H) := by
        have hshift : i + (k : ℤ) - k = i := by omega
        have hshift' : i + (k : ℤ) + 2 = i + H := by dsimp only [H]; omega
        simpa only [E, ite_eq_left him, ite_eq_left hik, O, hshift, hshift'] using
          (hcompare γ hγ hγle M hM hrot e he n m y hy ω ε hε hεle (i + k) hik
            (le_of_not_gt hk') (by rw [hshift']; exact le_of_not_gt hH')).2
      let S := max (Z (i + 2)) (max (Z (i + k)) (Z (i + H)))
      have hs₂ : Z (i + 2) ≤ S := le_max_left _ _
      have hsk : Z (i + k) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
      have hsH : Z (i + H) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
      have hS : 0 ≤ S := (hZ _).trans hs₂
      have hεO (c : ℝ) (s : ℤ) (hc : c * ε ≤ p / 16) (hs : Z s ≤ S) :
          c * ε * O s ≤ S / 16 := by
        calc
          _ ≤ p / 16 * O s := mul_le_mul_of_nonneg_right hc (hO s)
          _ = (p * O s) / 16 := by ring
          _ ≤ _ := div_le_div_of_nonneg_right ((hpO s).trans hs) (by norm_num)
      have hES : E i ≤ S / 8 := by
        have hh := mul_le_mul_of_nonneg_left ((hEZ _).trans hsk) (by norm_num : (0 : ℝ) ≤ 1 / 16)
        linarith only [hdecay, hh, hεO C₂ (i + H) hsmall₂ hsH]
      have hZS : Z i ≤ p * f i + (1 / 4) * S := by
        have hh := mul_le_mul_of_nonneg_left hosc hp.le
        have hEc := mul_le_mul_of_nonneg_right hpC₀ (hE i)
        have hO' := mul_le_mul_of_nonneg_left (hεO C₁ (i + 2) hsmall₁ hs₂) hp.le
        have hS' := mul_le_mul_of_nonneg_right hpone (div_nonneg hS (by norm_num : (0 : ℝ) ≤ 16))
        unfold Z
        nlinarith only [hh, hEc, hO', hS', hES, hS]
      have hchoose : ∃ t, i + 2 ≤ t ∧ t ≤ i + H ∧ Z t = S := by
        by_cases h₂' : max (Z (i + k)) (Z (i + H)) ≤ Z (i + 2)
        · exact ⟨i + 2, le_rfl, by omega, (max_eq_left h₂').symm⟩
        · have hs : S = max (Z (i + k)) (Z (i + H)) := max_eq_right (le_of_not_ge h₂')
          rcases le_total (Z (i + H)) (Z (i + k)) with h | h
          · exact ⟨i + k, by omega, by omega, (hs.trans (max_eq_left h)).symm⟩
          · exact ⟨i + H, by omega, le_rfl, (hs.trans (max_eq_right h)).symm⟩
      obtain ⟨t, hlt, htu, ht⟩ := hchoose
      refine ⟨t, hlt, htu, ?_⟩
      rw [ite_eq_right hbad, div_le_iff₀ hp, add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne', ht, mul_comm (f i)]
      exact hZS
  have hler := chainPath_iterate (k := (k : ℤ)) (by omega) hj bad hK hT
    (fun i ↦ Z i / p) f (fun i ↦ div_nonneg (hZ i) hp.le)
    (fun _ ↦ Book.Ch02.vecNorm_nonneg _) hterminal hstep
  have hfirst : O j ≤ Z j / p := by
    rw [le_div_iff₀ hp, mul_comm]
    exact hpO _
  refine hfirst.trans (hler.trans_eq ?_)
  have hcast : (Hb : ℤ) = (k : ℤ) + 2 := hH
  simp only [← hcast, Int.cast_natCast, T, f, bad, N, mul_assoc, mul_comm, mul_left_comm]

end

end IntermittentField.Provider
