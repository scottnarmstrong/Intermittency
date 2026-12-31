module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.ladderScale
public import Algsuperdiff.Section4.Support.Events
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Maximal.Pairs.Count
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Integrating the separated pair sum and the nearby remainder. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal BigOperators

namespace AZCondensed.Maximal

/-- Proposition 6.3 (expectation sum). The separated moment bound and the count of candidate pairs
give the expected pair estimate in the ladder indices. -/
theorem maximal_ladder_moment_le_pair_sum_of_inputs (d : ℕ) (K₁ K₂ : ℝ)
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
      (γ p : ℝ), 0 < γ → γ ≤ 1 / 4 → 2 ≤ p →
    ∀ (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ (k : ℕ) (b : Fin (k + 1)),
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let μ := M.P.toMeasure.completion
    let h := blockLength γ
    let g := ladderScale g₀ h
    let R := maximalAverage M n e' obs p
    let S := fun a ↦ observationMoment M n e' obs p (g a) 0
    let A := max 1 (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)))
    let B := max 1 (⨆ a : Fin (k + 1), (S a) ^ (1 / p))
    let z (a : ℕ) := triadicLatticePoint (g a - 2) (d := d)
    let Z (a : ℕ) (j : Fin d → ℤ) (ω : Ω) :=
      (ENNReal.ofReal (latticeAverage (z a j) n (g a - 2)
        (fun y ↦ Book.Ch02.vecNorm (observationVector M n e' obs (z a j) (g a) y ω) ^ p))) ^ (1 / p) +
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-(h : ℝ) / 4)) * R (g a) j ω
    let P (a : ℕ) := {q : (Fin d → ℤ) × (Fin d → ℤ) |
      q.1 ∈ cellIndex d (g a - 2) (g b - 2) ∧ q.2 ∈ cellIndex d (g a - 2) (g b - 2) ∧
      (1 + Real.sqrt d) * (3 : ℝ) ^ g a ≤ ‖z a q.1 - z a q.2‖ ∧
      ‖z a q.1 - z a q.2‖ ≤ (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1)}
    ∀ (D : Ω → ℝ≥0∞)
      (Dchild : ℕ → (Fin d → ℤ) → Ω → ℝ≥0∞),
    let F (a : ℕ) (q : (Fin d → ℤ) × (Fin d → ℤ)) (ω : Ω) :=
      Dchild a q.1 ω * Dchild a q.2 ω * Z a q.1 ω * Z a q.2 ω
    let N := ENNReal.ofReal (K₁ ^ p * (3 : ℝ) ^
      (-(d : ℝ) * (b : ℕ) * h + K₁ * p * Real.sqrt γ * ((g b : ℝ) - n)))
    let W (a : ℕ) := ENNReal.ofReal ((3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a)))
    1 < A →
    A = (∫⁻ ω, (R (g b) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) →
    AEMeasurable D μ →
    (∀ a < (b : ℕ), ∀ q ∈ P a, AEMeasurable (F a q) μ) →
    (∀ᵐ ω : Ω ∂μ, R (g b) 0 ω ^ (2 * p) ≤
      (∑ a ∈ Finset.range (b : ℕ), W a * ∑ᶠ q ∈ P a, F a q ω ^ p) + N * D ω ^ (2 * p)) →
    (∀ a < (b : ℕ), ∀ q ∈ P a,
      (∫⁻ ω, F a q ω ^ p ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (K₂ * (3 : ℝ) ^ (K₂ * Real.sqrt γ * ((g b : ℝ) - g a))) *
          A * (B + ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4)) * A)) →
    (∫⁻ ω, D ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ 2 →
    A ^ (2 * p) ≤ ENNReal.ofReal (C ^ p) * A ^ p *
        (B + ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4)) * A) ^ p *
        (∑ a ∈ Finset.range (b : ℕ), ENNReal.ofReal ((3 : ℝ) ^
          (-(d : ℝ) * ((b : ℕ) - a - 1) * (h : ℝ) +
            C * p * Real.sqrt γ * ((b : ℕ) - a) * (h : ℝ)))) +
      ENNReal.ofReal (C ^ p * (3 : ℝ) ^
        (-(d : ℝ) * (b : ℕ) * h + C * p * Real.sqrt γ * ((b : ℕ) + 1) * (h : ℝ))) := by
  obtain ⟨K₀, hK₀, hcount⟩ := ncard_separated_centre_pairs_le d
  let C := max (4 * K₁) (max 1 K₀ * K₂)
  have hC₁ : 4 * K₁ ≤ C := le_max_left _ _
  have hC₂ : max 1 K₀ * K₂ ≤ C := le_max_right _ _
  have hC : 1 ≤ C := by linarith only [hC₁, hK₁]
  have hK₂C : K₂ ≤ C :=
    (le_mul_of_one_le_left (by linarith : 0 ≤ K₂) (le_max_left 1 K₀)).trans hC₂
  refine ⟨C, hC, ?_⟩
  intro M n e' obs γ p hγ hγ₄ hp g₀ hg₀ hg₁ k b Ω μ h g R S A B z Z P D Dchild F N W hA hb hD hF hpair hsep hDm
  classical
  have hp₀ : 0 < p := by linarith
  have h1p : 0 < 2 * p := by positivity
  have hh : 1 ≤ h := by
    have hg : γ < 1 := by linarith
    have ht : 0 < (3 / 4 : ℝ) * |Real.logb 3 γ| := mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ hg).ne)
    have hhpos : 0 < blockLength γ := Int.ceil_pos.2 ht
    omega
  have hreal : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hg (a : ℕ) (ha : a ≤ b) : g a ≤ g b := by
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ha : (a : ℤ) ≤ b.val) (by omega)) _
  let Y := B + ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4)) * A
  have hfin (a : ℕ) (ha : a < b) : (P a).Finite := by
    have hcard : (cellIndex d (g a - 2) (g b - 2)).ncard ≠ 0 := by
      rw [AZCondensed.Prelim.ncard_cellIndex (sub_le_sub_right (hg a ha.le) 2)]
      positivity
    have hS := Set.finite_of_ncard_ne_zero hcard
    exact (hS.prod hS).subset fun q hq ↦ ⟨hq.1, hq.2.1⟩
  let Q (a : ℕ) (ha : a < b) := (hfin a ha).toFinset
  have hQ (a : ℕ) (ha : a < b) : (↑(Q a ha) : Set ((Fin d → ℤ) × (Fin d → ℤ))) = P a :=
    (hfin a ha).coe_toFinset
  have hQmem {a : ℕ} {ha : a < b} {q : (Fin d → ℤ) × (Fin d → ℤ)}
      (hq : q ∈ Q a ha) : q ∈ P a := by
    rw [← hQ a ha]
    exact hq
  have hQsum (a : ℕ) (ha : a < b) (ω : Ω) :
      (∑ᶠ q ∈ P a, F a q ω ^ p) = ∑ q ∈ Q a ha, F a q ω ^ p := by
    rw [← hQ a ha, finsum_mem_coe_finset]
  have hl (a : ℕ) (ha : a ∈ Finset.range (b : ℕ)) :
      (∫⁻ ω, W a * ∑ᶠ q ∈ P a, F a q ω ^ p ∂μ) ≤
        ENNReal.ofReal (C ^ p) * A ^ p * Y ^ p * ENNReal.ofReal ((3 : ℝ) ^
          (-(d : ℝ) * ((b : ℕ) - a - 1) * (h : ℝ) +
            C * p * Real.sqrt γ * ((b : ℕ) - a) * (h : ℝ))) := by
    have ha' := Finset.mem_range.mp ha
    let r : ℝ := ((g b : ℝ) - g a)
    have hr : 0 ≤ r := sub_nonneg.mpr (by exact_mod_cast hg a ha'.le)
    have hgap : r = (((b : ℕ) : ℝ) - a) * h := by
      dsimp [r, g, ladderScale]
      push_cast
      ring
    let T := ENNReal.ofReal (K₂ * (3 : ℝ) ^ (K₂ * Real.sqrt γ * r))
    have hFq (q) (hq : q ∈ Q a ha') : AEMeasurable (fun ω ↦ F a q ω ^ p) μ :=
      (hF a ha' q (hQmem (ha := ha') hq)).pow_const p
    have hm (q) (hq : q ∈ Q a ha') :
        (∫⁻ ω, F a q ω ^ p ∂μ) ≤ T ^ p * A ^ p * Y ^ p := by
      have hh := ENNReal.rpow_le_rpow (hsep a ha' q (hQmem (ha := ha') hq)) hp₀.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le] at hh
    have hcnt : ((Q a ha').card : ℝ) ≤ K₀ * (3 : ℝ) ^ ((d : ℤ) * (g b - g a)) *
        (3 : ℝ) ^ ((d : ℤ) * h) := by
      have hset : P a ⊆ {q : (Fin d → ℤ) × (Fin d → ℤ) |
        q.1 ∈ cellIndex d (g a - 2) (g b - 2) ∧ q.2 ∈ cellIndex d (g a - 2) (g b - 2) ∧
        ‖z a q.1 - z a q.2‖ ≤ (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1)} :=
        fun q hq ↦ ⟨hq.1, hq.2.1, hq.2.2.2⟩
      have hS : (cellIndex d (g a - 2) (g b - 2)).Finite := by
        apply Set.finite_of_ncard_ne_zero
        rw [AZCondensed.Prelim.ncard_cellIndex (sub_le_sub_right (hg a ha'.le) 2)]
        positivity
      have hlarge : {q : (Fin d → ℤ) × (Fin d → ℤ) |
        q.1 ∈ cellIndex d (g a - 2) (g b - 2) ∧ q.2 ∈ cellIndex d (g a - 2) (g b - 2) ∧
        ‖z a q.1 - z a q.2‖ ≤ (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1)}.Finite :=
        (hS.prod hS).subset fun q hq ↦ ⟨hq.1, hq.2.1⟩
      rw [← Set.ncard_coe_finset, hQ a ha']
      exact (Nat.cast_le.2 (Set.ncard_le_ncard hset hlarge)).trans (hcount γ g₀ a b ha').2.2
    simp_rw [hQsum a ha']
    rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ hFq), lintegral_finsetSum' _ hFq]
    calc
      _ ≤ W a * (∑ _ ∈ Q a ha', T ^ p * A ^ p * Y ^ p) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum hm)
      _ = W a * (Q a ha').card * T ^ p * A ^ p * Y ^ p := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ac_rfl
      _ ≤ _ := by
        have hK : 0 ≤ K₀ := hK₀.le
        have hcoef : K₀ * K₂ ^ p ≤ C ^ p := by
          have hp1 : 1 ≤ p := by linarith
          have h₀ : K₀ ≤ (max 1 K₀) ^ p := (le_max_right _ _).trans (by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_max_left 1 K₀) hp1)
          calc
            _ ≤ (max 1 K₀) ^ p * K₂ ^ p := mul_le_mul_of_nonneg_right h₀ (by positivity)
            _ = (max 1 K₀ * K₂) ^ p := (Real.mul_rpow (by positivity) (by positivity)).symm
            _ ≤ _ := Real.rpow_le_rpow (by positivity) hC₂ hp₀.le
        have hex : -(d : ℝ) * r + (d : ℝ) * h + K₂ * Real.sqrt γ * r * p ≤
            -(d : ℝ) * ((b : ℕ) - a - 1) * (h : ℝ) +
              C * p * Real.sqrt γ * ((b : ℕ) - a) * (h : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hK₂C
            (show 0 ≤ Real.sqrt γ * r * p by positivity)
          rw [hgap] at hm ⊢
          nlinarith only [hm]
        have hwt : W a * (Q a ha').card * T ^ p ≤ ENNReal.ofReal (C ^ p * (3 : ℝ) ^
            (-(d : ℝ) * ((b : ℕ) - a - 1) * (h : ℝ) +
              C * p * Real.sqrt γ * ((b : ℕ) - a) * (h : ℝ))) := by
          dsimp only [W, T]
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          refine (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcnt (by positivity)) (by positivity)).trans ?_
          simp only [← Real.rpow_intCast, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub]
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          calc
            _ = (K₀ * K₂ ^ p) * (3 : ℝ) ^ (-(d : ℝ) * r + (d : ℝ) * h + K₂ * Real.sqrt γ * r * p) := by
              dsimp only [r]
              rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
              have hpow : (3 : ℝ) ^ (-2 * (d : ℝ) * ((g b : ℝ) - g a)) *
                  3 ^ ((d : ℝ) * ((g b : ℝ) - g a)) = 3 ^ (-(d : ℝ) * ((g b : ℝ) - g a)) := by
                rw [← Real.rpow_add (by norm_num)]
                congr 1
                ring
              calc
                _ = (K₀ * K₂ ^ p) * ((3 : ℝ) ^ (-2 * (d : ℝ) * ((g b : ℝ) - g a)) *
                    3 ^ ((d : ℝ) * ((g b : ℝ) - g a))) * 3 ^ ((d : ℝ) * h) *
                      3 ^ (K₂ * Real.sqrt γ * ((g b : ℝ) - g a) * p) := by ring
                _ = _ := by rw [hpow]; ring
            _ ≤ _ := mul_le_mul hcoef (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex)
              (by positivity) (by positivity)
        rw [ENNReal.ofReal_mul (by positivity)] at hwt
        exact (mul_le_mul' (mul_le_mul' hwt le_rfl) le_rfl).trans_eq (by ac_rfl)
  have hnear :
      (∫⁻ ω, N * D ω ^ (2 * p) ∂μ) ≤ ENNReal.ofReal (C ^ p * (3 : ℝ) ^
        (-(d : ℝ) * (b : ℕ) * h + C * p * Real.sqrt γ * ((b : ℕ) + 1) * (h : ℝ))) := by
    have hm := ENNReal.rpow_le_rpow hDm h1p.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel h1p.ne', ENNReal.rpow_one] at hm
    rw [lintegral_const_mul'' _ (hD.pow_const _)]
    refine (mul_le_mul' le_rfl hm).trans ?_
    dsimp only [N]
    rw [← ENNReal.ofReal_ofNat (n := 2),
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) h1p.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hu : (g b : ℝ) - n ≤ 2 * (((b : ℕ) : ℝ) + 1) * h := by
      have hg₁' : (g₀ : ℝ) ≤ (n : ℝ) + h + 1 := by exact_mod_cast hg₁
      dsimp [g, ladderScale]
      push_cast
      have hb₀ : 0 ≤ (b : ℕ) * (h : ℝ) := by positivity
      nlinarith only [hg₁', hreal, hb₀]
    have hex :
        -(d : ℝ) * (b : ℕ) * h + K₁ * p * Real.sqrt γ * ((g b : ℝ) - n) ≤
          -(d : ℝ) * (b : ℕ) * h + C * p * Real.sqrt γ * ((b : ℕ) + 1) * (h : ℝ) := by
      have H := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K₁ * p * Real.sqrt γ)
      have H' := mul_le_mul_of_nonneg_right hC₁ (by positivity :
        0 ≤ p * Real.sqrt γ * (((b : ℕ) : ℝ) + 1) * h)
      have H'' : 0 ≤ K₁ * p * Real.sqrt γ * (((b : ℕ) : ℝ) + 1) * h := by positivity
      nlinarith only [H, H', H'']
    have hpow : (2 : ℝ) ^ (2 * p) = (4 : ℝ) ^ p := by
      rw [Real.rpow_mul (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    rw [hpow]
    calc
      _ = (4 * K₁) ^ p * (3 : ℝ) ^ _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (by positivity) hC₁ hp₀.le)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex) (by positivity) (by positivity)
  have heq : A ^ (2 * p) = ∫⁻ ω, (R (g b) 0 ω) ^ (2 * p) ∂μ := by
    rw [hb, ← ENNReal.rpow_mul, one_div_mul_cancel h1p.ne', ENNReal.rpow_one]
  rw [heq]
  refine (lintegral_mono_ae hpair).trans ?_
  change (∫⁻ ω : Ω, (∑ a ∈ Finset.range (b : ℕ), W a * ∑ᶠ q ∈ P a, F a q ω ^ p) +
    N * D ω ^ (2 * p) ∂μ) ≤ _
  rw [lintegral_add_right' _ ((hD.pow_const _).const_mul _), lintegral_finsetSum']
  · apply add_le_add _ hnear
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hl
  · intro a ha
    have ha' := Finset.mem_range.mp ha
    simp_rw [hQsum a ha']
    exact (Finset.aemeasurable_fun_sum _ (fun q hq ↦ (hF a ha' q (hQmem (ha := ha') hq)).pow_const _)).const_mul _

end AZCondensed.Maximal
