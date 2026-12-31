module

public import AnomalousScaling.Prelim.CountGeo.ShellFields
public import AnomalousScaling.Prelim.CountGeo.SkewSize
public import AnomalousScaling.Prelim.CountGeo.Variables
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge

/-!
# The shells above the scale of a Whitney cube against `Ψ_l`

AZ, proof of Lemma `l.pre.count`, Step 2 (`sections/05-preliminaries.tex:259-262`): for
`Q = y + □_{l'}` inside `U_l(x)` and `σ^{-1} ≤ C_σ √γ 3^{-γl'}` (which `(e.pre.ratio)` gives for
`σ = σ̄_{l'-2}`), `‖K‖_(l') ≤ C 3^{s(l-l')} Ψ_l^{1/2}` and
`σ^{-1}|H_Q| ≤ C 3^{2s(l-l')} Ψ_l^{1/2}`, by the Cauchy--Schwarz inequality against the weights of
`Ψ_l`. The lemmas with the suffix `_s` hold for every exponent `0 < s ≤ 1/4`; AZ's are the case
`s = 2^{-8}`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents
  (frozen_matrixDerivativeNorm_eq frozen_matrixSecondDerivativeNorm_eq)
open Homogenization.Book.Ch02 (matrixNorm matrixOperatorNorm matrixOperatorNorm_nonneg)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem sum_le_of_geometric {F : Finset ℤ} {k₀ : ℤ} (hF : ∀ k ∈ F, k₀ ≤ k) {f : ℤ → ℝ}
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ k ∈ F, f k ≤ A * ρ ^ (k - k₀).toNat) : ∑ k ∈ F, f k ≤ A * (1 - ρ)⁻¹ := by
  classical
  have hinj : Set.InjOn (fun k : ℤ ↦ (k - k₀).toNat) F := fun a ha b hb hab ↦ by
    have := hF a ha
    have := hF b hb
    simp only at hab
    lia
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_image (f := fun n ↦ ρ ^ n) hinj]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [← tsum_geometric_of_lt_one hρ0 hρ]
  exact (summable_geometric_of_lt_one hρ0 hρ).sum_le_tsum _ fun n _ ↦ pow_nonneg hρ0 n

theorem three_rpow_le_geometric {a b : ℝ} {n : ℕ} (h : a ≤ b - n / 2) :
    (3 : ℝ) ^ a ≤ (3 : ℝ) ^ b * ((3 : ℝ) ^ (-(1 / 2) : ℝ)) ^ n := by
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add three_pos]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h])

theorem inv_one_sub_three_rpow_le : (1 - (3 : ℝ) ^ (-(1 / 2) : ℝ))⁻¹ ≤ 3 := by
  have h : (3 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2 / 3 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      inv_le_comm₀ (Real.sqrt_pos.2 three_pos) (by norm_num)]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  rw [inv_le_comm₀ (by linarith only [h]) three_pos]
  linarith only [h]

theorem sq_three_rpow (e : ℝ) : ((3 : ℝ) ^ e) ^ 2 = (3 : ℝ) ^ (2 * e) := by
  rw [← Real.rpow_mul_natCast (by norm_num), mul_comm]
  norm_num

/-! ### Real bounds when `Ψ_l` is finite -/

/-- If `Ψ_l < ∞`, the `ζ_{l,k}` are real numbers `ζ k` which bound the shells on `U_l(x)` and
satisfy the Cauchy--Schwarz inequality against the weights of `Ψ_l` (exponent `s`). -/
theorem exists_countZeta_real_s (s : ℝ) {γ : ℝ} (hγ : 0 < γ) (T : Finset ℤ)
    (ω : ℤ → ShellField d) (x : Vec d) (l : ℤ) (htop : countPsiS s γ T ω x l ≠ ∞) :
    ∃ ζ : ℤ → ℝ, (∀ k, 0 ≤ ζ k) ∧
      (∀ k, ∀ z ∈ cube (pathCentre T l x) l,
        matrixOperatorNorm (ω k z) ≤ (3 : ℝ) ^ (γ * k) * ζ k ∧
        ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) z) ≤
          (3 : ℝ) ^ (γ * k - k) * ζ k ∧
        ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) z) ≤
          (3 : ℝ) ^ (γ * k - 2 * k) * ζ k) ∧
      ∀ (F : Finset ℤ) (c : ℤ → ℝ) (B : ℝ), 0 ≤ B →
        ∑ k ∈ F, c k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤ B ^ 2 →
        Real.sqrt γ * ∑ k ∈ F, c k * ζ k ≤ B * Real.sqrt (countPsiS s γ T ω x l).toReal := by
  set w : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (-(2 * s * |(l : ℝ) - k|)) with hw
  have hw0 : ∀ k, 0 < w k := fun k ↦ Real.rpow_pos_of_pos three_pos _
  have hγ0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.2 hγ).ne'
  have hsum : ∑' k : ℤ, ENNReal.ofReal (w k) * countZeta γ T ω x l k ^ 2 ≠ ∞ := fun h ↦
    htop (by rw [countPsiS, h, ENNReal.mul_top hγ0])
  have hzfin : ∀ k, countZeta γ T ω x l k ≠ ∞ := fun k h ↦ by
    refine ENNReal.ne_top_of_tsum_ne_top hsum k ?_
    rw [h, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hw0 k)).ne']
  set ζ : ℤ → ℝ := fun k ↦ (countZeta γ T ω x l k).toReal with hζ
  have hζ0 : ∀ k, 0 ≤ ζ k := fun k ↦ ENNReal.toReal_nonneg
  set P : ℝ := (countPsiS s γ T ω x l).toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hweighted : ∀ F : Finset ℤ, ∑ k ∈ F, w k * ζ k ^ 2 ≤ P / γ := fun F ↦ by
    rw [le_div_iff₀ hγ, mul_comm, hP, countPsiS, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le]
    refine mul_le_mul_of_nonneg_left ?_ hγ.le
    refine (ENNReal.ofReal_le_iff_le_toReal hsum).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw0 k).le (sq_nonneg _)]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_) (ENNReal.sum_le_tsum F)
    rw [ENNReal.ofReal_mul (hw0 k).le, ENNReal.ofReal_pow (hζ0 k), hζ,
      ENNReal.ofReal_toReal (hzfin k)]
  -- Cauchy--Schwarz against the weights of `Ψ_l`
  have hCS : ∀ (F : Finset ℤ) (c : ℤ → ℝ) (B : ℝ), 0 ≤ B →
      ∑ k ∈ F, c k ^ 2 * (w k)⁻¹ ≤ B ^ 2 →
      Real.sqrt γ * ∑ k ∈ F, c k * ζ k ≤ B * Real.sqrt P := by
    intro F c B hB hc
    have h := Real.sum_mul_le_sqrt_mul_sqrt F (fun k ↦ c k * Real.sqrt (w k)⁻¹)
      (fun k ↦ Real.sqrt (w k) * ζ k)
    have h1 : ∀ k, c k * Real.sqrt (w k)⁻¹ * (Real.sqrt (w k) * ζ k) = c k * ζ k := fun k ↦ by
      rw [Real.sqrt_inv, mul_assoc, inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hw0 k)).ne']
    have h2 : ∀ k, (c k * Real.sqrt (w k)⁻¹) ^ 2 = c k ^ 2 * (w k)⁻¹ := fun k ↦ by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 (hw0 k).le)]
    have h3 : ∀ k, (Real.sqrt (w k) * ζ k) ^ 2 = w k * ζ k ^ 2 := fun k ↦ by
      rw [mul_pow, Real.sq_sqrt (hw0 k).le]
    simp only [h1, h2, h3] at h
    have h4 : Real.sqrt (∑ k ∈ F, c k ^ 2 * (w k)⁻¹) ≤ B := by
      rw [← Real.sqrt_sq hB]
      exact Real.sqrt_le_sqrt hc
    have h5 := Real.sqrt_le_sqrt (hweighted F)
    rw [Real.sqrt_div hP0] at h5
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul h4 h5 (Real.sqrt_nonneg _) hB))
      (Real.sqrt_nonneg γ)).trans_eq ?_
    rw [mul_left_comm, mul_div_cancel₀ _ (Real.sqrt_pos.2 hγ).ne']
  have hwinv : ∀ k : ℤ, (w k)⁻¹ = (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) := fun k ↦ by
    rw [hw]
    simp only
    rw [Real.rpow_neg (by norm_num), inv_inv]
  have hshell : ∀ (k : ℤ), ∀ z ∈ cube (pathCentre T l x) l,
      matrixOperatorNorm (ω k z) ≤ (3 : ℝ) ^ (γ * k) * ζ k ∧
      ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) z) ≤
        (3 : ℝ) ^ (γ * k - k) * ζ k ∧
      ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) z) ≤
        (3 : ℝ) ^ (γ * k - 2 * k) * ζ k := fun k z hz ↦
    countShellSup_bounds (hζ0 k) (ENNReal.ofReal_toReal (hzfin k)).ge hz
  refine ⟨ζ, hζ0, hshell, fun F c B hB hc ↦ hCS F c B hB ?_⟩
  simpa only [hwinv] using hc


/-! ### The two sums -/

theorem countK_sum_le_s (s : ℝ) {γ P : ℝ} (hγ : 0 < γ) (hs : s ≤ 1 / 4) (hγs : γ ≤ s) {l l' : ℤ} (hl : l' ≤ l)
    (m : ℤ) {ζ : ℤ → ℝ} (hζ0 : ∀ k, 0 ≤ ζ k)
    (hCS : ∀ (F : Finset ℤ) (c : ℤ → ℝ) (B : ℝ), 0 ≤ B →
      ∑ k ∈ F, c k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤ B ^ 2 →
      Real.sqrt γ * ∑ k ∈ F, c k * ζ k ≤ B * Real.sqrt P) :
    Real.sqrt γ * ((3 : ℝ) ^ (-(γ * l')) *
        ((3 : ℝ) ^ l' * ∑ k ∈ Finset.Ioc (l' - 2) m, (3 : ℝ) ^ (γ * k - k) * ζ k +
          (3 : ℝ) ^ (2 * l') * ∑ k ∈ Finset.Ioc (l' - 2) m, (3 : ℝ) ^ (γ * k - 2 * k) * ζ k)) ≤
      42 * (3 : ℝ) ^ (s * ((l : ℝ) - l')) * Real.sqrt P := by
  have hn : (0 : ℝ) ≤ (l : ℝ) - l' := sub_nonneg.2 (Int.cast_le.2 hl)
  set F := Finset.Ioc (l' - 2) m with hF
  set c : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (-(((k : ℝ) - l') / 2)) with hc
  have hterm : ∀ k ∈ F, (3 : ℝ) ^ (-(γ * l')) * ((3 : ℝ) ^ l' * ((3 : ℝ) ^ (γ * k - k) * ζ k) +
      (3 : ℝ) ^ (2 * l') * ((3 : ℝ) ^ (γ * k - 2 * k) * ζ k)) ≤ 7 * (c k * ζ k) := by
    intro k hk
    have hkl : (-1 : ℝ) ≤ (k : ℝ) - l' := by
      have := (Finset.mem_Ioc.1 hk).1
      have h : l' - 1 ≤ k := by lia
      have := Int.cast_le (R := ℝ).2 h
      push_cast at this
      linarith only [this]
    have key : ∀ e t : ℝ, e ≤ γ * ((k : ℝ) - l') - ((k : ℝ) - l') + t →
        (3 : ℝ) ^ e ≤ (3 : ℝ) ^ t * (3 : ℝ) ^ (1 / 2 : ℝ) * c k := fun e t he ↦ by
      rw [hc]
      simp only
      rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := mul_le_mul_of_nonneg_left hkl (show 0 ≤ 1 / 2 - γ by linarith only [hγs, hs])
      linarith only [he, this, hγ]
    have e1 : (3 : ℝ) ^ (-(γ * l')) * ((3 : ℝ) ^ l' * (3 : ℝ) ^ (γ * k - k)) ≤
        (3 : ℝ) ^ (0 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) * c k := by
      rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      exact key _ _ (by linarith only)
    have e2 : (3 : ℝ) ^ (-(γ * l')) * ((3 : ℝ) ^ (2 * l') * (3 : ℝ) ^ (γ * k - 2 * k)) ≤
        (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) * c k := by
      rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      refine key _ _ ?_
      push_cast
      linarith only [hkl]
    rw [Real.rpow_zero, one_mul] at e1
    rw [Real.rpow_one] at e2
    have hsmall : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 7 / 4 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
      norm_num
    have hck : 0 ≤ c k := Real.rpow_nonneg (by norm_num) _
    have hsum := mul_le_mul_of_nonneg_right (add_le_add e1 e2) (hζ0 k)
    have h8 := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hck (hζ0 k))
    linear_combination hsum + 4 * h8
  have hR : (3 : ℝ) ^ (-(γ * l')) *
      ((3 : ℝ) ^ l' * ∑ k ∈ F, (3 : ℝ) ^ (γ * k - k) * ζ k +
        (3 : ℝ) ^ (2 * l') * ∑ k ∈ F, (3 : ℝ) ^ (γ * k - 2 * k) * ζ k) ≤
      7 * ∑ k ∈ F, c k * ζ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hB : ∑ k ∈ F, c k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤
      (6 * (3 : ℝ) ^ (s * ((l : ℝ) - l'))) ^ 2 := by
    have hterm' : ∀ k ∈ F, c k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤
        (3 : ℝ) ^ (2 * (s * ((l : ℝ) - l')) + 2) *
          ((3 : ℝ) ^ (-(1 / 2) : ℝ)) ^ (k - (l' - 1)).toNat := by
      intro k hk
      have hk1 : l' - 1 ≤ k := by
        have := (Finset.mem_Ioc.1 hk).1
        lia
      have hcast : (((k - (l' - 1)).toNat : ℕ) : ℝ) = (k : ℝ) - l' + 1 := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hk1)]
        push_cast
        ring
      have hkl : (0 : ℝ) ≤ (k : ℝ) - l' + 1 := hcast ▸ Nat.cast_nonneg _
      have habs : |(l : ℝ) - k| ≤ ((l : ℝ) - l') + ((k : ℝ) - l') + 2 :=
        abs_le.2 ⟨by linarith only [hn], by linarith only [hkl]⟩
      rw [hc]
      simp only
      rw [sq_three_rpow, ← Real.rpow_add three_pos]
      refine three_rpow_le_geometric ?_
      rw [hcast]
      linarith only [mul_le_mul_of_nonneg_left habs (show 0 ≤ 2 * s by linarith only [hγ, hγs]),
        mul_nonneg (show 0 ≤ 1 / 2 - 2 * s by linarith only [hs]) hkl, hs, hkl]
    refine (sum_le_of_geometric (k₀ := l' - 1) (fun k hk ↦ by
      have := (Finset.mem_Ioc.1 hk).1
      lia) (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) hterm').trans ?_
    rw [mul_pow, sq_three_rpow, Real.rpow_add three_pos, Real.rpow_two]
    have h := mul_le_mul_of_nonneg_left inv_one_sub_three_rpow_le
      (show 0 ≤ (3 : ℝ) ^ (2 * (s * ((l : ℝ) - l'))) * 3 ^ 2 from
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num))
    refine h.trans ?_
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
      (2 * (s * ((l : ℝ) - l')))
    linarith only [this]
  have h := hCS F c _ (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) hB
  refine (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
  ring


theorem countH_sum_le_s (s c : ℝ) {γ P : ℝ} (d : ℕ) (hγ : 0 < γ) (hs : s ≤ 1 / 4) (hγs : γ ≤ s)
    (hc0 : 0 ≤ c) (hc : 3 / (2 * s) ≤ c ^ 2) {l l' : ℤ} (hl : l' ≤ l) (m : ℤ) {ζ : ℤ → ℝ}
    (hCS : ∀ (F : Finset ℤ) (c : ℤ → ℝ) (B : ℝ), 0 ≤ B →
      ∑ k ∈ F, c k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤ B ^ 2 →
      Real.sqrt γ * ∑ k ∈ F, c k * ζ k ≤ B * Real.sqrt P) :
    Real.sqrt γ * ((3 : ℝ) ^ (-(γ * l')) *
        (∑ k ∈ Finset.Ioc (l' - 2) l, (3 : ℝ) ^ (γ * k) * ζ k +
          ∑ k ∈ Finset.Ioc l m, (3 : ℝ) ^ (γ * k - k) * ζ k * (Real.sqrt d * (3 : ℝ) ^ l))) ≤
      (c + 2 * Real.sqrt d) * (3 : ℝ) ^ (2 * s * ((l : ℝ) - l')) * Real.sqrt P := by
  have hn : (0 : ℝ) ≤ (l : ℝ) - l' := sub_nonneg.2 (Int.cast_le.2 hl)
  set F₁ := Finset.Ioc (l' - 2) l with hF₁
  set F₂ := Finset.Ioc l m with hF₂
  set c₁ : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (γ * ((k : ℝ) - l')) with hc₁
  set c₂ : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (γ * ((k : ℝ) - l') - ((k : ℝ) - l)) with hc₂
  have hR : (3 : ℝ) ^ (-(γ * l')) * (∑ k ∈ F₁, (3 : ℝ) ^ (γ * k) * ζ k +
      ∑ k ∈ F₂, (3 : ℝ) ^ (γ * k - k) * ζ k * (Real.sqrt d * (3 : ℝ) ^ l)) =
      ∑ k ∈ F₁, c₁ k * ζ k + Real.sqrt d * ∑ k ∈ F₂, c₂ k * ζ k := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    · rw [← mul_assoc, ← Real.rpow_add three_pos, hc₁]
      simp only
      congr 2
      ring
    · have h : (3 : ℝ) ^ (-(γ * l')) * (3 : ℝ) ^ (γ * k - k) * (3 : ℝ) ^ l = c₂ k := by
        rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos, hc₂]
        simp only
        congr 1
        ring
      rw [← h]
      ring
  set t : ℝ := s * ((l : ℝ) - l') with ht
  have hs0 : 0 < s := hγ.trans_le hγs
  have ht0 : 0 ≤ t := mul_nonneg hs0.le hn
  have h2t : 2 * s * ((l : ℝ) - l') = 2 * t := by rw [ht]; ring
  have h3t : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * t) :=
    Real.one_le_rpow (by norm_num) (by linarith only [ht0])
  have hB1 : ∑ k ∈ F₁, c₁ k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤
      (c * (3 : ℝ) ^ (2 * t)) ^ 2 := by
    have hterm : ∀ k ∈ F₁, c₁ k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤
        (3 : ℝ) ^ (2 * t + 1) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
      have hk1' : (-1 : ℝ) ≤ (k : ℝ) - l' := by
        have h : l' - 1 ≤ k := by lia
        have := Int.cast_le (R := ℝ).2 h
        push_cast at this
        linarith only [this]
      have hk2' : (0 : ℝ) ≤ (l : ℝ) - k := sub_nonneg.2 (Int.cast_le.2 hk2)
      rw [hc₁]
      simp only
      rw [sq_three_rpow, ← Real.rpow_add three_pos, abs_of_nonneg hk2']
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := mul_le_mul_of_nonneg_left hk1' (show 0 ≤ s - γ by linarith only [hγs])
      rw [ht]
      linarith only [this, hγ, hs]
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    have hcard : (F₁.card : ℝ) = (l : ℝ) - l' + 2 := by
      have h : (F₁.card : ℤ) = l - l' + 2 := by
        rw [hF₁, Int.card_Ioc]
        lia
      exact_mod_cast h
    have hlin : (l : ℝ) - l' + 2 ≤ 1 / (2 * s) * (3 : ℝ) ^ (2 * t) := by
      have h1 : 1 + 2 * t ≤ (3 : ℝ) ^ (2 * t) := by
        rw [Real.rpow_def_of_pos three_pos, add_comm]
        refine le_trans ?_ (Real.add_one_le_exp _)
        have hlog : 1 ≤ Real.log 3 := by
          rw [Real.le_log_iff_exp_le three_pos]
          exact Real.exp_one_lt_three.le
        have := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 2 * t by linarith only [ht0])
        linarith only [this]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (2 * s) by positivity)
      have e : 1 / (2 * s) * (1 + 2 * t) = 1 / (2 * s) + ((l : ℝ) - l') := by
        rw [ht]; field_simp
      have h4 : 2 ≤ 1 / (2 * s) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hs]
      linarith only [h2, e, h4]
    rw [nsmul_eq_mul, hcard, Real.rpow_add three_pos, Real.rpow_one]
    refine (mul_le_mul_of_nonneg_right hlin (mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (by norm_num))).trans ?_
    calc 1 / (2 * s) * (3 : ℝ) ^ (2 * t) * ((3 : ℝ) ^ (2 * t) * 3)
        = 3 / (2 * s) * ((3 : ℝ) ^ (2 * t)) ^ 2 := by ring
      _ ≤ c ^ 2 * ((3 : ℝ) ^ (2 * t)) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by ring
  have hB2 : ∑ k ∈ F₂, c₂ k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤
      (2 * (3 : ℝ) ^ (2 * t)) ^ 2 := by
    have hterm : ∀ k ∈ F₂, c₂ k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤
        (3 : ℝ) ^ (2 * t) * ((3 : ℝ) ^ (-(1 / 2) : ℝ)) ^ (k - (l + 1)).toNat := by
      intro k hk
      have hk1 : l + 1 ≤ k := (Finset.mem_Ioc.1 hk).1
      have hcast : (((k - (l + 1)).toNat : ℕ) : ℝ) = (k : ℝ) - l - 1 := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hk1)]
        push_cast
        ring
      have hj : (0 : ℝ) ≤ (k : ℝ) - l - 1 := hcast ▸ Nat.cast_nonneg _
      rw [hc₂]
      simp only
      rw [sq_three_rpow, ← Real.rpow_add three_pos,
        abs_of_nonpos (show (l : ℝ) - k ≤ 0 by linarith only [hj])]
      refine three_rpow_le_geometric ?_
      rw [hcast]
      have h1 := mul_le_mul_of_nonneg_right hγs
        (show 0 ≤ (k : ℝ) - l' by linarith only [hj, hn])
      have h2 : γ * ((k : ℝ) - l') = γ * ((k : ℝ) - l) + γ * ((l : ℝ) - l') := by ring
      rw [ht]
      linarith only [h1, hj, mul_nonneg (show 0 ≤ 1 / 4 - s by linarith only [hs])
        (show 0 ≤ (k : ℝ) - l by linarith only [hj])]
    refine (sum_le_of_geometric (k₀ := l + 1) (fun k hk ↦ (Finset.mem_Ioc.1 hk).1)
      (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) hterm).trans ?_
    refine (mul_le_mul_of_nonneg_left inv_one_sub_three_rpow_le
      (Real.rpow_nonneg (by norm_num) _)).trans ?_
    have := mul_le_mul_of_nonneg_right h3t (show 0 ≤ (3 : ℝ) ^ (2 * t) by linarith only [h3t])
    linear_combination 4 * this + h3t
  have h1 := hCS F₁ c₁ _ (mul_nonneg hc0 (Real.rpow_nonneg (by norm_num) _)) hB1
  have h2 := hCS F₂ c₂ _ (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) hB2
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (d : ℝ))
  have h4 := mul_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (2 * t))
    (Real.sqrt_nonneg P)
  rw [hR, h2t, mul_add, mul_left_comm (Real.sqrt γ) (Real.sqrt d)]
  linarith only [h1, h3, h4]


/-! ### The two bounds -/

/-- **`05:259-262`** for any exponent `0 < s ≤ 1/4`: `‖K‖_(l') ≤ C C_σ 3^{s(l-l')} Ψ_l^{1/2}` and
`σ^{-1}|H_Q| ≤ C C_σ 3^{2s(l-l')} Ψ_l^{1/2}`, with `C` depending only on `d` and `s`. -/
theorem pre_count_shell_bounds_s (d : ℕ) (s : ℝ) (hs0 : 0 < s) (hs : s ≤ 1 / 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, γ ≤ s → ∀ (T : Finset ℤ) (ω : ℤ → ShellField d) (x y : Vec d)
      (l l' m : ℤ), l' ≤ l → cube y l' ⊆ cube (pathCentre T l x) l →
      ∀ σ Cσ : ℝ, 0 < σ → σ⁻¹ ≤ Cσ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * l')) →
        skewSize σ l' (cube y l') (countK ω l' m) ≤
          ENNReal.ofReal (C * Cσ * (3 : ℝ) ^ (s * ((l : ℝ) - l'))) *
            countPsiS s γ T ω x l ^ (1 / 2 : ℝ) ∧
        ENNReal.ofReal (σ⁻¹ *
            matrixNorm (countH ω (cube y l') (cube (pathCentre T l x) l) l' l m)) ≤
          ENNReal.ofReal (C * Cσ * (3 : ℝ) ^ (2 * s * ((l : ℝ) - l'))) *
            countPsiS s γ T ω x l ^ (1 / 2 : ℝ) := by
  refine ⟨42 + 1 / s + 2 * Real.sqrt d, by linarith only [Real.sqrt_nonneg (d : ℝ), one_div_pos.2 hs0],
    fun γ hγs T ω x y l l' m hl hQU σ Cσ hσ hσγ ↦ ?_⟩
  -- `γ > 0` and `C_σ > 0`
  have hpos : 0 < Cσ * Real.sqrt γ :=
    pos_of_mul_pos_left ((inv_pos.2 hσ).trans_le hσγ) (Real.rpow_nonneg (by norm_num) _)
  have hγ : 0 < γ := by
    refine Real.sqrt_pos.1 ((Real.sqrt_nonneg γ).lt_of_ne fun h ↦ ?_)
    rw [← h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hCσ : 0 < Cσ := pos_of_mul_pos_left hpos (Real.sqrt_nonneg _)
  rcases eq_or_ne (countPsiS s γ T ω x l) ∞ with htop | htop
  · have h : ∀ e : ℝ, ENNReal.ofReal ((42 + 1 / s + 2 * Real.sqrt d) * Cσ * (3 : ℝ) ^ e) *
        countPsiS s γ T ω x l ^ (1 / 2 : ℝ) = ∞ := fun e ↦ by
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.2 (mul_pos (mul_pos (by positivity) hCσ)
        (Real.rpow_pos_of_pos three_pos _))).ne'
    exact ⟨(h _).symm ▸ le_top, (h _).symm ▸ le_top⟩
  obtain ⟨ζ, hζ0, hshell, hCS⟩ := exists_countZeta_real_s s hγ T ω x l htop
  set P : ℝ := (countPsiS s γ T ω x l).toReal with hP
  have hPsi : countPsiS s γ T ω x l ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt P) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal htop]
  have hσ' : 0 ≤ σ⁻¹ := (inv_pos.2 hσ).le
  -- the final step, common to both bounds
  have hfinal : ∀ (X C e : ℝ), 0 ≤ X →
      Real.sqrt γ * ((3 : ℝ) ^ (-(γ * l')) * X) ≤ C * (3 : ℝ) ^ e * Real.sqrt P →
      C ≤ 42 + 1 / s + 2 * Real.sqrt d →
      ENNReal.ofReal (σ⁻¹ * X) ≤
        ENNReal.ofReal ((42 + 1 / s + 2 * Real.sqrt d) * Cσ * (3 : ℝ) ^ e) *
          countPsiS s γ T ω x l ^ (1 / 2 : ℝ) := by
    intro X C e hX h hC
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ e := Real.rpow_nonneg (by norm_num) _
    rw [hPsi, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) hCσ.le) h3)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hσγ hX).trans ?_)
    have h' := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC h3)
      (Real.sqrt_nonneg P))
    refine le_of_eq_of_le (show _ = Cσ * (Real.sqrt γ * ((3 : ℝ) ^ (-(γ * l')) * X)) by ring)
      ((mul_le_mul_of_nonneg_left h' hCσ.le).trans_eq (by ring))
  have hsum0 : ∀ (F : Finset ℤ) (e : ℤ → ℝ), 0 ≤ ∑ k ∈ F, (3 : ℝ) ^ e k * ζ k := fun F e ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hζ0 k)
  have hc : 3 / (2 * s) ≤ (1 / s) ^ 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hs0, hs]
  constructor
  · -- the size of `K`
    set F := Finset.Ioc (l' - 2) m with hF
    set α : ℝ := ∑ k ∈ F, (3 : ℝ) ^ (γ * k - k) * ζ k with hα
    set β : ℝ := ∑ k ∈ F, (3 : ℝ) ^ (γ * k - 2 * k) * ζ k with hβ
    have hα0 : 0 ≤ α := hsum0 _ _
    have hβ0 : 0 ≤ β := hsum0 _ _
    have h3l : (0 : ℝ) ≤ (3 : ℝ) ^ l' := zpow_nonneg (by norm_num) _
    have h3l2 : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * l') := zpow_nonneg (by norm_num) _
    have hsize := skewSize_countK_le hσ ω (m := m) (b₁ := fun k ↦ (3 : ℝ) ^ (γ * k - k) * ζ k)
      (b₂ := fun k ↦ (3 : ℝ) ^ (γ * k - 2 * k) * ζ k)
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hζ0 k))
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hζ0 k))
      (fun k _ z hz ↦ (hshell k z (hQU hz)).2.1) (fun k _ z hz ↦ (hshell k z (hQU hz)).2.2)
    exact hsize.trans (hfinal _ 42 _ (add_nonneg (mul_nonneg h3l hα0) (mul_nonneg h3l2 hβ0))
      (countK_sum_le_s s hγ hs hγs hl m hζ0 hCS)
      (by linarith only [Real.sqrt_nonneg (d : ℝ), one_div_pos.2 hs0]))
  · -- the size of `H_Q`
    have hnorm := matrixNorm_countH_le ω (l' := l') (m := m) hQU
      (A := fun k ↦ (3 : ℝ) ^ (γ * k) * ζ k) (B := fun k ↦ (3 : ℝ) ^ (γ * k - k) * ζ k)
      (fun k z hz ↦ (hshell k z hz).1) (fun k z hz ↦ (hshell k z hz).2.1)
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm hσ')).trans
      (hfinal _ (1 / s + 2 * Real.sqrt d) _ (add_nonneg (hsum0 _ _) (Finset.sum_nonneg fun k _ ↦ ?_))
        (countH_sum_le_s s (1 / s) d hγ hs hγs (one_div_pos.2 hs0).le
          hc hl m hCS) (by linarith only))
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hζ0 k))
      (mul_nonneg (Real.sqrt_nonneg _) (zpow_nonneg (by norm_num) _))

/-- **`05:259-262`**: `‖K‖_(l') ≤ C C_σ 3^{s(l-l')} Ψ_l^{1/2}` and
`σ^{-1}|H_Q| ≤ C C_σ 3^{2s(l-l')} Ψ_l^{1/2}`, `s = 2^{-8}`, with `C` depending only on `d`. -/
theorem pre_count_shell_bounds (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, γ ≤ 1 / 256 → ∀ (T : Finset ℤ) (ω : ℤ → ShellField d) (x y : Vec d)
      (l l' m : ℤ), l' ≤ l → cube y l' ⊆ cube (pathCentre T l x) l →
      ∀ σ Cσ : ℝ, 0 < σ → σ⁻¹ ≤ Cσ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * l')) →
        skewSize σ l' (cube y l') (countK ω l' m) ≤
          ENNReal.ofReal (C * Cσ * (3 : ℝ) ^ (1 / 256 * ((l : ℝ) - l'))) *
            countPsi γ T ω x l ^ (1 / 2 : ℝ) ∧
        ENNReal.ofReal (σ⁻¹ *
            matrixNorm (countH ω (cube y l') (cube (pathCentre T l x) l) l' l m)) ≤
          ENNReal.ofReal (C * Cσ * (3 : ℝ) ^ (2 * (1 / 256) * ((l : ℝ) - l'))) *
            countPsi γ T ω x l ^ (1 / 2 : ℝ) :=
  pre_count_shell_bounds_s d (1 / 256) (by norm_num) (by norm_num)

end AnomalousScaling
