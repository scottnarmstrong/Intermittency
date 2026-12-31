module

public import IntermittentField.Signed.Dual.Calculus
public import IntermittentField.Frozen.Defs.IsSobolevPairing
import IntermittentField.Inviscid.Negative.Reg.Carrier
import IntermittentField.Inviscid.Balance.Flux.Pairing

/-!
# The dual-norm estimate for matrix test functions

`sections/07-inviscid.tex:184, 190–196`. A linear functional `L` on matrix test functions with
`‖L‖_{H^{-s}} < ∞` is bounded by the entrywise `H^s` bounds of a test matrix (`sgpair_bound`); hence it is
Cauchy along sequences converging in `H^s`.
-/

public section

namespace IntermittentField

open MeasureTheory Filter Topology SpontaneousStochasticity MatrixChaos Homogenization
open scoped ENNReal

variable {d : ℕ}

/-- The matrix test functions `C_c^∞(ℝ^d; ℝ^{d×d})`, as in `IsSobolevPairing`. -/
abbrev SgpairTests (d : ℕ) : Type :=
  Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- Scaling a matrix test function scales its entrywise `H^s` bounds. -/
theorem sgpair_hasSobolevNormLE_smul {s : ℝ} {f : Vec d → ℝ} {C : ℝ} (t : ℝ)
    (h : HasSobolevNormLE s f C) : HasSobolevNormLE s (fun y ↦ t * f y) (|t| * C) := by
  simpa using ivreg_hasSobolevNormLE_lin (s := s) (f := f) (g := f) t 0 h h

/-- The dual-norm estimate: if `L` is linear with `‖L‖_{H^{-s}} < ∞` (`s ≥ 0`) and the entries of a test
matrix `Φ` have `H^s` norms at most `C i j`, then `|L Φ| ≤ ‖L‖ (2π)^s (∑ C²)^{1/2}`. -/
theorem sgpair_bound {s : ℝ} (hs : 0 ≤ s) {L : SgpairTests d → ℝ} (hL : IsLinearMap ℝ L)
    (hLb : sobolevNegNorm s L ≠ ⊤) (Φ : SgpairTests d) (C : Fin d → Fin d → ℝ)
    (hC : ∀ i j, HasSobolevNormLE s (fun y : Vec d ↦ Φ i j (WithLp.toLp 2 y)) (C i j)) :
    |L Φ| ≤ (sobolevNegNorm s L).toReal * ((2 * Real.pi) ^ s * Real.sqrt (∑ i, ∑ j, C i j ^ 2)) := by
  set M := (sobolevNegNorm s L).toReal with hM
  set N := (2 * Real.pi) ^ s * Real.sqrt (∑ i, ∑ j, C i j ^ 2) with hN
  have hN0 : 0 ≤ N := by positivity
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have key : ∀ δ : ℝ, 0 < δ → |L Φ| ≤ M * (N + δ) := by
    intro δ hδ
    set t := (N + δ)⁻¹ with ht
    have htp : 0 < t := inv_pos.2 (by positivity)
    have hb : sobolevNormSq s (t • Φ) ≤ 1 := by
      refine (sgdual_testNorm_le hs (t • Φ) (fun i j ↦ |t| * C i j) fun i j ↦ ?_).trans ?_
      · simpa using sgpair_hasSobolevNormLE_smul t (hC i j)
      · rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have : ((2 * Real.pi) ^ s) ^ 2 * ∑ i, ∑ j, (|t| * C i j) ^ 2 = (t * N) ^ 2 := by
          simp only [mul_pow, ← Finset.mul_sum, sq_abs, hN, Real.sq_sqrt
            (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (C i j))]
          ring
        have h3 : t * N ≤ 1 := by
          rw [ht, inv_mul_le_iff₀ (by positivity)]
          linarith
        rw [this]
        exact pow_le_one₀ (by positivity) h3
    have h1 : ‖L (t • Φ)‖ₑ ≤ sobolevNegNorm s L := le_iSup₂_of_le (t • Φ) hb le_rfl
    have h2 : t * |L Φ| ≤ M := by
      rw [hL.map_smul, smul_eq_mul] at h1
      have := ENNReal.toReal_mono hLb h1
      rwa [toReal_enorm, norm_mul, Real.norm_of_nonneg htp.le, Real.norm_eq_abs] at this
    have h4 : |L Φ| ≤ M * (N + δ) := by
      rw [ht] at h2
      rw [mul_comm]
      rw [inv_mul_le_iff₀ (by positivity)] at h2
      exact h2
    exact h4
  exact le_of_forall_pos_le_add fun ε hε ↦ by
    have := key (ε / (M + 1)) (by positivity)
    nlinarith [div_mul_cancel₀ ε (show M + 1 ≠ 0 by positivity), mul_nonneg hM0 hε.le]

/-- `φ n → g` in `H^s`, componentwise and in SS's `HasSobolevNormLE`: the clause of `IsSobolevPairing`. -/
@[expose] def SgpairApprox (s : ℝ) (φ : ℕ → SgpairTests d) (g : EuclideanSpace ℝ (Fin d) → Mat d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i k, HasSobolevNormLE s
    (fun y : Vec d ↦ φ n i k (WithLp.toLp 2 y) - g (WithLp.toLp 2 y) i k) ε


/-- Two test matrices close to the same `g` in `H^s` have close images under `L`. -/
theorem sgpair_bound_sub {s : ℝ} (hs : 0 ≤ s) {L : SgpairTests d → ℝ} (hL : IsLinearMap ℝ L)
    (hLb : sobolevNegNorm s L ≠ ⊤) {g : EuclideanSpace ℝ (Fin d) → Mat d} {φ ψ : SgpairTests d}
    {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hφ : ∀ i k, HasSobolevNormLE s
      (fun y : Vec d ↦ φ i k (WithLp.toLp 2 y) - g (WithLp.toLp 2 y) i k) ε)
    (hψ : ∀ i k, HasSobolevNormLE s
      (fun y : Vec d ↦ ψ i k (WithLp.toLp 2 y) - g (WithLp.toLp 2 y) i k) ε') :
    |L φ - L ψ| ≤ (sobolevNegNorm s L).toReal * ((2 * Real.pi) ^ s * (d * (ε + ε'))) := by
  have hb i k : HasSobolevNormLE s (fun y : Vec d ↦ (φ - ψ) i k (WithLp.toLp 2 y)) (ε + ε') := by
    have := ivreg_hasSobolevNormLE_lin 1 (-1) (hφ i k) (hψ i k)
    rw [abs_one, abs_neg, abs_one, one_mul, one_mul] at this
    convert this using 2 with y
    simp
  have := sgpair_bound hs hL hLb (φ - ψ) (fun _ _ ↦ ε + ε') hb
  rw [show φ - ψ = φ + (-1 : ℝ) • ψ by simp [sub_eq_add_neg], hL.map_add, hL.map_smul] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rwa [← mul_assoc (d : ℝ) (d : ℝ), ← sq, ← mul_pow, Real.sqrt_sq (by positivity), smul_eq_mul, neg_mul, one_mul,
    ← sub_eq_add_neg] at this

end IntermittentField
