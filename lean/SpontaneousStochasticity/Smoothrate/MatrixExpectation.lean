module

public import SpontaneousStochasticity.Smoothrate.PairingExpectation
public import SpontaneousStochasticity.Smoothrate.Mesh
public import SpontaneousStochasticity.Smoothrate.Cells
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The expected sum of the envelopes for the compressed matrix entries -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open Interfaces.Smoothrate
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal BigOperators

/-- The nonnegative matrix envelope, using the normalized indicators of the source. -/
@[expose] noncomputable def smoothrateMatrixEnvelope {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (M : ℕ+) (adjoint : Bool)
    (kappa : ℝ) (hk : 0 ≤ kappa) (i : ℕ) (j : ShellSequence d) : ℝ≥0∞ :=
  let ell := smoothrateMesh d kappa hk i
  ∑ a : Fin d → Fin (3 ^ ell), ∑ b : Fin d → Fin (3 ^ ell),
    operatorPairingEnvelope hg (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)) adjoint ((2 : ℝ) ^ (-(i : ℤ)))
      (operatorCellIndicator M ell b) (operatorCellIndicator M ell a) j

theorem measurable_smoothrateMatrixEnvelope {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (M : ℕ+) (adjoint : Bool)
    (kappa : ℝ) (hk : 0 ≤ kappa) (i : ℕ) :
    Measurable (smoothrateMatrixEnvelope (d := d) hg M adjoint kappa hk i) := by
  unfold smoothrateMatrixEnvelope
  dsimp only
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    measurable_operatorPairingEnvelope hg _ _ _ _ _ _

private theorem matrix_count_weight (d : ℕ) (hd : 0 < d) (M : ℕ+) (kappa : ℝ)
    (hk : 0 ≤ kappa) (i : ℕ) :
    let ell := smoothrateMesh d kappa hk i
    (Fintype.card (Fin d → Fin (3 ^ ell)) : ℝ) ^ 2 *
      ((operatorCellSide M ell) ^ d)⁻¹ * (((2 : ℝ) ^ (-(i : ℤ))) ^ kappa) ≤
        (2 : ℝ) ^ (-kappa * (i : ℝ) / 2) := by
  intro ell
  let r := (3 : ℝ) ^ (M : ℕ)
  let N := (3 : ℝ) ^ ell
  let delta := operatorCellSide M ell
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  have hN : 0 < N := pow_pos zero_lt_three _
  have hδ : 0 < delta := operatorCellSide_pos M ell
  have hcut : (delta ^ d)⁻¹ ≤ N ^ d := by
    have hh : 1 ≤ (N * delta) ^ d := by rw [operatorCellSide_mul]; exact one_le_pow₀ hr
    rw [mul_pow] at hh
    exact (inv_le_iff_one_le_mul₀ (pow_pos hδ _)).mpr (by simpa only [mul_comm] using hh)
  have hcnt : (Fintype.card (Fin d → Fin (3 ^ ell)) : ℝ) = N ^ d := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, N]
  have hscale : (((2 : ℝ) ^ (-(i : ℤ))) ^ kappa) = (2 : ℝ) ^ (-kappa * (i : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring_nf
  let e := kappa * (i : ℝ) / (6 * (d : ℝ))
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc
    _ ≤ (N ^ d) ^ 2 * N ^ d * (2 : ℝ) ^ (-kappa * (i : ℝ)) := by
      rw [hcnt, hscale]
      gcongr
    _ = N ^ (3 * d) * (2 : ℝ) ^ (-kappa * (i : ℝ)) := by
      rw [← pow_mul, ← pow_add, show d * 2 + d = 3 * d by omega]
    _ ≤ ((2 : ℝ) ^ e) ^ (3 * d) * (2 : ℝ) ^ (-kappa * (i : ℝ)) := by
      gcongr
      exact smoothrateMesh_pow_le d kappa hk i
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      dsimp only [e]
      field_simp
      ring

/-- The compression costs the number of ordered pairs of cells times the
square of the indicator normalization. The hypothesis is the statement of `l.strong.rate` (signed
pairing). -/
theorem smoothrateMatrixEnvelope_lintegral_cond
    (h_signed : Interfaces.Strongrate.strongRateSignedPairingStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ kappa : ℝ, ∀ hk : Interfaces.Common.isResolventRateExponent d cstar kappa,
      ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
        ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ 1 / 32), gamma ≤ gamma0 →
          ∀ M : ℕ+, ∃ C : ℝ, 0 < C ∧
            ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
              ∀ (adjoint : Bool) (i : ℕ),
                (∫⁻ j, smoothrateMatrixEnvelope hg M adjoint kappa hk.1.le i j ∂P.toMeasure) ≤
                  ENNReal.ofReal (C * (2 : ℝ) ^ (-kappa * (i : ℝ) / 2)) := by
  let inst : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  intro kappa hk
  obtain ⟨gamma0, hgamma0, hcap, hrate⟩ :=
    operatorPairingEnvelope_lintegral_cond h_signed d hd cstar hcstar kappa hk
  refine ⟨gamma0, hgamma0, hcap, ?_⟩
  intro gamma hg hsmall M
  obtain ⟨C, hC, hbound⟩ := hrate gamma hg hsmall M
  refine ⟨C, hC, ?_⟩
  intro P hP adjoint i
  let ell := smoothrateMesh d kappa hk.1.le i
  let r := (3 : ℝ) ^ (M : ℕ)
  let z : Vec d := 0
  let Q := openCube z r
  let t := (2 : ℝ) ^ (-(i : ℤ))
  let c := ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ)
  let V := Fin d → Fin (3 ^ ell)
  let e (a : V) : KilledBoundedLoad Q :=
    ⟨operatorCellIndicator M ell a, operatorCellIndicator_memLp_top M ell a⟩
  let W (a b : V) := operatorPairingEnvelope hg z r adjoint t (e b).1 (e a).1
  have ht : 0 < t := zpow_pos zero_lt_two _
  have ht₁ : t ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hc : 0 ≤ c := Real.rpow_nonneg (pow_nonneg (operatorCellSide_pos M ell).le _) _
  have hcSq : c * c = ((operatorCellSide M ell) ^ d)⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_add (pow_pos (operatorCellSide_pos M ell) _),
      show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hmeas (a b) : Measurable (W a b) := measurable_operatorPairingEnvelope hg _ _ _ _ _ _
  have hentry (a b) : (∫⁻ j, W a b j ∂P.toMeasure) ≤ ENNReal.ofReal (C * t ^ kappa * c * c) := by
    refine (hbound P hP adjoint t ht ht₁ (e b) (e a)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (operatorCellIndicator_eLpNorm_toReal_le M ell b)
        (mul_nonneg hC.le (Real.rpow_nonneg ht.le _)))
      (operatorCellIndicator_eLpNorm_toReal_le M ell a)
      ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg ht.le _)) hc)
  change (∫⁻ j, ∑ a : V, ∑ b : V, W a b j ∂P.toMeasure) ≤ _
  rw [lintegral_finsetSum _ (fun a _ => Finset.measurable_sum _ fun b _ => hmeas a b)]
  simp_rw [lintegral_finsetSum _ (fun b _ => hmeas _ b)]
  refine (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hentry a b).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcount : ((Fintype.card V : ℝ) ^ 2) * ((operatorCellSide M ell) ^ d)⁻¹ * t ^ kappa ≤
      (2 : ℝ) ^ (-kappa * (i : ℝ) / 2) :=
    matrix_count_weight d (Nat.zero_lt_two.trans_le hd) M kappa hk.1.le i
  calc
    _ = ENNReal.ofReal (C * (((Fintype.card V : ℝ) ^ 2) *
          ((operatorCellSide M ell) ^ d)⁻¹ * t ^ kappa)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      rw [pow_two, ← hcSq]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcount hC.le)

end SpontaneousStochasticity.Smoothrate
