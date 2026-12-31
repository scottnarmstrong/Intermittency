module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Existence.Cells
import IntermittentField.Exponents.Existence.Core
import IntermittentField.Exponents.Existence.Perp
import IntermittentField.Exponents.Existence.Seq
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Exponents.Conventions.Frob.Zero
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Frozen.log_inviscidStructureFn_sub_le
import IntermittentField.Frozen.inviscidStructureFn_joining
import IntermittentField.Frozen.inviscidStructureFn_two

/-! # Proof of `IntermittentField.exists_inviscidExponent` (Theorem 3.4(b), 08:230-236, 08:271-278)

`ξ₂ = γ` is `inviscidStructureFn_two`; the Fekete limit uses `inviscidStructureFn_joining`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

theorem exists_inviscidExponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∃ Cpγ : ℝ → ℝ,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξ : ℝ → ℝ,
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p → p ≤ pstar →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξ p)) ∧
          ∀ (N : ℤ) (hN : 2 ≤ N),
            N * ξ p * Real.log 3 - Cpγ p * Real.log (N + 2) ≤
              Real.log (inviscidStructureFn M e' p N hN).toReal) ∧
        ConvexOn ℝ (Set.Icc 2 pstar) ξ ∧
        MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 pstar) ∧
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar →
          max (p * γ / 2) (γ * growthExponent d p * (1 - C / h)) ≤ ξ p ∧
          ξ p ≤ γ * growthExponent d p * (1 + C / h)) ∧
        ∀ x : ℝ, 0 < x → x ≤ h ^ (-(1 / 2 : ℝ)) →
          ξ (2 + x) - γ * growthExponent d (2 + x) ≤ C * γ * x * h ^ (-(1 / 2 : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γJ, crgJ, hγJ, hcrgJ, HJ⟩ := IntermittentField.inviscidStructureFn_joining d hd cstar hcstar κ hκ
  obtain ⟨γL, crgL, CL, hγL, hcrgL, hCL, HL⟩ := log_inviscidStructureFn_sub_le d hd cstar hcstar κ hκ
  obtain ⟨γT, hγT, HT⟩ := IntermittentField.inviscidStructureFn_two d hd cstar hcstar
  obtain ⟨γF, hγF, HF⟩ := exconv_frob_zero d hd cstar hcstar
  obtain ⟨γC, hγC, HC⟩ := exexist_cells d hd cstar hcstar
  obtain ⟨γH, hγH, -, HH⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  refine ⟨min γJ (min γL (min γT (min γF (min γC γH)))), min crgJ crgL, 1 + 3 * CL,
    lt_min hγJ (lt_min hγL (lt_min hγT (lt_min hγF (lt_min hγC hγH)))), lt_min hcrgJ hcrgL,
    by positivity, fun γ hγ hle ↦ ?_⟩
  intro h pstar
  have hleJ : γ ≤ γJ := hle.trans (min_le_left _ _)
  have hleL : γ ≤ γL := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleT : γ ≤ γT := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hleF : γ ≤ γF := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hleC : γ ≤ γC := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hleH : γ ≤ γH := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨hh1, -⟩ := HH γ hγ hleH
  obtain ⟨h4J, HJ'⟩ := HJ γ hγ hleJ
  obtain ⟨h4L, HL'⟩ := HL γ hγ hleL
  have hh0 : (0 : ℝ) < h := by linarith
  have hx : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hpJ : pstar ≤ crgJ * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hx
  have hpL : pstar ≤ crgL * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hx
  have h4 : 4 ≤ pstar := by
    change 4 ≤ min crgJ crgL * (γ * h) ^ (-(1 / 2 : ℝ))
    rw [min_mul_of_nonneg _ _ hx]
    exact le_min h4J h4L
  refine ⟨h4, ?_⟩
  have HJc : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∃ Cpγ : ℝ, 0 < Cpγ ∧ ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (Cpγ * ((N₁ + N₂ : ℝ) + 3) ^ (p * (40 + d + γ))) *
            inviscidStructureFn M e' p N₁ h₁ * inviscidStructureFn M e' p N₂ h₂ :=
    fun p hp1 hp2 ↦ HJ' p hp1 (hp2.trans hpJ)
  choose! CJ hCJ0 hCJ using HJc
  refine ⟨fun p ↦ 2 * exexistFeketeC (max (Real.log (CJ p)) 0) (p * (40 + d + γ)),
    fun M hM hrot ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := exexist_unit_vec d hd
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hmom0 : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℕ, 2 ≤ n → 0 < exexistSeq M e₀ p n ∧
      exexistSeq M e₀ p n < ⊤ ∧ |Real.log (exexistSeq M e₀ p n).toReal -
        γ * growthExponent d p * (n - 2) * Real.log 3| ≤
        CL * p * Real.sqrt γ + CL / h * γ * growthExponent d p * (n - 2) := fun p hp1 hp2 ↦
    exexist_seq_moments M e₀ p _ _ _ (fun N hN ↦ HL' M hM hrot e₀ he₀ p hp1 (hp2.trans hpL) N hN)
  have Hp : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∃ L : ℝ, ∀ e : {e : Vec d // Book.Ch02.vecNorm e = 1},
      Tendsto (fun n : ℕ ↦ Real.log (exexistSeq M e.1 p n).toReal / n) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 ≤ n → (n : ℝ) * L - exexistFeketeC (max (Real.log (CJ p)) 0) (p * (40 + d + γ)) *
        Real.log (n + 3) ≤ Real.log (exexistSeq M e.1 p n).toReal := by
    intro p hp1 hp2
    have hp0 : 0 < p := by linarith
    have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
    have hhp : 0 < h := by linarith
    exact exexist_hp M e₀ he₀ (a := γ * growthExponent d p) (E0 := CL * p * Real.sqrt γ)
      (E1 := CL / h * γ * growthExponent d p) (Cp := CJ p) (B := p * (40 + d + γ))
      (D := (d : ℝ) ^ (p / 2)) (by positivity) (by positivity) (by positivity) (hCJ0 p hp1 hp2)
      (by positivity) (Real.rpow_pos_of_pos hdpos _)
      (fun e he N hN ↦ HL' M hM hrot e he p hp1 (hp2.trans hpL) N hN)
      (fun e he ↦ hCJ p hp1 hp2 M hM hrot e he)
      (fun e e' he he' m n hl ↦ (HF γ hγ hleF M hM hrot e' e he' he p hp1 m n hl).1.trans
        (HF γ hγ hleF M hM hrot e' e he' he p hp1 m n hl).2)
  obtain ⟨cγ, Cγ, -, -, HT'⟩ := HT γ hγ hleT
  refine exexist_core M e₀ he₀ (fun p ↦ exexistFeketeC (max (Real.log (CJ p)) 0) (p * (40 + d + γ)))
    hγ hCL.le hh1 h4 (fun p hp1 hp2 ↦ ?_) Hp (fun p hp1 hp2 n hn ↦ ⟨(hmom0 p hp1 hp2 n hn).1,
      (hmom0 p hp1 hp2 n hn).2.1⟩) (fun p hp1 hp2 n hn ↦ (hmom0 p hp1 hp2 n hn).2.2)
    (HC γ hγ hleC M hM hrot e₀) (HT' M hM hrot e₀ he₀).2
  have hp0 : 0 < p := by linarith
  unfold exexistFeketeC
  have : 0 ≤ Real.log (CJ p) ⊔ 0 := le_max_right _ _
  positivity

end

end IntermittentField.Provider
