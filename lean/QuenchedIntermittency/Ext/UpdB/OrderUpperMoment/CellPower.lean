module

public import QuenchedIntermittency.Frozen.Defs.strainProfile
public import IntermittentField.Frozen.Defs.cubeMatrix
import QuenchedIntermittency.Ext.UpdB.OrderActive.Moment
import QuenchedIntermittency.Ext.UpdB.OrderActive.Profile
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockIndependence
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockMeasurable
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Endpoint
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.CellHolder
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.RateMoment
import QuenchedIntermittency.Separation.Background.Errors.Meas

/-! # The moment of the matrix of one cell at the order `λγ^{-1/2}`

Steps 5f–5g of Section 11 (`sections/12-order.tex:226–262`): for the depths `m - n ≥ 5` the `p`-th
moment of `|𝔹_Q ξ|`, `p = λγ^{-1/2}`, is at most `C^p 3^{(1+ε)Υ(λ)(m-n)}`. The constants are chosen
in the order `η`, `C_net`, `L_h`, `L`, `γ`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open QuenchedIntermittency.Separation QuenchedIntermittency.OrderBlock
open QuenchedIntermittency.OrderActive
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

/-- The order `Λγ^{-1/2}` is at least two for `γ ≤ (Λ/2)²`. -/
theorem two_le_order {Λ γ : ℝ} (hΛ : 0 < Λ) (hγ : 0 < γ) (h : γ ≤ (Λ / 2) ^ 2) :
    2 ≤ Λ * γ ^ (-(1 / 2) : ℝ) := by
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have h₁ : Real.sqrt γ ≤ Λ / 2 := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ hs]
  linarith only [h₁]

/-- The charge `Qγ^{-1/2}` is at most `(Cγ)⁻¹` for `γ ≤ (QC)⁻²`. -/
private theorem charge_le_inv {Q C γ : ℝ} (hQ : 0 < Q) (hC : 0 < C) (hγ : 0 < γ)
    (h : γ ≤ ((Q * C)⁻¹) ^ 2) : Q * γ ^ (-(1 / 2) : ℝ) ≤ (C * γ)⁻¹ := by
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have h₁ : Real.sqrt γ ≤ (Q * C)⁻¹ := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_le_iff₀ hs,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have h₂ : Q * C * Real.sqrt γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  calc Q * (C * γ) = Q * C * Real.sqrt γ * Real.sqrt γ := by
        rw [mul_assoc (Q * C), Real.mul_self_sqrt hγ.le]; ring
    _ ≤ 1 * Real.sqrt γ := mul_le_mul_of_nonneg_right h₂ hs.le
    _ = _ := one_mul _

/-- The arithmetic of Step 5g. -/
private theorem prefactor_le {A Cn ε U₀ U p C₀ : ℝ} {L P S : ℕ} {D : ℝ} (hA : 1 ≤ A)
    (hCn : 1 ≤ Cn) (hε : 0 < ε) (hU₀ : 0 < U₀) (hU : U₀ ≤ U) (hp : 1 ≤ p) (hC₀ : 0 ≤ C₀)
    (hLP : L ≤ P) (hD : (S * P : ℕ) ≤ D) (hL : Real.log Cn ≤ ε / 4 * U₀ * Real.log 3 * L) :
    A ^ p * (Cn * (3 : ℝ) ^ ((1 + ε / 4) * U * L)) ^ S *
        Real.exp (ε / 4 * U₀ * Real.log 3 * (P * (S + 2)) + C₀) ≤
      (A * Real.exp (ε / 2 * U₀ * Real.log 3 * P + C₀)) ^ p * (3 : ℝ) ^ ((1 + ε) * U * D) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hA0 : 0 < A := one_pos.trans_le hA
  have hCn0 : 0 < Cn := one_pos.trans_le hCn
  have hU0 : 0 < U := hU₀.trans_le hU
  have hD' : (S : ℝ) * P ≤ D := by exact_mod_cast hD
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hSL : (S : ℝ) * L ≤ D :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hLP) hS0).trans hD'
  have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ S * L).trans hSL
  rw [Real.mul_rpow hA0.le (Real.exp_pos _).le, mul_assoc (A ^ p), mul_assoc (A ^ p)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA0.le _)
  rw [← Real.exp_log hCn0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_add, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  let w := ε / 4 * U₀ * Real.log 3
  have hw : 0 < w := by positivity
  have hwU : w * D ≤ ε / 4 * U * Real.log 3 * D := by simp only [w]; gcongr
  have h₁ : S * Real.log Cn ≤ w * D := by
    calc S * Real.log Cn ≤ S * (w * L) := mul_le_mul_of_nonneg_left hL hS0
      _ = w * (S * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSL hw.le
  have h₂ : S * (Real.log 3 * ((1 + ε / 4) * U * L)) ≤ (1 + ε / 4) * U * Real.log 3 * D := by
    calc _ = (1 + ε / 4) * U * Real.log 3 * (S * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSL (by positivity)
  have h₃ : w * (S * P) ≤ w * D := mul_le_mul_of_nonneg_left hD' hw.le
  have h₄ : 2 * w * P + C₀ ≤ (2 * w * P + C₀) * p := le_mul_of_one_le_right (by positivity) hp
  have h₅ : 0 ≤ ε / 4 * U * Real.log 3 * D := by positivity
  calc _ = S * Real.log Cn + S * (Real.log 3 * ((1 + ε / 4) * U * L)) + w * (S * P) +
        (2 * w * P + C₀) := by simp only [w]; ring
    _ ≤ (2 * w * P + C₀) * p + ((1 + ε / 4) * U * Real.log 3 * D +
        3 * (ε / 4 * U * Real.log 3 * D)) := by linarith only [h₁, h₂, h₃, h₄, h₅, hwU]
    _ = _ := by simp only [w]; ring

/-- **Steps 5f–5g for one cell**: the moment of order `p = λγ^{-1/2}` of `|𝔹_Q ξ|` for the depths
`m - n ≥ 5`. -/
theorem exists_cell_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {ε Λ₀ Λ₁ : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
        let ρ := ShellField.zeroShellLaw M.P
        have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
        ∀ lam ∈ Set.Icc Λ₀ Λ₁, 0 ≤ strainProfile cstar ρ hρ lam ∧
          ∀ (z ξ : Vec d) (n m : ℤ), vecNorm ξ ≤ 1 → cube z (m - 1) ⊆ cube 0 m → n + 5 ≤ m →
          ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube z n) ω) ξ) ^
              (lam * γ ^ (-(1 / 2 : ℝ)))) ∂M.P.toMeasure ≤
            ENNReal.ofReal (C ^ (lam * γ ^ (-(1 / 2 : ℝ))) *
              (3 : ℝ) ^ ((1 + ε) * strainProfile cstar ρ hρ lam * ((m : ℝ) - n))) := by
  have : NeZero d := ⟨by omega⟩
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hΛ₁ : 0 < Λ₁ := hΛ₀.trans_le hΛ
  obtain ⟨U₀, _, hU₀, -, -, hprofile⟩ :=
    exists_activeProfile_orderSlack (d := d) hd cstar hcstar hΛ₀ hΛ hε
  obtain ⟨η, Cn, hη, hCn, hact⟩ := activeBlock_moment_le d hd cstar hcstar Λ₀ Λ₁ (ε / 4) hΛ₀ hΛ
    (by positivity) (by linarith only [hε, hε₁])
  obtain ⟨g, C₇, C₈, C₉, -, hC₇, hC₈, hC₉, hcell⟩ := upperBlock_cell d hd hcstar.1 (Cd := qibCd d)
    qibCd_ge_hundred
  obtain ⟨Cf, γf, hCf, hγf, hfac⟩ := exists_cellFactor_moment_le d hd hcstar.1
  obtain ⟨C₀, hC₀, hexp⟩ := exists_exponent_moment d hd cstar hcstar.1
  have hη0 : 0 < η := hη.1
  have hCf0 : 0 < Cf := one_pos.trans_le hCf
  let Q : ℝ := 2 * ((1 + η) * Λ₁ / η)
  have hQ : 0 < Q := by positivity
  let δ : ℝ := ε / 4 * U₀ * Real.log 3
  have hδ : 0 < δ := by positivity
  obtain ⟨Lh, L₀, hLh, hexp⟩ := hexp Q C₇ δ hQ.le (zero_le_one.trans hC₇) hδ g
  let L : ℕ := max (max 1 L₀) ⌈Real.log Cn / δ⌉₊
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hL₀ : L₀ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hLn : Real.log Cn ≤ δ * L := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  obtain ⟨t₀, C₅, γc, ht₀, ht₁, hC₅, hγc, hcell⟩ := hcell L
  obtain ⟨γop, hγop, hact⟩ := hact L hL₁
  let P : ℕ := L + g + 7
  obtain ⟨γe, hγe, hexp⟩ := hexp L hL₀ t₀ C₅ (P * Real.log C₈) ht₀ ht₁ hC₅
    (mul_nonneg (Nat.cast_nonneg P) (Real.log_nonneg hC₈))
  let A : ℝ := C₉ ^ P * Cf
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC₉) hCf
  let γ₀ : ℝ := min (min (min γf γc) (min γop γe))
    (min (1 / 4) (min ((Λ₀ / 2) ^ 2) (((Q * Cf)⁻¹) ^ 2)))
  have hγ₀ : 0 < γ₀ := lt_min (lt_min (lt_min hγf hγc) (lt_min hγop hγe))
    (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  refine ⟨A * Real.exp (ε / 2 * U₀ * Real.log 3 * P + C₀), γ₀,
    one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by positivity)), hγ₀, ?_⟩
  intro γ hγ hγle M hM hRot ρ hρ lam hlam
  simp only [γ₀, le_min_iff] at hγle
  obtain ⟨⟨⟨hγ₁, hγ₂⟩, hγ₃, hγ₄⟩, hγ₅, hγ₆, hγ₇⟩ := hγle
  have hU := (hprofile γ hγ hγ₅ M hM hRot lam hlam).1
  refine ⟨hU₀.le.trans hU, fun z ξ n m hξ hwin hnm ↦ ?_⟩
  let p : ℝ := lam * γ ^ (-(1 / 2 : ℝ))
  have hγp : 0 < γ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hγ _
  have hp2 : 2 ≤ p := (two_le_order hΛ₀ hγ hγ₆).trans (mul_le_mul_of_nonneg_right hlam.1 hγp.le)
  have hp0 : 0 < p := two_pos.trans_le hp2
  let τ : ℝ := 2 * ((1 + η) * p / η)
  have hτQ : τ ≤ Q * γ ^ (-(1 / 2 : ℝ)) := by
    calc τ = 2 * ((1 + η) * lam / η) * γ ^ (-(1 / 2 : ℝ)) := by simp only [τ, p]; ring
      _ ≤ _ := by simp only [Q]; gcongr; exact hlam.2
  have hτ1 : 1 ≤ τ := by
    have h₁ : p ≤ (1 + η) * p / η := by
      rw [le_div_iff₀ hη0]
      linarith only [hp0]
    linarith only [h₁, hp2]
  let S : ℕ := ((m - 5 - n) / P).toNat
  let l₀ : ℤ := m - 3 - S * P
  have hP0 : (0 : ℤ) < P := by simp only [P]; positivity
  have hS : (S : ℤ) = (m - 5 - n) / P := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hP0.le)
  have hdiv := Int.emod_add_mul_ediv (m - 5 - n) P
  have hmod₁ := Int.emod_nonneg (m - 5 - n) hP0.ne'
  have hmod₂ := Int.emod_lt_of_pos (m - 5 - n) hP0
  rw [← hS, mul_comm] at hdiv
  have hSD : ((S * P : ℕ) : ℝ) ≤ (m : ℝ) - n := by
    have h₁ : ((S * P : ℕ) : ℤ) ≤ m - n := by push_cast; linarith only [hdiv, hmod₁]
    exact_mod_cast h₁
  have hbound := hcell γ M hM hRot hγ₂ z ξ n m l₀ S hξ hwin (sub_add_cancel _ _)
    (by simp only [l₀]; linarith only [hdiv, hmod₁]) (by simp only [l₀]; linarith only [hdiv, hmod₂])
  obtain ⟨hZm, hZ1, hZ⟩ := hfac γ M hM hRot hγ₁ z n m (by omega)
  have hX := hexp γ M hM hRot hγ₄ z l₀ m S (by simp only [l₀, P]; omega) τ
    (zero_le_one.trans hτ1) hτQ
  let F (j : ℕ) (ω : ℤ → ShellField d) : ℝ :=
    matrixOperatorNorm (1 + activeMatrix M L z (l₀ + (j : ℕ) * (P : ℕ)) ω)
  have hN : Measurable fun B : Mat d ↦ matrixOperatorNorm (1 + B) :=
    (ShellField.continuous_matrixOperatorNorm.comp (continuous_const.add continuous_id)).measurable
  have hF (j : ℕ) : Measurable (F j) := hN.comp (measurable_activeMatrix M L z _)
  have hind : iIndepFun F M.P.toMeasure :=
    (iIndepFun_block M L (P := P) (by simp only [P]; omega) z l₀).comp
      (fun _ T ↦ matrixOperatorNorm (1 + T.1)) fun _ ↦ hN.comp measurable_fst
  refine (lintegral_rpow_le_of_le_mul_prod (S := S) (F := F) (Z := cellFactor M z n m)
    (X := fun ω ↦ C₇ * goodBlockRate M (qibCd d) m Lh L g t₀ C₅ z l₀ S ω +
      P * Real.log C₈ * badBlockCount M (qibCd d) Lh L g t₀ z l₀ S ω)
    (D := C₉ ^ P) (N := Cn * (3 : ℝ) ^ ((1 + ε / 4) * strainProfile cstar ρ hρ lam * L))
    hF (fun j ω ↦ matrixOperatorNorm_nonneg _) hind hZm (fun ω ↦ zero_le_one.trans (hZ1 ω))
    (((measurable_goodBlockRate M qibCd_ge_hundred m Lh L g t₀ C₅ z l₀ S).const_mul _).add
      ((measurable_from_nat.comp
        (measurable_badBlockCount M qibCd_ge_hundred Lh L g t₀ z l₀ S)).const_mul _))
    (fun ω ↦ vecNorm_nonneg _) (pow_nonneg (zero_le_one.trans hC₉) _)
    (hbound.mono fun ω hω ↦ hω Lh (by exact_mod_cast hLh) t₀ le_rfl)
    hη0 hp0 (by positivity) hCf0.le (by positivity)
    (fun j ↦ (hact γ hγ hγ₃ M hM hRot _ z lam hlam).2)
    (hZ τ hτ1 (hτQ.trans (charge_le_inv hQ hCf0 hγ hγ₇))) hX).trans ?_
  exact ENNReal.ofReal_le_ofReal (prefactor_le hA hCn hε hU₀ hU (one_le_two.trans hp2) hC₀
    (show L ≤ L + g + 7 by omega) hSD hLn)

end QuenchedIntermittency.OrderMoment
