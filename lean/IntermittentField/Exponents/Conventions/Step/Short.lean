module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Conventions.Face
import IntermittentField.Exponents.Conventions.Growth
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Conventions.Step.Mono
import IntermittentField.Exponents.Conventions.Step.Seq
import IntermittentField.Exponents.Conventions.Step.Zero

/-!
# (e.ex.short): the growth of `𝒮⁰_p` over short increments of the depth (08:37-39)

`𝒮⁰_p(J + t) ≤ C_{p,γ} 3^{ξ̄_p t} 𝒮⁰_p(J)` with `ξ̄_p = γ A_d(p)(1 + C/h) < p/2`. Block steps
(`exconv_step_zero`, the factor `3^{γ A h} + D p² γ ≤ 3^{ξ̄ h}` as `p² ≤ 2(d+2) A_d(p)`), monotonicity in the
depth (`exconv_inviscidStructureFn_mono`), the upper bound (`exconv_log_inviscidStructureFn_sub_le`) and the
lower bound `𝒮⁰_p ≥ (3/4)^p` (`exconv_face`) combine in `exconv_short_seq`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- For nonnegative `x`, the power `3 ^ x` is at least `1 + x`. -/
theorem exconv_one_add_le_rpow {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ (3 : ℝ) ^ x := by
  have hlog : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  have := Real.add_one_le_exp (Real.log 3 * x)
  nlinarith


/-- `ξ̄_p < p/2` for `γ ≤ 1/256`, `p ≤ γ^{-1/2}` and `C ≤ h`. -/
private theorem exconv_short_xi {d : ℕ} {γ p C hR : ℝ} (hγ : 0 < γ) (hγ256 : γ ≤ 1 / 256)
    (hp : 2 ≤ p) (hpγ : p ≤ γ ^ (-(1 / 2 : ℝ))) (hCh : C / hR ≤ 1) :
    γ * growthExponent d p * (1 + C / hR) < p / 2 := by
  have hs0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hs2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hs16 : Real.sqrt γ ≤ 1 / 16 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hps : p * Real.sqrt γ ≤ 1 := by
    have hsp : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow] at hpγ
    calc p * Real.sqrt γ ≤ (Real.sqrt γ)⁻¹ * Real.sqrt γ := by gcongr
      _ = 1 := inv_mul_cancel₀ hsp.ne'
  have hγp : γ * p ≤ 1 / 16 := by
    calc γ * p = Real.sqrt γ * (p * Real.sqrt γ) := by nlinarith [hs2]
      _ ≤ 1 / 16 * 1 := by gcongr
      _ = 1 / 16 := by norm_num
  have hAp2 : 2 * ((d : ℝ) + 2) * growthExponent d p = p * (p + d) := by
    unfold growthExponent; field_simp
  have h0 : 0 ≤ γ * growthExponent d p := by unfold growthExponent; positivity
  calc γ * growthExponent d p * (1 + C / hR) ≤ γ * growthExponent d p * 2 := by gcongr; linarith
    _ < p / 2 := by
      have h1 : γ * p * p ≤ 1 / 16 * p := by gcongr
      have h2 : γ * p * d ≤ 1 / 16 * d := by gcongr
      have key : γ * growthExponent d p * 2 * (2 * ((d : ℝ) + 2)) < p / 2 * (2 * ((d : ℝ) + 2)) := by
        have : γ * growthExponent d p * 2 * (2 * ((d : ℝ) + 2)) = 2 * (γ * p * p + γ * p * d) := by
          rw [show γ * growthExponent d p * 2 * (2 * ((d : ℝ) + 2)) =
            2 * γ * (2 * ((d : ℝ) + 2) * growthExponent d p) by ring, hAp2]
          ring
        rw [this]
        nlinarith [(by positivity : (0 : ℝ) ≤ d)]
      exact lt_of_mul_lt_mul_right key (by positivity)

/-- The block factor `3^{γ A h} + D p² γ ≤ 3^{ξ̄ h}` as `p² ≤ 2(d+2) A_d(p)`. -/
private theorem exconv_short_rho {d : ℕ} {γ p D hR : ℝ} (hγ : 0 < γ) (hp : 2 ≤ p) (hD : 0 < D)
    (hh0 : 0 < hR) :
    (3 : ℝ) ^ (γ * growthExponent d p * hR) + D * p ^ 2 * γ ≤
      (3 : ℝ) ^ (γ * growthExponent d p * (1 + 2 * ((d : ℝ) + 2) * D / hR) * hR) := by
  have hA0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hAp : p ^ 2 ≤ 2 * ((d : ℝ) + 2) * growthExponent d p := by
    have : 2 * ((d : ℝ) + 2) * growthExponent d p = p * (p + d) := by
      unfold growthExponent; field_simp
    rw [this]
    nlinarith [(by positivity : (0 : ℝ) ≤ p * d)]
  set A := growthExponent d p with hA
  have hξh : γ * A * (1 + 2 * ((d : ℝ) + 2) * D / hR) * hR =
      γ * A * hR + γ * A * (2 * ((d : ℝ) + 2) * D) := by
    field_simp
  have h1 := exconv_one_add_le_rpow (show 0 ≤ γ * A * (2 * ((d : ℝ) + 2) * D) by positivity)
  have h2 : 1 ≤ (3 : ℝ) ^ (γ * A * hR) := Real.one_le_rpow (by norm_num) (by positivity)
  have h3 : D * p ^ 2 * γ ≤ γ * A * (2 * ((d : ℝ) + 2) * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hAp (mul_nonneg hγ.le hD.le)]
  rw [hξh, Real.rpow_add (by norm_num)]
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (3 : ℝ) ^ (γ * A * hR))
  have h5 : γ * A * (2 * ((d : ℝ) + 2) * D) ≤ (3 : ℝ) ^ (γ * A * hR) * (γ * A * (2 * ((d : ℝ) + 2) * D)) :=
    le_mul_of_one_le_left (by positivity) h2
  linarith [mul_add ((3 : ℝ) ^ (γ * A * hR)) 1 (γ * A * (2 * ((d : ℝ) + 2) * D))]

/-- (e.ex.short) (08:37-39), with `ξ̄_p = γ A_d(p) (1 + C/h)`, `h = blockLength κ γ`. -/
theorem exconv_short (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      γ * growthExponent d p * (1 + C / blockLength κ γ) < p / 2 ∧
      ∃ Cp : ℝ, 0 < Cp ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (J : ℤ) (hJ : 2 ≤ J) (t : ℕ),
        0 < inviscidStructureFn M e' p J hJ ∧ inviscidStructureFn M e' p J hJ < ⊤ ∧
        (inviscidStructureFn M e' p (J + t) (by omega)).toReal ≤
          Cp * (3 : ℝ) ^ (γ * growthExponent d p * (1 + C / blockLength κ γ) * t) *
            (inviscidStructureFn M e' p J hJ).toReal := by
  obtain ⟨γ₁, crg₁, D, hγ₁, hcrg₁, hD, j₁, hj₁, H1⟩ := exconv_step_zero d hd cstar hcstar κ hκ
  obtain ⟨γ₂, crg₂, C₂, hγ₂, hcrg₂, hC₂, H2⟩ := exconv_log_inviscidStructureFn_sub_le d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, H3⟩ := exconv_inviscidStructureFn_mono d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H4⟩ := exconv_face d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, hγ₅', HT⟩ := exconv_blockLength_threshold hκ.1 (max 1 (2 * ((d : ℝ) + 2) * D))
    (c := 1) one_pos
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) γ₅, min (min crg₁ crg₂) 1, 2 * ((d : ℝ) + 2) * D,
    lt_min (lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄)) hγ₅, lt_min (lt_min hcrg₁ hcrg₂) one_pos,
    by positivity, fun γ hγ hle p hp hpc ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hγ1, hγ2⟩, hγ3, hγ4⟩, hγ5⟩ := hle
  have hγ256 : γ ≤ 1 / 256 := hγ5.trans hγ₅'
  obtain ⟨hhC, -⟩ := HT γ hγ hγ5
  set hR : ℝ := (blockLength κ γ : ℝ) with hhR
  have hh1 : 1 ≤ hR := (le_max_left _ _).trans hhC
  have hhC' : 2 * ((d : ℝ) + 2) * D ≤ hR := (le_max_right _ _).trans hhC
  have hh0 : 0 < hR := by linarith
  have hγh0 : 0 < γ * hR := by positivity
  have hpc1 : p ≤ crg₁ * (γ * hR) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (Real.rpow_nonneg hγh0.le _))
  have hpc2 : p ≤ crg₂ * (γ * hR) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      (Real.rpow_nonneg hγh0.le _))
  have hpγ : p ≤ γ ^ (-(1 / 2 : ℝ)) := by
    refine hpc.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hγh0.le _)).trans ?_)
    rw [one_mul]
    exact Real.rpow_le_rpow_of_nonpos hγ (by nlinarith) (by norm_num)
  have hCh : 2 * ((d : ℝ) + 2) * D / hR ≤ 1 := (div_le_one hh0).2 hhC'
  have hξ := exconv_short_xi (d := d) hγ hγ256 hp hpγ hCh
  have hρ := exconv_short_rho (d := d) (p := p) hγ hp hD hh0
  have hbl : (0 : ℤ) ≤ blockLength κ γ := by
    have : (1 : ℝ) ≤ (blockLength κ γ : ℝ) := hh1
    have : (1 : ℤ) ≤ blockLength κ γ := by exact_mod_cast this
    omega
  set h : ℕ := (blockLength κ γ).toNat with hhd
  have hhcast : (h : ℝ) = hR := by rw [hhR]; exact_mod_cast Int.toNat_of_nonneg hbl
  have hhpos : 0 < h := by
    have : (0 : ℝ) < h := by rw [hhcast]; exact hh0
    exact_mod_cast this
  set A := growthExponent d p with hA
  set K₀ : ℕ := (j₁ - 1) * h with hK₀
  set ξ : ℝ := γ * A * (1 + 2 * ((d : ℝ) + 2) * D / hR) with hξd
  have hξ0 : 0 ≤ ξ := by
    have : 0 ≤ A := by rw [hA]; unfold growthExponent; positivity
    positivity
  set B₀ : ℝ := Real.exp (γ * A * K₀ * Real.log 3 + C₂ * p * Real.sqrt γ + C₂ / hR * γ * A * K₀) with hB₀
  set lo : ℝ := (3 / 4 : ℝ) ^ p with hlod
  have hlo : 0 < lo := by positivity
  refine ⟨hξ, (3 : ℝ) ^ (ξ * hR) * max 1 (B₀ / lo),
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (lt_max_of_lt_left one_pos),
    fun M hM hrot e' he J hJ t ↦ ?_⟩
  have hcongr : ∀ (a b : ℤ) (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
      inviscidStructureFn M e' p a ha = inviscidStructureFn M e' p b hb := by
    rintro a b rfl _ _
    rfl
  have hmom := H2 γ hγ hγ2 |>.2 M hM hrot e' he p hp hpc2
  have hfin : ∀ g : ℕ, 0 < inviscidStructureFn M e' p (2 + (g : ℤ)) (by omega) ∧
      inviscidStructureFn M e' p (2 + (g : ℤ)) (by omega) < ⊤ := fun g ↦
    ⟨(hmom (2 + g) (by omega)).1, (hmom (2 + g) (by omega)).2.1⟩
  set U : ℕ → ℝ := fun g ↦ (inviscidStructureFn M e' p (2 + (g : ℤ)) (by omega)).toReal with hU
  have hUmono : Monotone U := by
    refine monotone_nat_of_le_succ fun g ↦ ENNReal.toReal_mono (hfin (g + 1)).2.ne ?_
    have := H3 γ hγ hγ3 M hM hrot e' he p hp (2 + (g : ℤ)) (by omega)
    rw [hcongr (2 + ((g + 1 : ℕ) : ℤ)) (2 + (g : ℤ) + 1) (by push_cast; ring) _ (by omega)]
    exact this
  have hlow : ∀ g, lo ≤ U g := fun g ↦
    (ENNReal.ofReal_le_iff_le_toReal (hfin g).2.ne).1
      ((H4 γ hγ hγ4 M hM hrot e' he p hp).2 (2 + (g : ℤ)) (by omega))
  have hstep : ∀ g, K₀ ≤ g → U (g + h) ≤ (3 : ℝ) ^ (ξ * h) * U g := fun g hg ↦ by
    have := (H1 γ hγ hγ1 M hM hrot e' he p hp hpc1 g hg).2.2
    rw [hhcast]
    exact this.trans (mul_le_mul_of_nonneg_right hρ ENNReal.toReal_nonneg)
  have hB : U K₀ ≤ B₀ := by
    obtain ⟨-, -, hlog⟩ := hmom (2 + (K₀ : ℤ)) (by omega)
    have hcast : (((2 + (K₀ : ℤ) : ℤ)) : ℝ) - 2 = K₀ := by push_cast; ring
    rw [hcast] at hlog
    have hpos : 0 < U K₀ := ENNReal.toReal_pos (hfin K₀).1.ne' (hfin K₀).2.ne
    show (inviscidStructureFn M e' p (2 + (K₀ : ℤ)) (by omega)).toReal ≤ B₀
    rw [hB₀, ← Real.log_le_iff_le_exp hpos]
    linarith [(abs_le.1 hlog).2]
  have hseq := exconv_short_seq U hUmono hhpos hξ0 hstep hlo hlow hB (J - 2).toNat t
  rw [hhcast] at hseq
  have eJ : inviscidStructureFn M e' p J hJ =
      inviscidStructureFn M e' p (2 + (((J - 2).toNat : ℕ) : ℤ)) (by omega) :=
    hcongr _ _ (by omega) _ _
  have eJt : inviscidStructureFn M e' p (J + t) (by omega) =
      inviscidStructureFn M e' p (2 + (((J - 2).toNat + t : ℕ) : ℤ)) (by omega) :=
    hcongr _ _ (by omega) _ _
  rw [eJ, eJt]
  exact ⟨(hfin _).1, (hfin _).2, hseq⟩

end IntermittentField
