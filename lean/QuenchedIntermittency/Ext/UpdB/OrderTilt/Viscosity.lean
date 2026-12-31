module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Exponents.Conventions.Face
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Ext.UpdB.OrderTilt.BoundedGap

/-! # The choice of the viscosity

Section 11, Step 6b, (e.ord6.nu). At fixed depths the structure functions converge as the viscosity
tends to zero, and the inviscid structure function is nondecreasing in the depth; so for small
viscosity the finitely many structure functions involved are comparable with their limits.
-/

public section

open Filter Topology MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderTilt

/-- (e.ord6.nu). For scales `n + 2 ≤ l ≤ m` there are arbitrarily small `ν > 0` with
`𝒮_p(m; n) ≤ 2 𝒮⁰_p(m - n)`, `𝒮_p(l; n) ≥ ½ 𝒮⁰_p(l - n)`, and `𝒮_p(l'; n) ≤ 2 𝒮_p(l; n)` for every
`l' ∈ [n + 2, l]`. The text has `m = 0`, `n = -M` and `l = -s`. -/
theorem exists_viscosity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p →
      ∀ (m l n : ℤ) (_hln : n + 2 ≤ l) (_hlm : l ≤ m) (ν₀ : ℝ), 0 < ν₀ →
        ∃ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₀ ∧
          let Mν : ABKModel d := { M with nu := ν, nu_pos := hν }
          structureFn Mν e' p m n (by omega) ≤ 2 * inviscidStructureFn M e' p (m - n) (by omega) ∧
          2⁻¹ * inviscidStructureFn M e' p (l - n) (by omega) ≤ structureFn Mν e' p l n (by omega) ∧
          ∀ (l' : ℤ) (_h : n + 2 ≤ l'), l' ≤ l →
            structureFn Mν e' p l' n (by omega) ≤ 2 * structureFn Mν e' p l n (by omega) := by
  obtain ⟨γ₁, hγ₁, hlim⟩ := exconv_limit_of_one_le d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hface⟩ := exconv_face d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hgap⟩ := exists_boundedGap d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, hfin⟩ := inviscidStructureFn_eq d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, ?_⟩
  intro γ hγ hle M hM hRot e' he p hp m l n hln hlm ν₀ hν₀
  have hle₁ : γ ≤ γ₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle₂ : γ ≤ γ₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle₃ : γ ≤ γ₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₄ : γ ≤ γ₄ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp1 : 1 ≤ p := one_le_two.trans hp
  let S (N : ℤ) (hN : 2 ≤ N) := inviscidStructureFn M e' p N hN
  have hpos (N : ℤ) (hN : 2 ≤ N) : 0 < S N hN :=
    (ENNReal.ofReal_pos.2 (by positivity)).trans_le
      ((hface γ hγ hle₂ M hM hRot e' he p hp).2 N hN)
  have hS (N : ℤ) (hN : 2 ≤ N) : S N hN < ⊤ := by
    simpa only [sub_zero] using (hfin γ hγ hle₄ M hM hRot e' he p hp N 0 (by omega)).2
  let F := comap Subtype.val (𝓝[>] (0 : ℝ)) (α := {v : ℝ // 0 < v})
  have hF : F.NeBot := ivlim_neBot
  have ht (k : ℤ) (hk : n + 2 ≤ k) := hlim γ hγ hle₁ M hM hRot e' he p hp1 k n hk
  have hsmall : ∀ᶠ ν : {v : ℝ // 0 < v} in F, ν.1 ≤ ν₀ :=
    tendsto_comap.eventually (mem_of_superset (Ioc_mem_nhdsGT hν₀) fun x hx ↦ hx.2)
  -- multiples of the limits
  have hup (N : ℤ) (hN : 2 ≤ N) {a : ℝ≥0∞} (ha : 1 < a) : S N hN < a * S N hN := by
    simpa only [one_mul] using ENNReal.mul_lt_mul_left (hpos N hN).ne' (hS N hN).ne ha
  have hdown (N : ℤ) (hN : 2 ≤ N) {a : ℝ≥0∞} (ha : a < 1) : a * S N hN < S N hN := by
    simpa only [one_mul] using ENNReal.mul_lt_mul_left (hpos N hN).ne' (hS N hN).ne ha
  have e₁ := (ht m (by omega)).eventually_lt_const (hup (m - n) (by omega) ENNReal.one_lt_two)
  have h23 : (2 / 3 : ℝ≥0∞) < 1 := ENNReal.div_lt_of_lt_mul (by norm_num)
  have h43 : (1 : ℝ≥0∞) < 4 / 3 :=
    (ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have e₂ := (ht l hln).eventually_const_lt (hdown (l - n) (by omega) h23)
  have e₃ : ∀ᶠ ν : {v : ℝ // 0 < v} in F, ∀ i ∈ Finset.Icc (n + 2) l, ∀ hi : n + 2 ≤ i,
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p i n hi ≤
        4 / 3 * S (l - n) (by omega) := by
    refine (Finset.eventually_all _).2 fun i hi ↦ ?_
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.1 hi
    have hmono : S (i - n) (by omega) ≤ S (l - n) (by omega) := by
      refine Eq.trans_le ?_ (hgap γ hγ hle₃ M hM hRot e' he p hp (l - n) (l - i) (by omega)
        (by omega)).1
      simp only [S]
      congr 1
      ring
    filter_upwards [(ht i hi₁).eventually_lt_const
      (hmono.trans_lt (hup (l - n) (by omega) h43))] with ν hν _
    exact hν.le
  obtain ⟨ν, h₀, h₁, h₂, h₃⟩ := (hsmall.and (e₁.and (e₂.and e₃))).exists
  refine ⟨ν.1, ν.2, h₀, h₁.le, ?_, fun l' h' hl' ↦ ?_⟩
  · refine le_trans ?_ h₂.le
    gcongr
    refine (ENNReal.toReal_le_toReal (by simp) (h23.trans ENNReal.one_lt_top).ne).1 ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_div]
    norm_num
  · refine (h₃ l' (Finset.mem_Icc.2 ⟨h', hl'⟩) h').trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h₂.le 2)
    rw [← mul_assoc]
    congr 1
    rw [← mul_div_assoc]
    norm_num

end QuenchedIntermittency.OrderTilt
