module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Inviscid.Scaling.Viscosity
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent

import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Inviscid.Cells.Bound
import ScalarMultifractal.OrderOne.Validity.Main
import ScalarMultifractal.Paths.Cells.Step
import ScalarMultifractal.Paths.Rate.Depth
import ScalarMultifractal.Pressure.Join.Exponent

/-!
# The upper rate of the cells, uniformly in the viscosity

Proposition 12.1 (`sections/12-paths.tex:9-15`, proof `:57-63`), with its own constants. The step of `Step.lean` and
the rescaling of the structure function to the outer scale zero give, by induction on the depth,
`𝒮^ν_p(0; -N) ≤ K 3^{yN}` for every `y > ξ_p` and every viscosity which satisfies the molecular condition. The lower
bound is the limit `ν ↓ 0` at a fixed depth.

The exact rescaling of `𝒮^ν_p(m; n)` at a positive viscosity is `IntermittentField.exjoin_structure_rescale`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal

variable {d : ℕ}

/-- The supremum in (12.1): `sup { log₃ 𝒮_p(m; n) / N : m - n = N, ν > 0, ϱ_{n+2} ≤ 1/h }`, in the extended reals, with
`𝒮_p` formed with the vector `e'`, `h = blockLength κ γ` and `ϱ = molecularRatio`. The structure function is defined for
`n + 2 ≤ m`, so the family is empty (and the supremum is `⊥`) for `N < 2`. -/
@[expose] noncomputable def upperCellRate (M : ABKModel d) (κ γ cstar : ℝ) (e' : Vec d) (p : ℝ) (N : ℤ) : EReal :=
  ⨆ (m : ℤ) (n : ℤ) (hl : n + 2 ≤ m) (ν : {v : ℝ // 0 < v})
    (_ : m - n = N ∧ molecularRatio ν.1 γ cstar (n + 2) ≤ 1 / (blockLength κ γ : ℝ)),
    ENNReal.log (structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl) * (((N : ℝ) * Real.log 3)⁻¹ : ℝ)

namespace Paths.Cells

/-- The logarithmic rate of `3^t`. -/
private theorem log_three_rpow_mul_inv (t N : ℝ) :
    ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ t)) * ((N * Real.log 3)⁻¹ : ℝ) = ((t / N : ℝ) : EReal) := by
  have hl : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_rpow (by norm_num), ← EReal.coe_mul, mul_inv,
    ← div_eq_mul_inv N⁻¹, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hl, div_eq_mul_inv]

/-- Logarithmic rates are monotone. -/
private theorem log_mul_inv_le {S S' : ℝ≥0∞} (h : S ≤ S') {N : ℝ} (hN : 0 ≤ N) :
    ENNReal.log S * ((N * Real.log 3)⁻¹ : ℝ) ≤ ENNReal.log S' * ((N * Real.log 3)⁻¹ : ℝ) :=
  mul_le_mul_of_nonneg_right (ENNReal.log_le_log h) (by
    have : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
    exact_mod_cast (by positivity : (0 : ℝ) ≤ (N * Real.log 3)⁻¹))

/-- The molecular condition is an upper bound for the viscosity. -/
private theorem molecularRatio_le_inv_iff {γ cstar h ν : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) (hh : 0 < h) (hν : 0 < ν)
    (l : ℤ) : molecularRatio ν γ cstar l ≤ h⁻¹ ↔ ν ≤ √(cstar / (γ * h)) * (3 : ℝ) ^ (γ * l) := by
  have e : (3 : ℝ) ^ (2 * γ * l) = ((3 : ℝ) ^ (γ * l)) ^ 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]; congr 1; push_cast; ring
  rw [← abs_of_pos hν, ← abs_of_pos (by positivity : 0 < √(cstar / (γ * h)) * (3 : ℝ) ^ (γ * l)), ← sq_le_sq,
    mul_pow, Real.sq_sqrt (by positivity), abs_of_pos hν, molecularRatio, e, div_le_iff₀ (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hh, mul_assoc]

/-- The molecular condition after the rescaling. -/
private theorem molecularRatio_rescale_le {γ cstar h : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) (hh : 0 < h) {l m : ℤ}
    {ν : {v : ℝ // 0 < v}} (hν : molecularRatio ν.1 γ cstar l ≤ h⁻¹) :
    molecularRatio (ivscale_viscosity γ m ν).1 γ cstar (l - m) ≤ h⁻¹ := by
  rw [molecularRatio_le_inv_iff hγ hc hh ν.2] at hν
  rw [molecularRatio_le_inv_iff hγ hc hh (ivscale_viscosity γ m ν).2]
  refine (mul_le_mul_of_nonneg_left hν (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add (by norm_num)]
  push_cast
  ring_nf

/-- `𝒮^ν_p(m; n) ≤ (C 3^{m-n})^p` (*The intermittent field*, (11.4)). -/
private theorem exists_structureFn_le_crude (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) {e' : Vec d}, Book.Ch02.vecNorm e' = 1 → ∀ {p : ℝ}, 0 ≤ p →
      ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        structureFn M e' p m n hl ≤ ENNReal.ofReal ((3 : ℝ) ^ (p * (Real.logb 3 C + (m - n)))) := by
  obtain ⟨C, hC, HC⟩ := exconv_face_le d
  refine ⟨C, hC, fun M e' he p hp m n hl ↦ ?_⟩
  have e : (3 : ℝ) ^ (p * (Real.logb 3 C + (m - n))) = (C * (3 : ℝ) ^ (m - n)) ^ p := by
    rw [mul_comm p, Real.rpow_mul (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hC, ← Real.rpow_intCast, Int.cast_sub]
  rw [e]
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le (by positivity) fun y ↦
    Real.rpow_le_rpow (norm_nonneg _) ((exconv_vecNorm_transpose_le_frobNorm _ he).trans
      (HC M.nu_pos hl (by simp) ω).2) hp)).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- **The recursion.** From the step at large depths, `𝒮^ν_p(0; -N) ≤ K 3^{yN}` at every depth, uniformly over the
viscosities which satisfy the molecular condition. -/
private theorem exists_uniform_bound [NeZero d] {κ γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar)
    (hh : (0 : ℝ) < blockLength κ γ) (M : ABKModel d) {e' : Vec d} (he : Book.Ch02.vecNorm e' = 1) {p y : ℝ} (hp : 0 ≤ p)
    (hy : 0 ≤ y)
    (hscale : ∀ (m n : ℤ) (hl : n + 2 ≤ m) (ν : {v : ℝ // 0 < v}),
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl =
        structureFn { M with nu := (ivscale_viscosity γ m ν).1, nu_pos := (ivscale_viscosity γ m ν).2 } e' p 0 (n - m)
          (by omega))
    (hstep : ∀ b : ℝ, 0 < b → ∃ N₀ : ℤ, ∀ N : ℤ, N₀ ≤ N → ∃ (N₁ N₂ : ℤ) (_ : 2 ≤ N₁) (h₂ : 2 ≤ N₂), N = N₁ + N₂ ∧
      ∀ ν : {v : ℝ // 0 < v}, molecularRatio ν.1 γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ν.1 ≤ b * (3 : ℝ) ^ (-(γ * (N₁ + N₂))) → ∀ B : ℝ, 1 ≤ B →
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p (-N₁) (-(N₁ + N₂)) (by omega) ≤ ENNReal.ofReal B →
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-(N₁ + N₂)) (by omega) ≤
        ENNReal.ofReal (B * (3 : ℝ) ^ (y * N₁))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m n : ℤ) (hl : n + 2 ≤ m) (ν : {v : ℝ // 0 < v}),
      molecularRatio ν.1 γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (y * (m - n))) := by
  obtain ⟨C, hC, HC⟩ := exists_structureFn_le_crude d
  obtain ⟨N₀, hstep⟩ := hstep (√(cstar / (γ * blockLength κ γ)) * (3 : ℝ) ^ (γ * 2)) (by positivity)
  set K : ℝ := max 1 ((3 : ℝ) ^ (p * (Real.logb 3 C + N₀))) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have key : ∀ (k : ℕ) (n : ℤ) (hl : n + 2 ≤ 0) (ν : {v : ℝ // 0 < v}), n = -(k : ℤ) →
      molecularRatio ν.1 γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 n hl ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (y * k)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro n hl ν rfl hν
      by_cases hk : N₀ ≤ k
      · obtain ⟨N₁, N₂, h₁, h₂, hN, H⟩ := hstep k hk
        simp only [hN] at hν ⊢
        have hNr : (k : ℝ) = N₁ + N₂ := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hN
        have hy2 : 1 ≤ (3 : ℝ) ^ (y * N₂) := Real.one_le_rpow (by norm_num)
          (mul_nonneg hy (by exact_mod_cast (by omega : 0 ≤ N₂)))
        refine (H ν hν ?_ (K * (3 : ℝ) ^ (y * N₂)) (one_le_mul_of_one_le_of_one_le hK1 hy2) ?_).trans_eq ?_
        · refine ((molecularRatio_le_inv_iff hγ hc hh ν.2 _).1 hν).trans_eq ?_
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]
          push_cast
          ring_nf
        · have e : -(N₁ + N₂) - -N₁ = -((N₂.toNat : ℕ) : ℤ) := by omega
          have hν' := molecularRatio_rescale_le (m := -N₁) hγ hc hh hν
          rw [show -(N₁ + N₂) + 2 - -N₁ = -(N₁ + N₂) - -N₁ + 2 by ring] at hν'
          have h3 := ih N₂.toNat (by omega) (-(N₁ + N₂) - -N₁) (by omega) _ e hν'
          rw [← hscale] at h3
          have h4 : ((N₂.toNat : ℕ) : ℝ) = N₂ := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ N₂)
          rwa [h4] at h3
        · rw [hNr, mul_assoc, ← Real.rpow_add (by norm_num)]
          ring_nf
      · refine (HC _ he hp _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
        have hk' : (k : ℝ) ≤ N₀ := by exact_mod_cast (not_le.1 hk).le
        calc _ ≤ (3 : ℝ) ^ (p * (Real.logb 3 C + N₀)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ?_ hp)
              push_cast
              linarith
          _ ≤ K := le_max_right _ _
          _ ≤ _ := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (by norm_num) (by positivity))
  refine ⟨K, hK1, fun m n hl ν hν ↦ ?_⟩
  have hν' := molecularRatio_rescale_le (m := m) hγ hc hh hν
  rw [show n + 2 - m = n - m + 2 by ring] at hν'
  have h := key (m - n).toNat (n - m) (by omega) _ (by omega) hν'
  rw [← hscale] at h
  have h4 : (((m - n).toNat : ℕ) : ℝ) = (m : ℝ) - n := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m - n)
  rwa [h4] at h

end Paths.Cells

open Paths.Cells

/-- **Proposition 12.1, with its own constants.** There are `c > 0` and `γ₀ > 0`, depending only on the data, such that for `γ ≤ γ₀`, every law, every
`p ∈ [2, c(γh)^{-1/2}]`, every inviscid exponent `x = ξ_p` and every unit vector `e'`: the structure functions are positive
and finite; the supremum in (12.1) is a real number at every depth `N ≥ 2`; and it tends to `ξ_p` as `N → ∞`. -/
theorem tendsto_upperCellRate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ x : ℝ, IsInviscidExponent M p x → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      (∀ (m n : ℤ) (hl : n + 2 ≤ m) (ν : {v : ℝ // 0 < v}),
        0 < structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl ∧
        structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl < ⊤) ∧
      (∀ N : ℤ, 2 ≤ N → ∃ r : ℝ, upperCellRate M κ γ cstar e' p N = r) ∧
      Tendsto (upperCellRate M κ γ cstar e' p) atTop (𝓝 (x : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, γ₁, hc₁, hγ₁, HS⟩ := exists_structureFn_step d hd cstar hcstar κ hκ
  obtain ⟨c₂, _, hc₂, -, HE⟩ := Pressure.Join.exists_isInviscidExponent_iff d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, HE⟩ := HE 0
  obtain ⟨γ₃, hγ₃, HL⟩ := scale_limit d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, HV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, -, HB⟩ := exconv_blockLength_threshold hκ.1 1 one_pos
  obtain ⟨C, hC, HC⟩ := exists_structureFn_le_crude d
  refine ⟨min c₁ c₂, min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), by positivity, by positivity,
    fun γ hγ hle M hM hrot p hp hpc x hx e' he ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄, hle₅⟩ := hle
  have hh : (0 : ℝ) < blockLength κ γ := one_pos.trans_le (HB γ hγ hle₅).1
  have hR : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by positivity
  have hp0 : 0 < p := by linarith
  have hpc₂ := hpc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR)
  obtain ⟨-, _, HE⟩ := HE γ hγ hle₂
  obtain ⟨ξe, hiff, hlim, -, -, hbd, -⟩ := HE M hM hrot
  obtain rfl := (hiff p hp hpc₂ x).1 hx
  have hx0 : 0 < ξe p := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (hbd p hp hpc₂).1)
  have hV := HV γ hγ hle₄ M hM hrot e' he p hp0
  have hlim := (hlim e' he p hp hpc₂).1
  have hfin := fun N hN ↦ (hV.2 N hN).2.2
  -- small viscosities are admissible, and at them `𝒮^ν_p(0; -N)` is near `𝒮⁰_p(N)`
  have hsmall : ∀ (N : ℤ) (hN : 2 ≤ N) (t : ℝ), ENNReal.ofReal ((3 : ℝ) ^ t) < inviscidStructureFn M e' p N hN →
      ((t / N : ℝ) : EReal) ≤ upperCellRate M κ γ cstar e' p N := by
    intro N hN t ht
    have := ivlim_neBot
    obtain ⟨ν, h1, h2⟩ := ((exjmain_eventually_molecular γ cstar (-N + 2) (inv_pos.2 hh)).and
      ((HL γ hγ hle₃ M hM hrot e' he p hp0 N hN).eventually (lt_mem_nhds ht))).exists
    rw [← log_three_rpow_mul_inv]
    refine (log_mul_inv_le h2.le (by exact_mod_cast (by omega : 0 ≤ N))).trans ?_
    exact le_iSup₂_of_le 0 (-N) (le_iSup₂_of_le (by omega) ν (le_iSup_of_le ⟨by ring, by rwa [one_div]⟩ le_rfl))
  refine ⟨fun m n hl ν ↦ ⟨?_, ?_⟩, fun N hN ↦ ?_, ?_⟩
  · exact ((HV γ hγ hle₄ { M with nu := ν.1, nu_pos := ν.2 } hM hrot e' he p hp0).1 m n hl).2.1
  · exact (HC _ he hp0.le m n hl).trans_lt ENNReal.ofReal_lt_top
  · have hNr : (0 : ℝ) ≤ N := by exact_mod_cast (by omega : 0 ≤ N)
    have h1 : upperCellRate M κ γ cstar e' p N ≤ ((p * (Real.logb 3 C + N) / N : ℝ) : EReal) := by
      refine iSup₂_le fun m n ↦ iSup₂_le fun hl ν ↦ iSup_le fun h ↦ ?_
      have h2 := HC { M with nu := ν.1, nu_pos := ν.2 } he hp0.le m n hl
      rw [← Int.cast_sub, h.1] at h2
      exact (log_mul_inv_le h2 hNr).trans_eq (log_three_rpow_mul_inv _ _)
    have h2 := hsmall N hN (Real.logb 3 ((inviscidStructureFn M e' p N hN).toReal / 2)) (by
      have h3 : 0 < (inviscidStructureFn M e' p N hN).toReal := ENNReal.toReal_pos (hV.2 N hN).2.1.ne' (hfin N hN).ne
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
        (hfin N hN).ne]
      linarith)
    exact ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h1)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2)).symm⟩
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · -- the lower bound
      obtain ⟨r, har, hrx⟩ := EReal.lt_iff_exists_real_btwn.1 ha
      have hrx' := EReal.coe_lt_coe_iff.1 hrx
      obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hrx' hx0)
      obtain ⟨N₀, hN₀⟩ := Paths.Rate.exists_forall_rate_bounds (S := fun N hN ↦ inviscidStructureFn M e' p N hN)
        ((le_max_right _ _).trans_lt hy1) hy2 (lt_add_one _) hfin hlim
      filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 2] with N h1 h2
      have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have h3 := hsmall N h2 (r * N) (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
          (mul_lt_mul_of_pos_right ((le_max_left _ _).trans_lt hy1) hNr))).trans_le (hN₀ N h2 h1).1)
      rw [mul_div_cancel_right₀ _ hNr.ne'] at h3
      exact har.trans_le h3
    · -- the upper bound
      obtain ⟨r, hxr, hra⟩ := EReal.lt_iff_exists_real_btwn.1 ha
      obtain ⟨y, hxy, hyr⟩ := exists_between (EReal.coe_lt_coe_iff.1 hxr)
      obtain ⟨z, hxz, hzy⟩ := exists_between hxy
      obtain ⟨N₀, hN₀⟩ := Paths.Rate.exists_forall_rate_bounds (S := fun N hN ↦ inviscidStructureFn M e' p N hN)
        (half_pos hx0) (half_lt_self hx0) hxz hfin hlim
      obtain ⟨K, hK, H⟩ := exists_uniform_bound hγ hcstar.1 hh M he hp0.le (hx0.trans hxy).le
        (exjoin_structure_rescale M hM hcstar.1 hγ e' p) (HS γ hγ hle₁ p hp
          (hpc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR)) M hM hrot e' he z (hx0.trans hxz).le
          ⟨N₀, fun N hN h ↦ (hN₀ N hN h).2⟩ y hzy)
      have hT : Tendsto (fun N : ℤ ↦ Real.logb 3 K / N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_intCast_atTop_atTop
      filter_upwards [hT.eventually (gt_mem_nhds (sub_pos.2 hyr)), eventually_ge_atTop 2] with N h1 h2
      have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      refine lt_of_le_of_lt ?_ hra
      refine iSup₂_le fun m n ↦ iSup₂_le fun hl ν ↦ iSup_le fun h ↦ ?_
      have h3 := H m n hl ν (by rw [← one_div]; exact h.2)
      have e : K * (3 : ℝ) ^ (y * N) = (3 : ℝ) ^ (Real.logb 3 K + y * N) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      rw [← Int.cast_sub, h.1, e] at h3
      refine (log_mul_inv_le h3 hNr.le).trans ?_
      rw [log_three_rpow_mul_inv, EReal.coe_le_coe_iff, add_div, mul_div_cancel_right₀ _ hNr.ne']
      linarith

end ScalarMultifractal
