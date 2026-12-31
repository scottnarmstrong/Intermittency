module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import LagrangianIntermittency.Frozen.Defs.cellGradientSum
public import LagrangianIntermittency.Frozen.Defs.quenchedExponent
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! # The largest cell gradient and the counting inequality (`sections/06-floor.tex:3-12`)

`lifaceGradMax M m n ξ ω = g_{m,n}(ξ) = max_{Q ∈ 𝒞_n(□_{m-2})} 3^{-(m-n)} |𝔹_Q ξ|` and
`lifaceGradExp M n ξ ω = s(n; ξ) = liminf_m (-log₃ g_{m,n}(ξ))/(m-n)` in `EReal`. Since
`𝒞_n(□_{m-2})` has `3^{d(m-n-2)}` elements, `3^{-d(m-n-2)} g^p ≤ I_{m,n}(p; ξ) ≤ g^p`, and
(e.floor.count) `p s ≤ ζ_p ≤ p s + d` for every real `p > 0`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `g_{m,n}(ξ) = max_{Q ∈ 𝒞_n(□_{m-2})} 3^{-(m-n)} |𝔹_Q ξ|` (`06:3-5`). -/
@[expose] def lifaceGradMax (M : ABKModel d) (m n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  ⨆ y : cellIndex d n (m - 2), (3 : ℝ) ^ (-(m - n)) * Book.Ch02.vecNorm
    (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)

/-- `s(n; ξ) = liminf_{m→∞} (-log₃ g_{m,n}(ξ)) / (m - n)` in `EReal` (`06:5`), with `log 0 = -∞`. -/
@[expose] def lifaceGradExp (M : ABKModel d) (n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) : EReal :=
  Filter.liminf (fun m : ℤ ↦ -ENNReal.log (ENNReal.ofReal (lifaceGradMax M m n ξ ω)) *
    ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop

private theorem liface_cells_finite {n k : ℤ} (h : n ≤ k) : (cellIndex d n k).Finite ∧
    (cellIndex d n k).Nonempty ∧ Nat.card (cellIndex d n k) = 3 ^ (d * (k - n).toNat) := by
  have hc := TwoLevel.ncard_cellIndex_eq_pow (d := d) h
  have hne : (cellIndex d n k).ncard ≠ 0 := by rw [hc]; positivity
  exact ⟨Set.finite_of_ncard_ne_zero hne, Set.nonempty_of_ncard_ne_zero hne,
    by rw [Nat.card_coe_set_eq, hc]⟩

/-- `I_{m,n}(p; ξ) ≤ g_{m,n}(ξ)^p` (`06:6`). -/
theorem liface_sum_le_max (M : ABKModel d) {p : ℝ} (hp : 0 < p) {m n : ℤ} (h : n + 2 ≤ m)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    cellGradientSum M p m n ξ ω ≤ lifaceGradMax M m n ξ ω ^ p := by
  obtain ⟨hfin, hne, hcard⟩ := liface_cells_finite (d := d) (n := n) (k := m - 2) (by omega)
  have := hfin.to_subtype
  have := hne.to_subtype
  have := Fintype.ofFinite (cellIndex d n (m - 2))
  have := neZero_of_model M
  set T : cellIndex d n (m - 2) → ℝ := fun y ↦ (3 : ℝ) ^ (-(m - n)) * Book.Ch02.vecNorm
    (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) with hT
  have hT0 : ∀ y, 0 ≤ T y := fun _ ↦ mul_nonneg (by positivity) (Book.Ch02.vecNorm_nonneg _)
  have hle : ∀ y, T y ≤ lifaceGradMax M m n ξ ω := fun y ↦
    le_ciSup (f := T) (Set.finite_range T).bddAbove y
  have hpos : (0 : ℝ) < Nat.card (cellIndex d n (m - 2)) := by rw [hcard]; positivity
  rw [cellGradientSum, cellAvg, div_le_iff₀ hpos, finsum_eq_sum_of_fintype]
  calc ∑ y, T y ^ p ≤ ∑ _y : cellIndex d n (m - 2), lifaceGradMax M m n ξ ω ^ p :=
        Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (hT0 y) (hle y) hp.le
    _ = _ := by simp [mul_comm]

/-- `g_{m,n}(ξ)^p ≤ 3^{d(m-n-2)} I_{m,n}(p; ξ)` (`06:6`). -/
theorem liface_max_pow_le_sum (M : ABKModel d) (p : ℝ) {m n : ℤ} (h : n + 2 ≤ m)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    lifaceGradMax M m n ξ ω ^ p ≤
      (3 : ℝ) ^ (d * (m - 2 - n).toNat) * cellGradientSum M p m n ξ ω := by
  obtain ⟨hfin, hne, hcard⟩ := liface_cells_finite (d := d) (n := n) (k := m - 2) (by omega)
  have := hfin.to_subtype
  have := hne.to_subtype
  have := Fintype.ofFinite (cellIndex d n (m - 2))
  have := neZero_of_model M
  set T : cellIndex d n (m - 2) → ℝ := fun y ↦ (3 : ℝ) ^ (-(m - n)) * Book.Ch02.vecNorm
    (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) with hT
  have hT0 : ∀ y, 0 ≤ T y := fun _ ↦ mul_nonneg (by positivity) (Book.Ch02.vecNorm_nonneg _)
  have hpos : (0 : ℝ) < Nat.card (cellIndex d n (m - 2)) := by rw [hcard]; positivity
  obtain ⟨y0, hy0⟩ := exists_eq_ciSup_of_finite (f := T)
  have hg : lifaceGradMax M m n ξ ω = T y0 := hy0.symm
  rw [cellGradientSum, cellAvg, finsum_eq_sum_of_fintype, hg]
  have hcard' : (Nat.card (cellIndex d n (m - 2)) : ℝ) = (3 : ℝ) ^ (d * (m - 2 - n).toNat) := by
    rw [hcard]; push_cast; rfl
  rw [← hcard', mul_div_cancel₀ _ hpos.ne']
  exact Finset.single_le_sum (f := fun y ↦ T y ^ p) (fun y _ ↦ Real.rpow_nonneg (hT0 y) p)
    (Finset.mem_univ y0)

private theorem liface_gradMax_nonneg (M : ABKModel d) (m n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    0 ≤ lifaceGradMax M m n ξ ω :=
  Real.iSup_nonneg fun _ ↦ mul_nonneg (by positivity) (Book.Ch02.vecNorm_nonneg _)

private theorem liface_log_cell_le (M : ABKModel d) {p : ℝ} (hp : 0 < p) {m n : ℤ} (h : n + 2 ≤ m)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    ENNReal.log (ENNReal.ofReal (cellGradientSum M p m n ξ ω)) ≤
      p * ENNReal.log (ENNReal.ofReal (lifaceGradMax M m n ξ ω)) := by
  rw [← ENNReal.log_rpow, ENNReal.ofReal_rpow_of_nonneg (liface_gradMax_nonneg M m n ξ ω) hp.le]
  exact ENNReal.log_monotone (ENNReal.ofReal_le_ofReal (liface_sum_le_max M hp h ξ ω))

private theorem liface_count_lower (M : ABKModel d) {p : ℝ} (hp : 0 < p) {m n : ℤ} (h : n + 2 ≤ m)
    (ξ : Vec d) (ω : ℤ → ShellField d) (c : ℝ) (hc : 0 ≤ c) :
    (p : EReal) * (-ENNReal.log (ENNReal.ofReal (lifaceGradMax M m n ξ ω)) * (c : EReal)) ≤
      -ENNReal.log (ENNReal.ofReal (cellGradientSum M p m n ξ ω)) * (c : EReal) := by
  have h1 := EReal.neg_le_neg_iff.2 (liface_log_cell_le M hp h ξ ω)
  rw [← mul_assoc, mul_neg]
  exact mul_le_mul_of_nonneg_right h1 (EReal.coe_nonneg.2 hc)

private theorem liface_count_upper (M : ABKModel d) {p : ℝ} (hp : 0 < p) {m n : ℤ} (h : n + 2 ≤ m)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    -ENNReal.log (ENNReal.ofReal (cellGradientSum M p m n ξ ω)) *
        ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ) ≤
      (d : EReal) + (p : EReal) * (-ENNReal.log (ENNReal.ofReal (lifaceGradMax M m n ξ ω)) *
        ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) := by
  have hg0 := liface_gradMax_nonneg M m n ξ ω
  have hgI := liface_max_pow_le_sum M p (m := m) (n := n) (ξ := ξ) (ω := ω) h
  generalize lifaceGradMax M m n ξ ω = g at *
  generalize cellGradientSum M p m n ξ ω = I at *
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have htpos : (0 : ℝ) < ((m - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < m - n)
  have hc : 0 < (((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ := by positivity
  generalize hcdef : (((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ = c at *
  rcases hg0.eq_or_lt with hg0' | hgpos
  · rw [← hg0', ENNReal.ofReal_zero, ENNReal.log_zero, EReal.neg_bot, EReal.top_mul_of_pos
      (EReal.coe_pos.2 hc), EReal.mul_top_of_pos (EReal.coe_pos.2 hp), EReal.add_top_of_ne_bot
      (EReal.natCast_ne_bot _)]
    exact le_top
  have hN : (0 : ℝ) < (3 : ℝ) ^ (d * (m - 2 - n).toNat) := by positivity
  have hI0 : 0 < I := by
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos hN.le (not_lt.1 h')
    linarith [Real.rpow_pos_of_pos hgpos p]
  rw [ENNReal.log_ofReal_of_pos hI0, ENNReal.log_ofReal_of_pos hgpos]
  have H := Real.log_le_log (Real.rpow_pos_of_pos hgpos p) hgI
  rw [Real.log_mul hN.ne' hI0.ne', Real.log_pow, Real.log_rpow hgpos] at H
  set t : ℝ := ((m - n : ℤ) : ℝ) with ht
  have hK : (((d * (m - 2 - n).toNat : ℕ)) : ℝ) = d * (t - 2) := by
    rw [Nat.cast_mul, ht]
    congr 1
    have : ((m - 2 - n).toNat : ℤ) = m - 2 - n := Int.toNat_of_nonneg (by omega)
    have h2 : (((m - 2 - n).toNat : ℕ) : ℝ) = ((m - 2 - n : ℤ) : ℝ) := by exact_mod_cast this
    rw [h2]; push_cast; ring
  rw [hK] at H
  have e1 : p * Real.log g * c ≤ (d * (t - 2) * Real.log 3 + Real.log I) * c :=
    mul_le_mul_of_nonneg_right H hc.le
  have e2 : d * (t - 2) * Real.log 3 * c = d * (t - 2) / t := by
    rw [← hcdef]; field_simp
  have e3 : (d : ℝ) * (t - 2) / t ≤ d := by
    rw [div_le_iff₀ htpos]; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have key : -Real.log I * c ≤ d + p * (-Real.log g * c) := by nlinarith
  exact_mod_cast key

/-- **(e.floor.count)** (`06:7-12`): `p s(n;ξ) ≤ ζ_p(n;ξ) ≤ p s(n;ξ) + d` for every real `p > 0`. -/
theorem liface_count (M : ABKModel d) {p : ℝ} (hp : 0 < p) (n : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    (p : EReal) * lifaceGradExp M n ξ ω ≤ quenchedExponent M p n ξ ω ∧
      quenchedExponent M p n ξ ω ≤ (p : EReal) * lifaceGradExp M n ξ ω + d := by
  have hev : ∀ᶠ m : ℤ in atTop, n + 2 ≤ m := eventually_ge_atTop _
  have hcpos : ∀ᶠ m : ℤ in atTop, 0 ≤ (((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ :=
    hev.mono fun m hm ↦ by
      have : (0 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ m - n)
      positivity [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hscal := EReal.liminf_const_mul_of_nonneg_of_ne_top (f := atTop)
    (u := fun m : ℤ ↦ -ENNReal.log (ENNReal.ofReal (lifaceGradMax M m n ξ ω)) *
      ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) (c := (p : EReal)) (EReal.coe_nonneg.2 hp.le)
    (EReal.coe_ne_top p)
  constructor
  · rw [lifaceGradExp, ← hscal, quenchedExponent]
    exact Filter.liminf_le_liminf ((hev.and hcpos).mono fun m hm ↦
      liface_count_lower M hp hm.1 ξ ω _ hm.2)
  · rw [lifaceGradExp, ← hscal, add_comm, quenchedExponent]
    refine (Filter.liminf_le_liminf (hev.mono fun m hm ↦ liface_count_upper M hp hm ξ ω)).trans ?_
    have := EReal.liminf_add_le (f := (atTop : Filter ℤ)) (u := fun _ : ℤ ↦ (d : EReal))
      (v := fun m : ℤ ↦ (p : EReal) * (-ENNReal.log (ENNReal.ofReal (lifaceGradMax M m n ξ ω)) *
        ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)))
      (Or.inl (by rw [Filter.limsup_const]; exact EReal.natCast_ne_bot d))
      (Or.inl (by rw [Filter.limsup_const]; exact EReal.natCast_ne_top d))
    rwa [Filter.limsup_const] at this

end

end LagrangianIntermittency
