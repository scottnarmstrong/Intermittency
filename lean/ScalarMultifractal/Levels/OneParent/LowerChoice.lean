module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.blockLength
public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Levels.OneParent.LowerTests
public import ScalarMultifractal.Levels.Parent.Viscous
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.RegAB.Triple
import QuenchedIntermittency.Lower.Bad.Assembly
import QuenchedIntermittency.Lower.Bad.BottomMoment
import QuenchedIntermittency.Lower.Bad.BottomOne
import QuenchedIntermittency.Lower.Main.CellNumbers
import QuenchedIntermittency.Lower.Main.Constants
import QuenchedIntermittency.Lower.Main.SigmaRatio

/-!
# The constants of the lower tests

Source: `sections/07-levels.tex:118` (Step 4 of the proof of Proposition 7.5). The constants of the lower tests of
*Quenched intermittency* are chosen at an order `p ≥ 1`. For a good cell `Q` with the enlarged cube `Q⁺` either the
energy density of `Q` is a small part of that of `Q⁺`, or the moment of order `p` of the slopes in `Q` is at least the
power `p/2` of the energy density of `Q` times the structure function.
-/

public section

open LagrangianIntermittency (truncateShells)
open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Prelim Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open IntermittentField QuenchedIntermittency ScalarMultifractal.Levels.Surfaces ScalarMultifractal.Viscous
open ScalarMultifractal.Levels.Parent
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

/-- The conclusion for one good cell `Q = 3^l z + □_l` and `Q⁺ = 3^l z + □_{l+2+b}`, for the energy density of the solution in `D`. -/
@[expose] def CellAlternative (M : ABKModel d) (ω : ℤ → ShellField d) (e' ξ : Vec d) (p cp : ℝ) (b : ℕ) {n l : ℤ} (hnl : n ≤ l)
    (z : Fin d → ℤ) : Prop :=
  (∫ x in cube (latticePt l z) l, energyDensity M ω ξ x) / ((3 : ℝ) ^ l) ^ d ≤
      1 / 50 * ((∫ x in cube (latticePt l z) (l + 2 + b), energyDensity M ω ξ x) / ((3 : ℝ) ^ (l + 2 + b)) ^ d) ∨
    ENNReal.ofReal (cp * ((∫ x in cube (latticePt l z) l, energyDensity M ω ξ x) / ((3 : ℝ) ^ l) ^ d / sigmaBar M (l + 2)) ^ (p / 2)) *
        structureFn M e' p (l + 2) n (by omega) ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n l z) fun y ↦
        Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) ω) ξ) ^ p)

/-- The alternative from the numbers of a good cell. -/
private theorem alternative_of_numbers {E E' P s B Cc A ε r Mq cw p : ℝ} (hP : 0 < P) (hs : 0 < s) (hB : 0 < B) (hCc : 0 < Cc)
    (hA : A = 200 * Cc * B) (hε : 16 * Cc * (4 * B) * ε ^ 2 ≤ 1 / 25) (hr : 0 ≤ r) (hcw : 0 < cw) (hp : 1 ≤ p) (hE : 0 ≤ E)
    (h1 : E ≤ 16 * Cc * (s * P * (1 / 12 * r ^ 2 + ε ^ 2 * Mq ^ 2))) (h2 : s * Mq ^ 2 ≤ B * E') :
    E / P ≤ 1 / 50 * E' ∨ (Mq ^ 2 ≤ A * r ^ 2 ∧
      4 / 5 * (cw / 2) ^ p * (16 * Cc * (1 / 12 + ε ^ 2 * A)) ^ (-(p / 2)) * (E / P / s) ^ (p / 2) ≤ 4 / 5 * (cw * r / 2) ^ p) := by
  have hA0 : 0 < A := by rw [hA]; positivity
  have h1' : E / P ≤ 16 * Cc * s * (1 / 12 * r ^ 2 + ε ^ 2 * Mq ^ 2) := by
    rw [div_le_iff₀ hP]
    linarith
  rcases le_or_gt (Mq ^ 2) (A * r ^ 2) with h | h
  · refine Or.inr ⟨h, ?_⟩
    set C := 16 * Cc * (1 / 12 + ε ^ 2 * A) with hC
    have hC0 : 0 < C := by positivity
    have h3 : E / P / s ≤ C * r ^ 2 := by
      rw [div_le_iff₀ hs]
      refine h1'.trans ?_
      have := mul_le_mul_of_nonneg_left h (sq_nonneg ε)
      calc _ ≤ 16 * Cc * s * (1 / 12 * r ^ 2 + ε ^ 2 * (A * r ^ 2)) := by gcongr
        _ = _ := by rw [hC]; ring
    have h4 : (E / P / s) ^ (p / 2) ≤ C ^ (p / 2) * r ^ p := by
      refine (Real.rpow_le_rpow (by positivity) h3 (by linarith)).trans_eq ?_
      rw [Real.mul_rpow hC0.le (sq_nonneg r), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
      congr 2
      push_cast
      ring
    calc _ ≤ 4 / 5 * (cw / 2) ^ p * C ^ (-(p / 2)) * (C ^ (p / 2) * r ^ p) := by gcongr
      _ = 4 / 5 * ((cw / 2) ^ p * r ^ p) * (C ^ (-(p / 2)) * C ^ (p / 2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hC0, neg_add_cancel, Real.rpow_zero, mul_one, ← Real.mul_rpow (by positivity) hr]
        ring_nf
  · left
    have h3 : r ^ 2 ≤ Mq ^ 2 / A := by rw [le_div_iff₀ hA0]; linarith
    have h4 : 16 * Cc * B * (1 / 12 / A) ≤ 1 / 100 := by
      rw [hA]
      field_simp
      norm_num
    calc E / P ≤ 16 * Cc * s * (1 / 12 * (Mq ^ 2 / A) + ε ^ 2 * Mq ^ 2) := h1'.trans (by gcongr)
      _ = 16 * Cc * (1 / 12 / A + ε ^ 2) * (s * Mq ^ 2) := by ring
      _ ≤ 16 * Cc * (1 / 12 / A + ε ^ 2) * (B * E') := by gcongr
      _ = (16 * Cc * B * (1 / 12 / A) + 16 * Cc * B * ε ^ 2) * E' := by ring
      _ ≤ 1 / 50 * E' := by
        have : 0 ≤ E' := by
          by_contra hE'
          nlinarith [mul_nonneg hs.le (sq_nonneg Mq), mul_pos hB (neg_pos.2 (not_le.1 hE'))]
        exact mul_le_mul_of_nonneg_right (by linarith) this

/-- The error budget of a good cell. -/
private theorem budget_le {D q ε s C' ε₂ Cδ Cf g : ℝ} (hD : 1 ≤ D) (hq : q ≤ 1)
    (hs : 0 ≤ ε * s) (h₁ : D * ε * s ≤ q / 3) (h₂ : D * C' * ε₂ ≤ q / 3) (hCδ : 0 < Cδ)
    (hCf : 0 < Cf) (hg₀ : 0 ≤ g) (hg : g ≤ q / (6 * Cδ * Cf)) :
    D * (ε * s + C' * ε₂) + Cδ * (Cf * g * (1 + ε * s)) ≤ q := by
  have hx : ε * s ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.2 hD) hs, h₁, hq]
  have h₃ := (le_div_iff₀ (by positivity : 0 < 6 * Cδ * Cf)).1 hg
  have h₄ : Cδ * Cf * g * (1 + ε * s) ≤ Cδ * Cf * g * 2 := by gcongr; linarith only [hx]
  linarith only [h₁, h₂, h₃, h₄]

/-- For large `m` there are more than `C` scales between the children and the base cells. -/
theorem eventually_childScale_add_le (d : ℕ) (hd : 1 ≤ d) (C : ℤ) :
    ∀ᶠ m : ℕ in atTop, childScale m + C ≤ boxScale d m - prepDepth m := by
  have hx : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) / 4 - Real.log x ^ (2 : ℝ)) atTop atTop := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 2 (by norm_num)).bound (show (0 : ℝ) < 1 / 8 by norm_num)
    refine tendsto_atTop_mono' atTop (f₁ := fun x : ℝ ↦ x ^ (1 / 2 : ℝ) / 8) ?_
      ((tendsto_rpow_atTop (by norm_num)).atTop_div_const (by norm_num))
    filter_upwards [h, eventually_ge_atTop 1] with x h hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _), Real.norm_of_nonneg (by positivity)] at h
    linarith
  set K : ℝ := Real.logb 3 (18000 * d) with hK
  filter_upwards [(h1.comp hx).eventually_ge_atTop (C + K + 3), hx.eventually_ge_atTop 1,
    ((Real.isLittleO_log_id_atTop.comp_tendsto ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hx)).bound
      (show (0 : ℝ) < 1 / 56 by norm_num)), hx.eventually_ge_atTop 1] with m h2 h3 h4 _
  set x : ℝ := (m : ℝ) + 1 with hxdef
  have hx0 : 0 < x := by positivity
  simp only [Function.comp_apply, id, Real.rpow_ofNat] at h2 h4
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- `v ≥ -m - K - 7 log₃ x`
  have h5 : -(m : ℝ) - boxScale d m ≤ K + 7 * Real.log x := by
    have h := zpow_neg_sub_boxScale_le hd m
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow] at h
    push_cast at h
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.log_nonneg h3]
  have h6 : 7 * Real.log x ≤ x ^ (1 / 2 : ℝ) / 4 := by
    rw [Real.log_rpow hx0, Real.norm_of_nonneg (by have := Real.log_nonneg h3; positivity), Real.norm_of_nonneg (by positivity)] at h4
    linarith
  have h7 : x ^ (1 / 2 : ℝ) - 2 ≤ parentDepth m := by
    have h : Real.sqrt m - 1 < parentDepth m := by unfold parentDepth; linarith [Nat.lt_floor_add_one (Real.sqrt m)]
    have h' : x ^ (1 / 2 : ℝ) ≤ Real.sqrt m + 1 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity), hxdef]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m), Real.sqrt_nonneg (m : ℝ)]
    linarith
  have h8 : (prepDepth m : ℝ) ≤ Real.log x ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h9 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
  have h10 : ((childScale m + C : ℤ) : ℝ) ≤ ((boxScale d m - prepDepth m : ℤ) : ℝ) := by
    unfold childScale
    push_cast
    linarith
  exact Int.cast_le.1 h10

/-- The ratio of the window constant to the constant of the moments is in `(0, 1]`. -/
private theorem window_ratio_mem {cw K2 t : ℝ} (hcw : 0 < cw ∧ cw ≤ 1) (ht : 1 ≤ t) (hK2 : 1 ≤ K2) :
    0 < cw / (4 * t * K2) ∧ cw / (4 * t * K2) ≤ 1 := by
  have h : 1 ≤ 4 * t * K2 := one_le_mul_of_one_le_of_one_le (by linarith) hK2
  exact ⟨div_pos hcw.1 (by linarith), div_le_one_of_le₀ (hcw.2.trans h) (by linarith)⟩

/-- The depth `jd` of the small cells and the spacing `Δ` of the tested scales. -/
private theorem exists_spacing (s : ℝ) (b : ℕ) {C q : ℝ} (hC : 0 < C) (hq : 0 < q) : ∃ jd Δ : ℕ, s < 3 ^ jd ∧ b + jd + 10 ≤ Δ ∧ jd + 20 ≤ Δ ∧
    C * (3 : ℝ) ^ (-(7 / 8 : ℝ) * ((Δ - jd - 2 : ℕ) : ℝ)) ≤ q := by
  obtain ⟨jd, h⟩ := pow_unbounded_of_one_lt s (by norm_num : (1 : ℝ) < 3)
  obtain ⟨Δ, h1, h2, -, h3⟩ := qilowC_choose_spacing le_rfl hC hq (b + jd) jd
  exact ⟨jd, Δ, h, h1, h2, h3⟩

/-- **The constants of the lower tests**, for a class `Q` of orders with the bounds of the two bottom tests. -/
private theorem exists_lower_tests_of (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ)
    (Q : ℝ → Prop) (hQ : ∀ p, Q p → 1 ≤ p) {e' : Vec d} {cw Cδ K2 γ₁ : ℝ} (hcw : 0 < cw ∧ cw ≤ 1) (hCδ : 1 ≤ Cδ) (hK2 : 1 ≤ K2)
    (hγ₁ : 0 < γ₁) (kin : ℝ → ℝ → ℤ) (hkin : ∀ γ p, 0 < γ → γ ≤ γ₁ → 5 ≤ kin γ p)
    (hB : ∀ γ p, 0 < γ → γ ≤ γ₁ → Q p → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      (∀ l : ℤ, n + kin γ p ≤ l → ∀ hnl : n ≤ l, ∀ zQ uJ, M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cw l hnl zQ uJ} ≤ 1 / 500) ∧
      ∀ l : ℤ, ∀ hnl : n + 5 ≤ l, ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ} ≤ 1 / 1000) :
    ∃ (Δ b : ℕ) (γ₀ : ℝ), 4 ≤ Δ ∧ 0 < γ₀ ∧ ∀ p, Q p → ∃ cp : ℝ, 0 < cp ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ᶠ m : ℕ in atTop,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        molecularRatio M.nu γ cstar (childScale m + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∃ good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d),
        (∀ (c : Vec d) (J : Finset ℕ), (∀ j ∈ J, j ≤ m) →
          M.P.toMeasure (⋂ j ∈ J, lowerFail c m j Δ good) ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ^ J.card) ∧
        ∀ (c : Vec d) (ω : ℤ → ShellField d), ω ∈ shellEvent γ c m → Cutoff.LowerTailGood ω →
          ∀ (l : ℤ) (hl : childScale m + 5 ≤ l) (z : Fin d → ℤ), l + 2 + b ≤ boxScale d m →
            cube (latticePt l z) (testCutoff d m + 2) ⊆ cube c (4 - (m : ℤ)) → cube (latticePt l z) (l + 2 + b) ⊆ cube 0 0 →
            ω ∈ good l z → ∀ ξ, CellAlternative M ω e' ξ p cp b (show childScale m ≤ l by omega) z := by
  have hcs : cstar ∈ Set.Ioc 0 (3 / 2) := hcstar
  obtain ⟨ε₀, δcnt, CX, hε₀, hδ, hCX, hTriple⟩ := exists_isRegularityTriple d hd hcstar.1
  obtain ⟨B, Cc, Cf, C', Γf, H, hB0, hCc, hCf, hC', hΓf, -, HC⟩ := qilowC_cell_numbers_of_one_le d hd hcstar.1 hTriple hCX
  obtain ⟨C₃, D, Ccnt, J, _, hD, hcnt, HB⟩ := qilowB_bad_cell_of_window_tests_below d hd hcs ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩
  obtain ⟨Γσ, hΓσ, HS⟩ := qilowC_sigma_scales d hd hcstar
  obtain ⟨Γl, hΓl, HL⟩ := exists_measure_iInter_lowerFail_le d hd cstar
  obtain ⟨Γt, hΓt, HT⟩ := exists_top_of_localTop d hd hcstar.1
  have hd₁ : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hcw0 := hcw.1
  obtain ⟨hq, hq₁⟩ := window_ratio_mem hcw hd₁ hK2
  have hA : 0 < 200 * Cc * B := by positivity
  have hD₀ : 1 ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) := Real.one_le_rpow (by norm_num) (by positivity)
  obtain ⟨ε, hε, hεB, hεq, -⟩ := qilowC_choose_tolerances (B := 4 * B) (C := 1) (εstar := 1) (by positivity) hCc hA
    (zero_lt_one.trans_le hD₀) one_pos one_pos hq 0
  obtain ⟨b, εmax, -, hεmax, HC⟩ := HC ε hε.1
  obtain ⟨-, -, -, -, -, -, -, ε₂, hε₂, hε₂m, -, -, hε₂q⟩ := qilowC_choose_tolerances (C := C')
    (εstar := εmax) hB0 hCc hA (zero_lt_one.trans_le hD₀) hC' hεmax.1 hq 0
  obtain ⟨Ct, hCt, Γb, hΓb, HB⟩ := HB (ε₂ / 2) ⟨by linarith [hε₂.1], by linarith [hε₂.2]⟩
  obtain ⟨jd, Δ, hjd, hΔb, hΔj, hrep⟩ := exists_spacing (2 * (1 + Real.sqrt (d : ℝ))) (b + J)
    (show 0 < Real.sqrt d * K2 * (D * C₃ ^ 4) by positivity) (show 0 < cw / 4 by positivity)
  have hΔp : 0 < Δ := by omega
  obtain ⟨γstar, hγstar, hγΓ, Hγ⟩ := qilowC_choose_disorder (κ := κ) (cflat := 1) (H := H)
    (Γ := min γ₁ (min Γb (min Γf (min Γσ (min Γl Γt))))) (P := (243 : ℝ) ^ d * Ccnt * (3 : ℝ) ^ d) (Cα := 1)
    (q₁ := cw / (4 * Real.sqrt d * K2) / (6 * Cδ * Cf)) hκ one_pos
    (lt_min hγ₁ (lt_min hΓb (lt_min hΓf (lt_min hΓσ (lt_min hΓl hΓt))))) one_pos
    (zero_lt_one.trans_le hCt) (zero_lt_one.trans_le hcnt) hδ.1 (zero_lt_one.trans_le hCX)
    (by positivity) (by positivity) one_pos hΔp
  refine ⟨Δ, b, γstar, by omega, hγstar, fun p hp ↦
    ⟨4 / 5 * (cw / 2) ^ p * (16 * Cc * (1 / 12 + ε ^ 2 * (200 * Cc * B))) ^ (-(p / 2)), by positivity, fun γ hγ hle ↦ ?_⟩⟩
  have hΓ := hle.trans hγΓ
  simp only [le_min_iff] at hΓ
  obtain ⟨hγ1, hγb, hγf, hγσ, hγl, hγt⟩ := hΓ
  obtain ⟨hh, -, -, -, htop, hδγ, hcntγ, hγq, -⟩ := Hγ γ hγ hle
  have hp1 := hQ p hp
  have hkin5 := hkin γ p hγ hγ1
  filter_upwards [HL Δ b (by omega), HT ε₂ hε₂.1 hε₂.2, eventually_childScale_add_le d (by omega) (kin γ p),
    eventually_childScale_add_le d (by omega) 5, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp (2 * b + 20))] with m HL HT hn1 hn5 hm1 hmb M hM hR hmol
  set n := childScale m with hn
  set v := boxScale d m with hv
  set k : ℤ := (prepDepth m : ℤ) with hk
  have hk2 : 2 * (b : ℤ) + 20 ≤ k := by
    have h1 : (2 * b + 20 : ℝ) ≤ Real.log ((m : ℝ) + 1) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    have h2 : (2 * b + 20 : ℝ) ≤ prepDepth m := by
      refine le_trans ?_ (Nat.le_ceil _)
      nlinarith [Nat.cast_nonneg (α := ℝ) b]
    rw [hk]
    exact_mod_cast h2
  have hlb0 : testCutoff d m ≤ 0 := by have := testCutoff_add_two_le (show 1 ≤ d by omega) m; omega
  have htopT := lowScale_top_le hΔp (m' := v) hk2
  have hs : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  obtain ⟨hB1, hB2⟩ := hB γ p hγ hγ1 hp M hM hR n hmol
  refine ⟨lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt (blockLength κ γ) CX b (testCutoff d m), fun c J hJ ↦ ?_,
    fun c ω hω hgood l hl z hlv hx hx0 hg ξ ↦ ?_⟩
  · refine HL γ M hM hγl e' p n cw Cδ K2 ε₂ ε₀ δcnt (blockLength κ γ) CX (by omega) ?_ c J hJ
    exact (HB γ M hM hR hM.2.2 hγb p hp1 n e' cw Cδ K2 hcw.1
      (zero_le_one.trans hK2) δcnt CX ⟨hδγ, hδ.2⟩ (zero_lt_one.trans_le hCX) hcntγ b Δ jd (lowT Δ k)
      (by omega) hΔj (by omega) (by rw [zpow_natCast]; linarith only [hjd]) htop
      (by simpa only [mul_assoc] using hrep) (blockLength κ γ) (kin γ p) hkin5 (v - k) (testCutoff d m)
      (fun l h _ ↦ hB1 l h) (fun l h _ ↦ hB2 l h)
      (by omega) (by have := boxScale_le d m; unfold lowScale at htopT ⊢; omega)).1
  · obtain ⟨h1, h2⟩ := hg
    have hvl := boxScale_le d m
    rw [hM.1] at h1
    have h3 := HT γ M hM hγt c ω hω hgood b l z hlv hx h1
    have hcut (i : ℤ) (hi : i ≤ 0) (x : Vec d) : coeffField M.nu i (truncateShells 0 ω) x = coeffField M.nu i ω x := by
      rw [coeffField_truncateShells M hgood, min_eq_left hi]
    obtain ⟨hnl, uJ, h4⟩ := localBottom_congr M (ω' := truncateShells 0 ω) (by omega : n ≤ l - 5)
      (fun j hj x _ ↦ (hcut j (by omega) x).symm) h2
    have hfield : coeffField M.nu 0 (truncateShells 0 ω) = coeffField M.nu 0 ω :=
      RegCoeffField.ext (hcut 0 le_rfl)
    obtain ⟨r, Mq, hr, hMq, -, h5, h6, h7⟩ := HC M hM hγf hh (truncateShells 0 ω) e' ξ hp1 (m := 0) (l := l) (n := n) z
      (cw := cw) (Cδ := Cδ) (K2 := K2) (ε₂ := ε₂) (A := 200 * Cc * B) (by omega) hl hcw.1 (zero_lt_one.trans_le hK2)
      (zero_le_one.trans hCδ) hε₂.1 hε₂m hA.le
      (budget_le hD₀ hq₁ (mul_nonneg hε.1.le (Real.sqrt_nonneg _)) hεq hε₂q (zero_lt_one.trans_le hCδ) hCf
        (Real.rpow_nonneg hγ.le _) hγq)
      ((HS γ hγ hγσ M hM hR).1 _ _ (by omega)) hx0 ⟨hnl, h3.1, h3.2, uJ, h4⟩
    have hg (ζ : Vec d) : solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 (truncateShells 0 ω))
        (coeffField_isUniformlyElliptic M.nu_pos 0 (truncateShells 0 ω) (cube_isDomain 0 0).2.1) ζ 0 =
        solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
          (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ζ 0 := by
      have H : ∀ (a a' : RegCoeffField d) h h', a = a' →
          solutionGrad (cube 0 0) (cube_isDomain 0 0) a h ζ 0 = solutionGrad (cube 0 0) (cube_isDomain 0 0) a' h' ζ 0 := by
        rintro a _ h h' rfl
        rfl
      exact H _ _ _ _ hfield
    have hen (S : Set (Vec d)) : (∫ x in S, M.nu * vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0)
        (coeffField M.nu 0 (truncateShells 0 ω)) (coeffField_isUniformlyElliptic M.nu_pos 0 (truncateShells 0 ω) (cube_isDomain 0 0).2.1)
        ξ 0 x)) = ∫ x in S, energyDensity M ω ξ x := by
      rw [hg ξ]
      rfl
    have hmat (y : Fin d → ℤ) : cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) (truncateShells 0 ω) =
        cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) ω :=
      congrArg Matrix.of (funext fun i ↦ funext fun j ↦
        congrArg (fun g ↦ volumeAverageVec (cube (latticePt n y) n) g i) (hg (Pi.single j 1)))
    rw [hen] at h5 h6
    simp only [hmat] at h7
    rcases alternative_of_numbers (cw := cw) (p := p) (by positivity : (0 : ℝ) < ((3 : ℝ) ^ l) ^ d)
      (Annealed.sigmaBar M (l + 2)).2 hB0 hCc rfl hεB hr hcw.1 hp1
      (integral_nonneg fun x ↦ energyDensity_nonneg M ω ξ x) h5 h6 with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ((mul_le_mul_left (ENNReal.ofReal_le_ofReal h') _).trans (h7 h))

/-- **The lower tests.** For the orders `p ∈ [1, P₁]` and `γ ≤ γ₀` there are good cells such that the surfaces of a set `J` all fail
with probability at most `(m+1)^{-4 #J}`, and on `S_I` every good cell satisfies the alternative. The spacing `Δ` is at most `Δ₀`. -/
theorem exists_lower_tests (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) (P₁ : ℝ)
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) :
    ∃ (Δ₀ : ℕ) (γ₀ : ℝ), 0 < γ₀ ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P₁ → ∃ (Δ b : ℕ) (cp : ℝ), 4 ≤ Δ ∧ Δ ≤ Δ₀ ∧ 0 < cp ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ᶠ m : ℕ in atTop,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        molecularRatio M.nu γ cstar (childScale m + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∃ good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d),
        (∀ (c : Vec d) (J : Finset ℕ), (∀ j ∈ J, j ≤ m) →
          M.P.toMeasure (⋂ j ∈ J, lowerFail c m j Δ good) ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ^ J.card) ∧
        ∀ (c : Vec d) (ω : ℤ → ShellField d), ω ∈ shellEvent γ c m → Cutoff.LowerTailGood ω →
          ∀ (l : ℤ) (hl : childScale m + 5 ≤ l) (z : Fin d → ℤ), l + 2 + b ≤ boxScale d m →
            cube (latticePt l z) (testCutoff d m + 2) ⊆ cube c (4 - (m : ℤ)) → cube (latticePt l z) (l + 2 + b) ⊆ cube 0 0 →
            ω ∈ good l z → ∀ ξ, CellAlternative M ω e' ξ p cp b (show childScale m ≤ l by omega) z := by
  obtain ⟨C₆, cflat, hC₆, hcw, hcw₁, hcf, -, H₁⟩ := qilowB_bottom_one_of_one_le d hd cstar hcstar κ hκ
  obtain ⟨γ₁, hγ₁, -, H₁⟩ := H₁ 1 zero_le_one
  obtain ⟨Cδ, c, K₂, hCδ, hc, -, hK₂, H₂⟩ := qilowB_bottom_moment d hd (cstar := cstar) hcstar hκ
  obtain ⟨γ₂, hγ₂, H₂⟩ := H₂ 1 zero_le_one
  obtain ⟨Cδ', K₂', hCδ', hK₂', H₃⟩ := qilowB_bottom_moment_lt_two d hd (cstar := cstar) hcstar hκ
  obtain ⟨γ₃, hγ₃, H₃⟩ := H₃ 1 zero_le_one
  have hc0 : 0 < min cflat c / (|P₁| + 1) := by have := lt_min hcf hc; positivity
  obtain ⟨γ₄, hγ₄, -, H₄⟩ := Range.exists_block_length_threshold hκ.1 5 one_pos 1 (pow_pos hc0 2)
  -- the block length and the pressure range
  have hblock (γ : ℝ) (hγ : 0 < γ) (hle : γ ≤ γ₄) : 5 ≤ blockLength κ γ ∧
      ∀ p ≤ P₁, p ≤ min cflat c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    have hcast : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ :=
      Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
    obtain ⟨h5, h6⟩ := H₄ γ hγ hle _ hcast
    rw [← Int.cast_natCast, hcast] at h5 h6
    refine ⟨by exact_mod_cast h5, fun p hp ↦ ?_⟩
    rw [Real.rpow_one, Real.rpow_one] at h6
    have h7 : 0 < γ * blockLength κ γ := by have : (0 : ℝ) < blockLength κ γ := by linarith
                                            positivity
    have h8 : Real.sqrt (γ * blockLength κ γ) ≤ min cflat c / (|P₁| + 1) := (Real.sqrt_le_left hc0.le).2 h6
    rw [Real.rpow_neg h7.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 h7)]
    calc p * _ ≤ (|P₁| + 1) * Real.sqrt (γ * blockLength κ γ) := by gcongr; linarith [le_abs_self P₁]
      _ ≤ (|P₁| + 1) * (min cflat c / (|P₁| + 1)) := by gcongr
      _ = _ := by field_simp
  set kin : ℝ → ℝ → ℤ := fun γ p ↦ max 2 ⌈C₆ * p / (blockLength κ γ : ℝ)⌉ * blockLength κ γ + 2 with hkin
  have hkin5 (γ p : ℝ) (hγ : 0 < γ) (hle : γ ≤ γ₄) : 5 ≤ kin γ p := by
    have := (hblock γ hγ hle).1
    have h2 : (2 : ℤ) ≤ max 2 ⌈C₆ * p / (blockLength κ γ : ℝ)⌉ := le_max_left _ _
    simp only [hkin]
    nlinarith
  have hmol {γ r : ℝ} (h : r ≤ (blockLength κ γ : ℝ)⁻¹) : r ≤ 1 / blockLength κ γ := by rwa [one_div]
  have h500 : ENNReal.ofReal (1 / 500) = 1 / 500 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hmin : 0 < min γ₁ (min γ₂ (min γ₃ γ₄)) := by positivity
  obtain ⟨Δ, b, Γ, hΔ, hΓ, HA⟩ := exists_lower_tests_of hd hcstar hκ.1 (fun p ↦ 2 ≤ p ∧ p ≤ P₁) (fun p hp ↦ by linarith [hp.1])
    (e' := e') ⟨hcw, hcw₁⟩ hCδ hK₂ hmin kin (fun γ p hγ hle ↦ hkin5 γ p hγ (by simp only [le_min_iff] at hle; exact hle.2.2.2))
    (fun γ p hγ hle hp M hM hR n hn ↦ by
      simp only [le_min_iff] at hle
      obtain ⟨hh, hpr⟩ := hblock γ hγ hle.2.2.2
      have hpr := hpr p hp.2
      have hpos : 0 ≤ (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
        have : (0 : ℝ) < blockLength κ γ := by exact_mod_cast (by omega : 0 < blockLength κ γ)
        positivity
      exact ⟨fun l hl hnl zQ uJ ↦ (H₁ γ hγ hle.1 M hM hR p (by linarith [hp.1])
          (hpr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos)) n (hmol hn) e' he' l hl hnl zQ uJ).trans_eq h500,
        fun l hl zQ uJ ↦ H₂ hγ hle.2.1 hp.1 (hpr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos)) hh M hM hR hM.2.2 n
          (hmol hn) e' he' l hl zQ uJ⟩)
  obtain ⟨Δ', b', Γ', hΔ', hΓ', HA'⟩ := exists_lower_tests_of hd hcstar hκ.1 (fun p ↦ 1 ≤ p ∧ p < 2 ∧ p ≤ P₁) (fun p hp ↦ hp.1)
    (e' := e') ⟨hcw, hcw₁⟩ hCδ' hK₂' hmin kin (fun γ p hγ hle ↦ hkin5 γ p hγ (by simp only [le_min_iff] at hle; exact hle.2.2.2))
    (fun γ p hγ hle hp M hM hR n hn ↦ by
      simp only [le_min_iff] at hle
      obtain ⟨hh, hpr⟩ := hblock γ hγ hle.2.2.2
      have hpr := hpr p hp.2.2
      have hpos : 0 ≤ (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
        have : (0 : ℝ) < blockLength κ γ := by exact_mod_cast (by omega : 0 < blockLength κ γ)
        positivity
      exact ⟨fun l hl hnl zQ uJ ↦ (H₁ γ hγ hle.1 M hM hR p hp.1
          (hpr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos)) n (hmol hn) e' he' l hl hnl zQ uJ).trans_eq h500,
        fun l hl zQ uJ ↦ H₃ hγ hle.2.2.1 hp.1 hp.2.1 M hM hR n (hmol hn) e' he' l hl zQ uJ⟩)
  refine ⟨max Δ Δ', min Γ Γ', lt_min hΓ hΓ', fun p hp1 hp2 ↦ ?_⟩
  rcases le_or_gt 2 p with h | h
  · obtain ⟨cp, hcp, HA⟩ := HA p ⟨h, hp2⟩
    exact ⟨Δ, b, cp, hΔ, le_max_left _ _, hcp, fun γ hγ hle ↦ HA γ hγ (hle.trans (min_le_left _ _))⟩
  · obtain ⟨cp, hcp, HA⟩ := HA' p ⟨hp1, h, hp2⟩
    exact ⟨Δ', b', cp, hΔ', le_max_right _ _, hcp, fun γ hγ hle ↦ HA γ hγ (hle.trans (min_le_right _ _))⟩

end ScalarMultifractal.Levels.OneParent
