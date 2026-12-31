module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.WhitneyRows
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.PiLinear
import QuenchedIntermittency.Ext.UpdB.OrderWhitney.Main
import QuenchedIntermittency.Separation.Background.Errors.Meas

/-! # The rate of a good block and the failure of a block, in terms of the rows

Steps 5f(e)–5f(f) of Section 11 (`sections/12-order.tex:250–262`). On the good event all terms of
the rate `R̃_j` other than the defect, the inner oscillation and the outer column are bounded by the
clipped rows and by `Π_r`. The product `h_j` is bounded by the arithmetic-geometric mean inequality,
so that it needs no smallness of the charge beyond that of the counts. If the good event fails, then
one of the clipped rows or one of the `Π_r` of the block is at least the threshold, or the third
condition fails.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.Separation QuenchedIntermittency.OrderBlock
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

/-- The deterministic term `γ (1 + |log γ|²)` of the Whitney estimate. -/
@[expose] noncomputable def logTerm (γ : ℝ) : ℝ := γ * (1 + |Real.log γ| ^ 2)

/-- `√Ξ`-type terms of the scale `r`: the root row and `√Π_r`. -/
@[expose] noncomputable def rootTerm {d : ℕ} [NeZero d] (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  mainRootRow M Lh x r ω + Real.sqrt (blockPi M.gamma x ω r).toReal

/-- The linear terms of the scale `r`: both rows and `Π_r`. -/
@[expose] noncomputable def linearTerm {d : ℕ} [NeZero d] (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  mainRow M Lh x r ω + homRow M Lh x r ω + (blockPi M.gamma x ω r).toReal

theorem rootTerm_nonneg {d : ℕ} [NeZero d] (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ)
    (ω : ℤ → ShellField d) : 0 ≤ rootTerm M Lh x r ω :=
  add_nonneg (mainRootRow_nonneg _ _ _ _ _) (Real.sqrt_nonneg _)

theorem linearTerm_nonneg {d : ℕ} [NeZero d] (M : ABKModel d) (Lh : ℤ) (x : Vec d) (r : ℤ)
    (ω : ℤ → ShellField d) : 0 ≤ linearTerm M Lh x r ω :=
  add_nonneg (add_nonneg (mainRow_nonneg _ _ _ _ _) (homRow_nonneg _ _ _ _ _)) ENNReal.toReal_nonneg

private theorem logTerm_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ logTerm γ :=
  mul_nonneg hγ (by positivity)

/-- The two errors of a scale, in terms of `Ξ_r`, `Π_r` and `ε_h Ξ^h_r`. -/
private theorem exists_errors_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (x : Vec d) (Lh : ℤ), 2 ≤ Lh → ∀ r : ℤ,
          blockXi M (qibCd d) Lh x ω r ≤ 1 → blockPi M.gamma x ω r ≤ 1 →
          (∀ m : ℤ, r ≤ m → fullFieldError M m x ω r ≤
            C * (Real.sqrt (blockXi M (qibCd d) Lh x ω r).toReal +
              Real.sqrt (blockPi M.gamma x ω r).toReal + logTerm M.gamma)) ∧
          ∀ (L : ℕ) (l : ℤ), l - (L + 5) ≤ r → blockXiHom M (qibCd d) Lh x ω r ≤ 1 →
            blockFieldError M L x l ω r ≤
              C * (Real.sqrt (blockXiHom M (qibCd d) Lh x ω r).toReal +
                (3 : ℝ) ^ (-10 * (1 / 1024 : ℝ) * max 0 (((r - l + L + 4 - Lh : ℤ) : ℝ))) *
                  (Real.sqrt (blockXi M (qibCd d) Lh x ω r).toReal +
                    Real.sqrt (blockPi M.gamma x ω r).toReal + logTerm M.gamma)) := by
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := blockWhitney_error_le d hd cstar hcstar (qibCd d) qibCd_ge_hundred
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C, γ₀, hC, hγ₀, fun γ M hM hγ ↦ ?_⟩
  obtain rfl : M.gamma = γ := hM.1
  filter_upwards [h M.gamma M hM hγ] with ω hω x Lh hLh r hX hP
  obtain ⟨h₁, h₂⟩ := hω x Lh hLh r hX hP
  have hG : 0 ≤ logTerm M.gamma := logTerm_nonneg M.shellPrefix.gamma_pos.le
  have hX0 : 0 ≤ (blockXi M (qibCd d) Lh x ω r).toReal := ENNReal.toReal_nonneg
  have hP0 : 0 ≤ (blockPi M.gamma x ω r).toReal := ENNReal.toReal_nonneg
  refine ⟨fun m hm ↦ ?_, fun L l hl hH ↦ ?_⟩
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((h₁ m hm).trans ?_)
    set a := Real.sqrt (blockXi M (qibCd d) Lh x ω r).toReal with ha
    set b := Real.sqrt (blockPi M.gamma x ω r).toReal with hb
    have ha2 : (blockXi M (qibCd d) Lh x ω r).toReal = a ^ 2 := (Real.sq_sqrt hX0).symm
    have hb2 : (blockPi M.gamma x ω r).toReal = b ^ 2 := (Real.sq_sqrt hP0).symm
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    change C * ((blockXi M (qibCd d) Lh x ω r).toReal + (blockPi M.gamma x ω r).toReal +
      logTerm M.gamma ^ 2) ≤ _
    rw [ha2, hb2, mul_pow]
    refine mul_le_mul (le_self_pow₀ hC two_ne_zero) ?_ (by positivity) (by positivity)
    have := mul_nonneg ha0 hb0
    have := mul_nonneg ha0 hG
    have := mul_nonneg hb0 hG
    linarith only [‹0 ≤ a * b›, ‹0 ≤ a * logTerm M.gamma›, ‹0 ≤ b * logTerm M.gamma›]
  · have h₃ := h₂ (l - (L + 4)) (by lia)
    have hHt : blockXiHom M (qibCd d) Lh x ω r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hH
    have e₁ : blockXiHom M (qibCd d) Lh x ω r ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (blockXiHom M (qibCd d) Lh x ω r).toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hHt]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ← Real.sqrt_eq_rpow]
    have e₂ : max 0 ((r : ℝ) - ((l - (L + 4) : ℤ) : ℝ) - Lh) =
        max 0 (((r - l + L + 4 - Lh : ℤ) : ℝ)) := by
      congr 1
      push_cast
      ring
    change ENNReal.ofReal (blockFieldError M L x l ω r) ≤ ENNReal.ofReal C *
      (blockXiHom M (qibCd d) Lh x ω r ^ (1 / 2 : ℝ) + ENNReal.ofReal ((3 : ℝ) ^
        (-10 * (1 / 1024 : ℝ) * max 0 ((r : ℝ) - ((l - (L + 4) : ℤ) : ℝ) - Lh)) *
          (Real.sqrt (blockXi M (qibCd d) Lh x ω r).toReal +
            Real.sqrt (blockPi M.gamma x ω r).toReal + logTerm M.gamma))) at h₃
    rw [e₁, e₂, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₃
    exact h₃

private theorem toReal_le_of_forall_lt {Z : ℝ≥0∞} {y : ℝ} (hZ : Z ≤ 1) (hy : 0 ≤ y)
    (h : ∀ t ≤ 1, ENNReal.ofReal t < Z → t ≤ y) : Z.toReal ≤ y := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨c', hc', hc''⟩ := exists_between hc
  refine hc'.trans_le ?_
  by_cases h0 : c' ≤ 0
  · exact h0.trans hy
  have hZt : Z ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hZ
  refine h c' (hc''.le.trans ?_) ?_
  · exact (ENNReal.toReal_mono ENNReal.one_ne_top hZ).trans_eq ENNReal.toReal_one
  · exact (ENNReal.ofReal_lt_iff_lt_toReal (not_le.1 h0).le hZt).2 hc''

/-- The arithmetic-geometric mean inequality for the product `h_j`. -/
private theorem product_le {K W E X H P G x h : ℝ} (hK : 0 ≤ K) (hW : W ≤ 1) (hX : 0 ≤ X)
    (hH : 0 ≤ H) (hP : 0 ≤ P) (hG : 0 ≤ G) (hx : X ≤ x) (hh : H ≤ h)
    (hE : E ≤ K * (Real.sqrt H + W * (Real.sqrt X + Real.sqrt P + G))) :
    E * Real.sqrt P ≤ 5 * K * (x + h + P + G ^ 2) := by
  have hs₁ := Real.sq_sqrt hX
  have hs₂ := Real.sq_sqrt hP
  have hs₃ := Real.sq_sqrt hH
  have ha0 := Real.sqrt_nonneg X
  have hb0 := Real.sqrt_nonneg P
  generalize Real.sqrt X = a at *
  generalize Real.sqrt P = b at *
  generalize Real.sqrt H = c at *
  have h₅ : E ≤ K * (c + (a + b + G)) :=
    hE.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left
      (by positivity) hW) _) hK)
  have h₆ : (c + (a + b + G)) * b ≤ 5 * (a ^ 2 + c ^ 2 + b ^ 2 + G ^ 2) := by
    linarith only [sq_nonneg (c - b), sq_nonneg (a - b), sq_nonneg (G - b),
      sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg G]
  calc E * b ≤ K * (c + (a + b + G)) * b := mul_le_mul_of_nonneg_right h₅ hb0
    _ = K * ((c + (a + b + G)) * b) := by ring
    _ ≤ K * (5 * (x + h + P + G ^ 2)) :=
      mul_le_mul_of_nonneg_left (h₆.trans (by linarith only [hs₁, hs₂, hs₃, hx, hh])) hK
    _ = _ := by ring

variable {d : ℕ} [NeZero d]

/-- A failure of the first two conditions of the good event. -/
private theorem threshold_le_sum (M : ABKModel d) (Lh : ℤ) (x : Vec d) (ω : ℤ → ShellField d)
    (hX : ∀ r, ∀ t ≤ 1, ENNReal.ofReal t < blockXi M (qibCd d) Lh x ω r → t ≤ mainRow M Lh x r ω)
    (hH : ∀ r, ∀ t ≤ 1, ENNReal.ofReal t < blockXiHom M (qibCd d) Lh x ω r → t ≤ homRow M Lh x r ω)
    (hPi : ∀ r, blockPi M.gamma x ω r ≠ ∞) (L g : ℕ) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (l : ℤ)
    (hbad : ¬BlockGood M (qibCd d) Lh L g t x l ω)
    (hthird : matrixOperatorNorm (activeMatrix M L x l ω) ≤ 1 / 2 ∧ blockDefect M L x l ω ≤ 1 / 2) :
    t ≤ ∑ r ∈ Finset.Icc (l - (L + g + 7 : ℕ)) (l + 2), linearTerm M Lh x r ω := by
  have hle (r : ℤ) (hr : r ∈ Finset.Icc (l - (L + g + 7 : ℕ)) (l + 2))
      (h : t ≤ linearTerm M Lh x r ω) :
      t ≤ ∑ r ∈ Finset.Icc (l - (L + g + 7 : ℕ)) (l + 2), linearTerm M Lh x r ω :=
    h.trans (Finset.single_le_sum (f := fun r ↦ linearTerm M Lh x r ω)
      (fun r _ ↦ linearTerm_nonneg _ _ _ _ _) hr)
  by_contra hcon
  refine hbad ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, hthird⟩
  · have hr' : r ∈ Finset.Icc (l - (L + g + 7 : ℕ)) (l + 2) := by push_cast; exact hr
    constructor
    · by_contra h
      refine hcon (hle r hr' ((hX r t ht₁ (not_le.1 h)).trans ?_))
      exact (le_add_of_nonneg_right (homRow_nonneg _ _ _ _ _)).trans
        (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    · by_contra h
      refine hcon (hle r hr' ?_)
      have h₄ := (ENNReal.ofReal_lt_iff_lt_toReal ht.le (hPi r)).1 (not_le.1 h)
      exact h₄.le.trans (le_add_of_nonneg_left
        (add_nonneg (mainRow_nonneg _ _ _ _ _) (homRow_nonneg _ _ _ _ _)))
  · by_contra h
    have hr' := Finset.mem_Icc.1 hr
    refine hcon (hle r (Finset.mem_Icc.2 ⟨by push_cast; lia, by lia⟩)
      ((hH r t ht₁ (not_le.1 h)).trans ?_))
    exact (le_add_of_nonneg_left (mainRow_nonneg _ _ _ _ _)).trans
      (le_add_of_nonneg_right ENNReal.toReal_nonneg)

/-- The weight of the scale `r` in the block with the top scale `l`. -/
private noncomputable def topWeight (L : ℕ) (Lh l r : ℤ) : ℝ :=
  (3 : ℝ) ^ (-10 * (1 / 1024 : ℝ) * max 0 (((r - l + L + 4 - Lh : ℤ) : ℝ)))

private theorem topWeight_nonneg (L : ℕ) (Lh l r : ℤ) : 0 ≤ topWeight L Lh l r :=
  Real.rpow_nonneg zero_le_three _

private theorem topWeight_le_one (L : ℕ) (Lh l r : ℤ) : topWeight L Lh l r ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have := le_max_left (0 : ℝ) (((r - l + L + 4 - Lh : ℤ) : ℝ))
    linarith only [this])

private theorem topWeight_eq_one {L : ℕ} {Lh l r : ℤ} (hLh : 0 ≤ Lh) (hr : r ≤ l - (L + 5)) :
    topWeight L Lh l r = 1 := by
  have : max (0 : ℝ) (((r - l + L + 4 - Lh : ℤ) : ℝ)) = 0 := by
    refine max_eq_left ?_
    exact_mod_cast (by lia : r - l + L + 4 - Lh ≤ 0)
  rw [topWeight, this, mul_zero, Real.rpow_zero]

/-- The bound of the errors of one scale. -/
private noncomputable def scaleTerm (M : ABKModel d) (L : ℕ) (Lh : ℤ) (x : Vec d) (l r : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  homRootRow M Lh x r ω + topWeight L Lh l r * (rootTerm M Lh x r ω + logTerm M.gamma)

private theorem scaleTerm_nonneg (M : ABKModel d) (L : ℕ) (Lh : ℤ) (x : Vec d) (l r : ℤ)
    (ω : ℤ → ShellField d) : 0 ≤ scaleTerm M L Lh x l r ω :=
  add_nonneg (homRootRow_nonneg _ _ _ _ _) (mul_nonneg (topWeight_nonneg _ _ _ _)
    (add_nonneg (rootTerm_nonneg _ _ _ _ _) (logTerm_nonneg M.shellPrefix.gamma_pos.le)))

private theorem sum_le_scaleTerm (M : ABKModel d) (L : ℕ) (Lh : ℤ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) {K : ℝ} (hK : 0 ≤ K) {A B : Finset ℤ} (hAB : A ⊆ B) {E : ℤ → ℝ}
    (hE : ∀ r ∈ A, E r ≤ K * scaleTerm M L Lh x l r ω) :
    ∑ r ∈ A, E r ≤ K * ∑ r ∈ B, scaleTerm M L Lh x l r ω := by
  refine (Finset.sum_le_sum hE).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hAB
    fun r _ _ ↦ scaleTerm_nonneg _ _ _ _ _ _ _) hK

/-- The rate of a good block, from the bounds of the errors and of the rows at one environment. -/
private theorem blockRate_le_of_good (M : ABKModel d) {Lh : ℤ} (hLh : 0 ≤ Lh) (x : Vec d)
    (ω : ℤ → ShellField d) {K : ℝ} (hK0 : 0 ≤ K)
    (hE₁ : ∀ r, blockXi M (qibCd d) Lh x ω r ≤ 1 → blockPi M.gamma x ω r ≤ 1 →
      ∀ m : ℤ, r ≤ m → fullFieldError M m x ω r ≤
        K * (Real.sqrt (blockXi M (qibCd d) Lh x ω r).toReal +
          Real.sqrt (blockPi M.gamma x ω r).toReal + logTerm M.gamma))
    (hE₂ : ∀ r, blockXi M (qibCd d) Lh x ω r ≤ 1 → blockPi M.gamma x ω r ≤ 1 →
      ∀ (L : ℕ) (l : ℤ), l - (L + 5) ≤ r → blockXiHom M (qibCd d) Lh x ω r ≤ 1 →
        blockFieldError M L x l ω r ≤
          K * (Real.sqrt (blockXiHom M (qibCd d) Lh x ω r).toReal + topWeight L Lh l r *
            (Real.sqrt (blockXi M (qibCd d) Lh x ω r).toReal +
              Real.sqrt (blockPi M.gamma x ω r).toReal + logTerm M.gamma)))
    (hX : ∀ r, (∀ t ≤ 1, ENNReal.ofReal t < blockXi M (qibCd d) Lh x ω r → t ≤ mainRow M Lh x r ω) ∧
      (blockXi M (qibCd d) Lh x ω r ≤ 1 →
        Real.sqrt (blockXi M (qibCd d) Lh x ω r).toReal ≤ mainRootRow M Lh x r ω))
    (hH : ∀ r, (∀ t ≤ 1, ENNReal.ofReal t < blockXiHom M (qibCd d) Lh x ω r →
        t ≤ homRow M Lh x r ω) ∧
      (blockXiHom M (qibCd d) Lh x ω r ≤ 1 →
        Real.sqrt (blockXiHom M (qibCd d) Lh x ω r).toReal ≤ homRootRow M Lh x r ω))
    (L g : ℕ) {t : ℝ} (ht₁ : t ≤ 1) (l : ℤ) (hgood : BlockGood M (qibCd d) Lh L g t x l ω)
    {C₅ : ℝ} (hC₅ : 1 ≤ C₅) (m : ℤ) (hm : l ≤ m) :
    blockRate M m L g C₅ x l ω ≤
      blockDefect M L x l ω + blockInner M L x l ω + (outerColumn M.gamma ω x l).toReal +
      5 * K * ∑ r ∈ Finset.Ioc (l - (L + g + 7 : ℕ)) l, scaleTerm M L Lh x l r ω +
      5 * K * C₅ * (linearTerm M Lh x l ω + logTerm M.gamma ^ 2) := by
  have ht₁' : ENNReal.ofReal t ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht₁
  have hgX (r : ℤ) (hr : l - (L + g + 7) ≤ r ∧ r ≤ l) :
      blockXi M (qibCd d) Lh x ω r ≤ 1 ∧ blockPi M.gamma x ω r ≤ 1 := by
    have h := hgood.1 r (Finset.mem_Icc.2 ⟨hr.1, by lia⟩)
    exact ⟨h.1.trans ht₁', h.2.trans ht₁'⟩
  have hgH (r : ℤ) (hr : r ∈ Finset.Icc (l - ((L : ℤ) + 5)) l) :
      blockXiHom M (qibCd d) Lh x ω r ≤ 1 := (hgood.2.1 r hr).trans ht₁'
  have hroot (r : ℤ) (hr : l - (L + g + 7) ≤ r ∧ r ≤ l) :
      Real.sqrt (blockXi M (qibCd d) Lh x ω r).toReal +
        Real.sqrt (blockPi M.gamma x ω r).toReal + logTerm M.gamma ≤
          rootTerm M Lh x r ω + logTerm M.gamma :=
    add_le_add_left (add_le_add_left ((hX r).2 (hgX r hr).1) _) _
  have hsum₂ : ∑ r ∈ Finset.Icc (l - ((L : ℤ) + 5) - g) (l - (L + 5)), fullFieldError M m x ω r ≤
      K * ∑ r ∈ Finset.Ioc (l - (L + g + 7 : ℕ)) l, scaleTerm M L Lh x l r ω := by
    refine sum_le_scaleTerm M L Lh x l ω hK0 (fun r hr ↦ ?_) fun r hr ↦ ?_
    · have hr' := Finset.mem_Icc.1 hr
      exact Finset.mem_Ioc.2 ⟨by push_cast; lia, by lia⟩
    · have hr' := Finset.mem_Icc.1 hr
      have hrI : l - (L + g + 7) ≤ r ∧ r ≤ l := ⟨by lia, by lia⟩
      refine (hE₁ r (hgX r hrI).1 (hgX r hrI).2 m (by lia)).trans ?_
      refine mul_le_mul_of_nonneg_left ((hroot r hrI).trans ?_) hK0
      rw [scaleTerm, topWeight_eq_one hLh hr'.2, one_mul]
      exact le_add_of_nonneg_left (homRootRow_nonneg _ _ _ _ _)
  have hsum₁ : ∑ r ∈ Finset.Icc (l - ((L : ℤ) + 5)) l, blockFieldError M L x l ω r ≤
      K * ∑ r ∈ Finset.Ioc (l - (L + g + 7 : ℕ)) l, scaleTerm M L Lh x l r ω := by
    refine sum_le_scaleTerm M L Lh x l ω hK0 (fun r hr ↦ ?_) fun r hr ↦ ?_
    · have hr' := Finset.mem_Icc.1 hr
      exact Finset.mem_Ioc.2 ⟨by push_cast; lia, hr'.2⟩
    · have hr' := Finset.mem_Icc.1 hr
      have hrI : l - (L + g + 7) ≤ r ∧ r ≤ l := ⟨by lia, hr'.2⟩
      refine (hE₂ r (hgX r hrI).1 (hgX r hrI).2 L l hr'.1 (hgH r hr)).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add ((hH r).2 (hgH r hr))
        (mul_le_mul_of_nonneg_left (hroot r hrI) (topWeight_nonneg L Lh l r))) hK0
  have hlI : l - (L + g + 7) ≤ l ∧ l ≤ l := ⟨by lia, le_rfl⟩
  have hlE : l ∈ Finset.Icc (l - ((L : ℤ) + 5)) l := Finset.mem_Icc.2 ⟨by lia, le_rfl⟩
  have hh : blockFieldError M L x l ω l * Real.sqrt (blockPi M.gamma x ω l).toReal ≤
      5 * K * (linearTerm M Lh x l ω + logTerm M.gamma ^ 2) :=
    product_le hK0 (topWeight_le_one L Lh l l) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (logTerm_nonneg M.shellPrefix.gamma_pos.le)
      (toReal_le_of_forall_lt (hgX l hlI).1 (mainRow_nonneg M Lh x l ω) (hX l).1)
      (toReal_le_of_forall_lt (hgH l hlE) (homRow_nonneg M Lh x l ω) (hH l).1)
      (hE₂ l (hgX l hlI).1 (hgX l hlI).2 L l (by lia) (hgH l hlE))
  have hh' := mul_le_mul_of_nonneg_left hh (zero_le_one.trans hC₅)
  have hSF : 0 ≤ K * ∑ r ∈ Finset.Ioc (l - (L + g + 7 : ℕ)) l, scaleTerm M L Lh x l r ω :=
    mul_nonneg hK0 (Finset.sum_nonneg fun r _ ↦ scaleTerm_nonneg _ _ _ _ _ _ _)
  rw [blockRate]
  linarith only [hsum₁, hsum₂, hh', hSF]

/-- The rate of a good block with the top scale `l ≤ m`, and the failure of a block. The constant
does not depend on the length of the block, on `L_h` and on `ε`. -/
theorem exists_blockRate_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ K C Chom γ₀ : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ 8 ≤ Chom ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), γ ≤ ε / C → ∀ Lh : ℤ, 2 ≤ Lh → Chom * |Real.log ε| ≤ Lh →
        ∀ x : Vec d, ∀ᵐ ω ∂M.P.toMeasure, ∀ (L g : ℕ) (t : ℝ), 0 < t → t ≤ 1 → ∀ (l : ℤ),
          (BlockGood M (qibCd d) Lh L g t x l ω → ∀ C₅ : ℝ, 1 ≤ C₅ → ∀ m : ℤ, l ≤ m →
            blockRate M m L g C₅ x l ω ≤
              blockDefect M L x l ω + blockInner M L x l ω + (outerColumn M.gamma ω x l).toReal +
              K * ∑ r ∈ Finset.Ioc (l - (L + g + 7 : ℕ)) l, (homRootRow M Lh x r ω +
                (3 : ℝ) ^ (-10 * (1 / 1024 : ℝ) * max 0 (((r - l + L + 4 - Lh : ℤ) : ℝ))) *
                  (rootTerm M Lh x r ω + logTerm M.gamma)) +
              K * C₅ * (linearTerm M Lh x l ω + logTerm M.gamma ^ 2)) ∧
          (¬BlockGood M (qibCd d) Lh L g t x l ω →
            (matrixOperatorNorm (activeMatrix M L x l ω) ≤ 1 / 2 ∧ blockDefect M L x l ω ≤ 1 / 2) →
              t ≤ ∑ r ∈ Finset.Icc (l - (L + g + 7 : ℕ)) (l + 2), linearTerm M Lh x r ω) := by
  obtain ⟨K, γ₁, hK, hγ₁, h₁⟩ := exists_errors_le d hd cstar hcstar
  obtain ⟨_, -, h₂⟩ := exists_mainRow_moment d cstar hcstar
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ 1 one_pos
  obtain ⟨C, Chom, hC, hChom, h₃⟩ := exists_homRow_moment d cstar hcstar
  obtain ⟨γ₃, hγ₃, h₃⟩ := h₃ 1 one_pos
  have hK0 := zero_lt_one.trans_le hK
  refine ⟨5 * K, C, Chom, min γ₁ (min γ₂ γ₃), by linarith only [hK], hC, hChom,
    lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  intro γ M hM hR hγ ε hε hγε Lh hLh hLhε x
  filter_upwards [h₁ γ M hM (hγ.trans (min_le_left _ _)),
    (h₂ γ M hM hR (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) Lh x).1,
    (h₃ γ M hM hR (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) ε hε hγε Lh (by lia)
      hLhε x).1, ae_all_iff.2 fun r ↦ ae_countPsiS_ne_top M (s := 1 / 1024) (by norm_num) x r]
    with ω hE hX hH hPi L g t ht ht₁ l
  exact ⟨fun hgood C₅ hC₅ m hm ↦ blockRate_le_of_good M (by lia) x ω hK0.le
      (fun r h h' ↦ (hE x Lh hLh r h h').1) (fun r h h' ↦ (hE x Lh hLh r h h').2) hX hH L g ht₁ l
      hgood hC₅ m hm, threshold_le_sum M Lh x ω (fun r ↦ (hX r).1)
    (fun r ↦ (hH r).1) hPi L g ht ht₁ l⟩

end QuenchedIntermittency.OrderMoment
