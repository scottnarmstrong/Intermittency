module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
public import AnomalousScaling.Frozen.Defs.IsShellModel
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ModelStep
import QuenchedIntermittency.Ext.UpdB.OrderWhitney.Main
import QuenchedIntermittency.Ext.UpdB.OrderWhitney.Cutoff
import QuenchedIntermittency.Ext.UpdB.OrderActive.Geometry
import AnomalousScaling.Root.Defs.Sigma

/-! # The first bound of `(e.ord5.block)` on the good event

Step 5d of Section 11 (`sections/12-order.tex:187–218`). The Whitney estimate `(e.ord5.wh)`
makes the errors small on `G_j` once `t_*` and `γ` are small, and the block step applies.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Fresh
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

/-- `γ (1 + |log γ|²)` is small for small `γ`. -/
private theorem exists_logGap_le {q : ℝ} (hq : 0 < q) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ, 0 < γ → γ ≤ γ₀ → γ * (1 + |Real.log γ| ^ 2) ≤ q := by
  have h₁ : Filter.Tendsto (fun γ : ℝ ↦ γ * (1 + |Real.log γ| ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 1 / 2 by norm_num)
    have h' := (tendsto_nhdsWithin_of_tendsto_nhds (Filter.tendsto_id (x := nhds (0 : ℝ)))
      (s := Set.Ioi 0)).add (h.pow 2)
    rw [zero_pow two_ne_zero, add_zero] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγ' : (0 : ℝ) ≤ γ := le_of_lt hγ
    rw [mul_pow, ← Real.rpow_mul_natCast hγ', sq_abs]
    norm_num
    ring
  obtain ⟨a, ha, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h₁.eventually (ge_mem_nhds hq))
  exact ⟨a, ha, fun γ hγ hγa ↦ h ⟨hγ, hγa⟩⟩

/-- `G_j` is monotone in the threshold. -/
theorem BlockGood.mono {d : ℕ} [NeZero d] {M : ABKModel d} {Cd : ℝ} {Lh : ℤ} {L g : ℕ}
    {t t' : ℝ} (h : t ≤ t') {x : Vec d} {l : ℤ} {ω : ℤ → ShellField d}
    (hG : BlockGood M Cd Lh L g t x l ω) : BlockGood M Cd Lh L g t' x l ω :=
  have h' := ENNReal.ofReal_le_ofReal h
  ⟨fun r hr ↦ ⟨(hG.1 r hr).1.trans h', (hG.1 r hr).2.trans h'⟩,
    fun r hr ↦ (hG.2.1 r hr).trans h', hG.2.2⟩

private theorem error_le_of_sq {C e X P G q : ℝ} (hC : 1 ≤ C) (hq : 0 ≤ q)
    (hG₀ : 0 ≤ G) (h : e ^ 2 ≤ C * (X + P + G ^ 2)) (hX : X ≤ q ^ 2) (hP : P ≤ q ^ 2) (hG : G ≤ q) :
    e ≤ 4 * C * q := by
  have hC₀ := zero_le_one.trans hC
  have hG2 := pow_le_pow_left₀ hG₀ hG 2
  refine le_of_sq_le_sq (h.trans ?_) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hX hP) hG2) hC₀
  have h₂ : C * q ^ 2 ≤ C * C * q ^ 2 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC₀ hC) (sq_nonneg q)
  have h₃ : 0 ≤ C * C * q ^ 2 := by positivity
  linarith only [h₁, h₂, h₃]

private theorem error_le_of_ofReal {C e q w G : ℝ} {X P H : ℝ≥0∞} (hC : 1 ≤ C) (hq : 0 ≤ q)
    (hw : w ≤ 1) (hG₀ : 0 ≤ G) (hG : G ≤ q)
    (h : ENNReal.ofReal e ≤ ENNReal.ofReal C * (H ^ (1 / 2 : ℝ) + ENNReal.ofReal
      (w * (Real.sqrt X.toReal + Real.sqrt P.toReal + G))))
    (hX : X ≤ ENNReal.ofReal (q ^ 2)) (hP : P ≤ ENNReal.ofReal (q ^ 2))
    (hH : H ≤ ENNReal.ofReal (q ^ 2)) : e ≤ 4 * C * q := by
  have hC₀ := zero_le_one.trans hC
  have hs {Y : ℝ≥0∞} (hY : Y ≤ ENNReal.ofReal (q ^ 2)) : Real.sqrt Y.toReal ≤ q :=
    (Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (sq_nonneg q) hY)).trans_eq (Real.sqrt_sq hq)
  have hH' : H ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal q := by
    refine (ENNReal.rpow_le_rpow hH (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg q) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hq]
  have hsum : w * (Real.sqrt X.toReal + Real.sqrt P.toReal + G) ≤ 3 * q := by
    refine (mul_le_of_le_one_left (by positivity) hw).trans ?_
    linarith only [hs hX, hs hP, hG]
  have h' := h.trans (mul_le_mul_right (add_le_add hH' (ENNReal.ofReal_le_ofReal hsum)) _)
  rw [← ENNReal.ofReal_add hq (by positivity), ← ENNReal.ofReal_mul hC₀,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  exact h'.trans_eq (by ring)

private theorem ratio_le_two {a b C G e : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hG : G ≤ 1 / (9 * C)) (h : |a / b - 1| + |b / a - 1| ≤ C * (3 : ℝ) ^ (1 * e) * G)
    (he : e = 2) : a ≤ 2 * b := by
  have h₃ : (3 : ℝ) ^ (1 * e) = 9 := by rw [he]; norm_num
  rw [h₃] at h
  have h₁ : C * 9 * G ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hG
    linarith only [hG]
  have h₂ : a / b ≤ 2 := by
    linarith only [h, h₁, le_abs_self (a / b - 1), abs_nonneg (b / a - 1)]
  exact (div_le_iff₀ hb).1 h₂

/-- **The first bound of `(e.ord5.block)`.** The gap `g`, the weight `K` and the constant `C₇`
do not depend on the active length `L`; the threshold `t`, the constant `C₅` in `h_j` and
the range of `γ` do. The bound holds on one event of full measure for all buffer lengths
`L_h`, all blocks, all cutoffs and all solutions; by `BlockGood.mono` every smaller threshold is
allowed. The next block has the top scale `l - (L + g + 7)`. -/
theorem exists_block_good_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    {Cd : ℝ} (hCd : 100 ≤ Cd) :
    ∃ (g : ℕ) (K C₇ : ℝ), 1 ≤ g ∧ 1 ≤ K ∧ 1 ≤ C₇ ∧
      ∀ L : ℕ, ∃ t C₅ γ₀ : ℝ, 0 < t ∧ t ≤ 1 ∧ 1 ≤ C₅ ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ x : Vec d,
      ∀ᵐ ω ∂M.P.toMeasure, (∀ l, 1 ≤ matrixOperatorNorm (1 + activeMatrix M L x l ω)) ∧
      ∀ Lh : ℤ, 2 ≤ Lh → ∀ l m b : ℤ, l + 2 ≤ m → l + 2 ≤ b → BlockGood M Cd Lh L g t x l ω →
      ∀ u : H1Function (cube x b),
      IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu m ω y) (cube x b) u 0 →
      cubeFit K x (l - (L + g + 7) + 2) u.toFun ≤
        matrixOperatorNorm (1 + activeMatrix M L x l ω) *
          Real.exp (C₇ * blockRate M m L g C₅ x l ω) * cubeFit K x (l + 2) u.toFun := by
  obtain ⟨g, ε, K, C₇, hg, hε, hε₁, hK, hC₇, hstep⟩ :=
    exists_block_shells d hd (c := 2 * (Real.sqrt cstar)⁻¹) (by positivity)
  obtain ⟨C, γ₁, hC, hγ₁, hwh⟩ := blockWhitney_error_le d hd cstar hcstar Cd hCd
  obtain ⟨_, γ₂, -, hγ₂, hroot⟩ := Root.sigmaBar_root_bounds d hcstar
  obtain ⟨C', γ₃, hC', hγ₃, hdefect⟩ := sigmaBar_defect_le_rpow d hcstar one_pos
  have hC₀ := zero_le_one.trans hC
  have hC'₀ := zero_lt_one.trans_le hC'
  refine ⟨g, K, C₇, hg, hK, hC₇, fun L ↦ ?_⟩
  obtain ⟨C₅, A, hC₅, hA, hstep⟩ := hstep L
  let W := 4 * C * (L + g + 6) + A
  have hW₁ : 1 ≤ W := by
    have : 0 ≤ 4 * C * (L + g + 6) := by positivity
    dsimp only [W]
    linarith only [this, hA]
  have hW : 0 < W := zero_lt_one.trans_le hW₁
  let q := ε / W
  have hq : 0 < q := div_pos hε hW
  have hWq : W * q = ε := mul_div_cancel₀ ε hW.ne'
  have hq₁ : q ≤ 1 := (div_le_one hW).2 (hε₁.trans hW₁)
  obtain ⟨γ₄, hγ₄, hgap⟩ := exists_logGap_le (lt_min hq (show 0 < 1 / (9 * C') by positivity))
  refine ⟨q ^ 2, C₅, min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min (1 / 1024) (1 / (L + 4 : ℕ))),
    by positivity, pow_le_one₀ hq.le hq₁, hC₅, by positivity, ?_⟩
  rintro γ M hM hγ x
  obtain ⟨h₁₂₃₄, h₅₆⟩ := le_min_iff.1 hγ
  obtain ⟨h₁₂, h₃₄⟩ := le_min_iff.1 h₁₂₃₄
  obtain ⟨hγ₁', hγ₂'⟩ := le_min_iff.1 h₁₂
  obtain ⟨hγ₃', hγ₄'⟩ := le_min_iff.1 h₃₄
  obtain ⟨hγ₅, hγ₆⟩ := le_min_iff.1 h₅₆
  have hMγ : M.gamma = γ := hM.1
  have hγ0 : 0 < γ := hMγ ▸ M.shellPrefix.gamma_pos
  obtain ⟨hGq, hGσ⟩ := le_min_iff.1 (hgap γ hγ0 hγ₄')
  have hG₀ : 0 ≤ γ * (1 + |Real.log γ| ^ 2) := by positivity
  have hγL : γ * (L + 4 : ℕ) ≤ 1 := (le_div_iff₀ (by positivity)).1 hγ₆
  have hσ₂ (l : ℤ) : sigmaBar M (l + 2) ≤ 2 * sigmaBar M l :=
    ratio_le_two (Annealed.sigmaBar M l).2 hC'₀ hGσ
      (hdefect γ M hM hγ₃' l (l + 2) (by omega)) (by push_cast; ring)
  have htrace : ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℤ, Matrix.trace (oneShellStationary x (ω k)) = 0 :=
    ae_all_iff.2 fun k ↦ ae_trace_oneShellStationary M γ cstar hM k x
  filter_upwards [htrace, hwh γ M hM hγ₁', Cutoff.ae_lowerTailGood M] with ω hω hwhω htail
  have hone (l : ℤ) : 1 ≤ matrixOperatorNorm (1 + activeMatrix M L x l ω) :=
    OrderActive.one_le_activeMatrix_norm _ (by
      rw [activeMatrix, Matrix.trace_smul, Matrix.trace_sum]
      simp only [hω, Finset.sum_const_zero, smul_zero])
  refine ⟨hone, fun Lh hLh l m b hlm hlb hgood u hu ↦ ?_⟩
  obtain ⟨hG1, hG2, hT, hdef⟩ := hgood
  rw [hMγ] at hG1
  have hle1 {Y : ℝ≥0∞} (hY : Y ≤ ENNReal.ofReal (q ^ 2)) : Y ≤ 1 :=
    hY.trans (ENNReal.ofReal_le_one.2 (pow_le_one₀ hq.le hq₁))
  -- the errors on the scales of the good event
  have hfull (r : ℤ) (h₁ : l - (L + g + 7) ≤ r) (h₂ : r ≤ l + 2) :
      fullFieldError M m x ω r ≤ 4 * C * q := by
    obtain ⟨hX, hP⟩ := hG1 r (Finset.mem_Icc.2 ⟨h₁, h₂⟩)
    exact error_le_of_sq hC hq.le hG₀ ((hwhω x Lh hLh r (hle1 hX) (hle1 hP)).1 m (h₂.trans hlm))
      (ENNReal.toReal_le_of_le_ofReal (sq_nonneg q) hX)
      (ENNReal.toReal_le_of_le_ofReal (sq_nonneg q) hP) hGq
  have hfield (r : ℤ) (h₁ : l - (L + 5) ≤ r) (h₂ : r ≤ l) :
      blockFieldError M L x l ω r ≤ 4 * C * q := by
    obtain ⟨hX, hP⟩ := hG1 r (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    exact error_le_of_ofReal hC hq.le (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_left _ _))) hG₀ hGq
      ((hwhω x Lh hLh r (hle1 hX) (hle1 hP)).2 (l - (L + 4)) (by omega)) hX hP
      (hG2 r (Finset.mem_Icc.2 ⟨h₁, h₂⟩))
  have hCq : 0 ≤ 4 * C * q := by positivity
  have hA₀ : 0 ≤ A * q := by positivity
  have hWq' : 4 * C * q * (L + g + 6) + A * q = ε := by
    rw [← hWq]
    dsimp only [W]
    ring
  have hsum (c v : ℤ) (n : ℕ) (hn : (n : ℤ) = v + 1 - c) (hn' : (n : ℝ) ≤ L + g + 6) (f : ℤ → ℝ)
      (hf : ∀ r, c ≤ r → r ≤ v → f r ≤ 4 * C * q) : ∑ r ∈ Finset.Icc c v, f r ≤ ε := by
    refine (Finset.sum_le_card_nsmul _ _ (4 * C * q) fun r hr ↦
      hf r (Finset.mem_Icc.1 hr).1 (Finset.mem_Icc.1 hr).2).trans ?_
    rw [Int.card_Icc, ← hn, Int.toNat_natCast, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left hn' hCq
    linarith only [this, hWq', hA₀]
  have hL₀ : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hg₀ : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hsmall : 4 * C * q ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L + g + 6 by linarith only [hL₀, hg₀]) hCq
    linarith only [h₁, hWq', hA₀, hε₁]
  have hPl : blockPi M.gamma x ω l ≤ ENNReal.ofReal (q ^ 2) := by
    rw [hMγ]
    exact (hG1 l (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).2
  have hR : Real.sqrt (blockPi M.gamma x ω l).toReal ≤ q :=
    (Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (sq_nonneg q) hPl)).trans_eq
      (Real.sqrt_sq hq.le)
  have hAR := mul_le_mul_of_nonneg_left hR (zero_le_one.trans hA)
  have h := hstep M (hMγ.trans_le hγ₅) (by rwa [hMγ]) ω htail x l m b hlm hlb
    ((hroot M hM.2.1 (hMγ.trans_le hγ₂') _ _ le_rfl).1) (hσ₂ l)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPl)
    (hAR.trans (by
      have : 0 ≤ 4 * C * q * (L + g + 6) := by positivity
      linarith only [this, hWq', hε₁]))
    ((hfull l (by omega) (by omega)).trans hsmall) ((hfull (l + 2) (by omega) le_rfl).trans hsmall)
    (hsum _ _ (L + 6) (by push_cast; ring) (by push_cast; linarith only [hg₀]) _ hfield)
    (hsum _ _ (g + 1) (by push_cast; ring) (by push_cast; linarith only [hL₀]) _
      fun r h₁ h₂ ↦ hfull r (by omega) (by omega))
    (hone l) (hT.trans (by norm_num)) (hdef.trans (by norm_num)) u hu
  rwa [show l - (L + g + 7) + 2 = l - (L + 5) - g by ring]

end QuenchedIntermittency.OrderBlock
