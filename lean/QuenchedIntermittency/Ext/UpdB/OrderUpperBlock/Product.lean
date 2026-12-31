module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
public import AnomalousScaling.Frozen.Defs.IsShellModel
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.GoodStep
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # The upper block bound and its iteration

Steps 5d–5e of Section 11 (`sections/12-order.tex:174–224`): the two bounds of `(e.ord5.block)`
and the product `(e.ord5.prod)`. The good blocks contribute the rate `R̃_j`, and every bad block is
charged `P log C₈`, the volume factor between consecutive blocks.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

/-- **`(e.ord5.block)`** (`12-order.tex:183–186`). With `P = L + g + 7`, the fit `Φ = |∇ℓ| + K E` on
the cubes `x + □_{l + 2}` and `x + □_{l - P + 2}` of consecutive blocks satisfies
`Φ' ≤ |1 + T| e^{C₇ R̃} Φ` on the good event, and `Φ' ≤ C₈^P |1 + T| Φ` always. The constants `g`,
`K`, `C₇`, `C₈` do not depend on `L`. -/
theorem upperBlock_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    {Cd : ℝ} (hCd : 100 ≤ Cd) :
    ∃ (g : ℕ) (K C₇ C₈ : ℝ), 1 ≤ g ∧ 1 ≤ K ∧ 1 ≤ C₇ ∧ 1 ≤ C₈ ∧
      ∀ L : ℕ, ∃ t C₅ γ₀ : ℝ, 0 < t ∧ t ≤ 1 ∧ 1 ≤ C₅ ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ x : Vec d,
      ∀ᵐ ω ∂M.P.toMeasure, (∀ l, 1 ≤ matrixOperatorNorm (1 + activeMatrix M L x l ω)) ∧
      ∀ Lh : ℤ, 2 ≤ Lh → ∀ l m b : ℤ, l + 2 ≤ m → l + 2 ≤ b →
      ∀ u : H1Function (cube x b),
      IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu m ω y) (cube x b) u 0 →
      (BlockGood M Cd Lh L g t x l ω → cubeFit K x (l - (L + g + 7) + 2) u.toFun ≤
        matrixOperatorNorm (1 + activeMatrix M L x l ω) *
          Real.exp (C₇ * blockRate M m L g C₅ x l ω) * cubeFit K x (l + 2) u.toFun) ∧
      cubeFit K x (l - (L + g + 7) + 2) u.toFun ≤ C₈ ^ (L + g + 7) *
        matrixOperatorNorm (1 + activeMatrix M L x l ω) * cubeFit K x (l + 2) u.toFun := by
  obtain ⟨g, K, C₇, hg, hK, hC₇, hstep⟩ := exists_block_good_le d hd hcstar hCd
  have h3 : (1 : ℝ) ≤ 3 ^ (d + 1) := one_le_pow₀ (by norm_num)
  refine ⟨g, K, C₇, 15 * 3 ^ (d + 1), hg, hK, hC₇, by linarith only [h3], fun L ↦ ?_⟩
  obtain ⟨t, C₅, γ₀, ht, ht₁, hC₅, hγ₀, hstep⟩ := hstep L
  refine ⟨t, C₅, γ₀, ht, ht₁, hC₅, hγ₀, fun γ M hM hγ x ↦ ?_⟩
  filter_upwards [hstep γ M hM hγ x] with ω hω
  refine ⟨hω.1, fun Lh hLh l m b hlm hlb u hu ↦ ⟨fun hG ↦ hω.2 Lh hLh l m b hlm hlb hG u hu, ?_⟩⟩
  have hsub : cube x (l + 2) ⊆ cube x b := compare_cube_mono x hlb
  have h := cubeFit_child_le (x := x) hK (v := l - (L + g + 7) + 2) (l := l + 2) (n := L + g + 7)
    (by push_cast; ring) (u.memL2.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hΦ : 0 ≤ cubeFit K x (l + 2) u.toFun := cubeFit_nonneg (zero_le_one.trans hK) _ _ _
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hΦ)
  have h15 : (15 : ℝ) ≤ 15 ^ (L + g + 7) := le_self_pow₀ (by norm_num) (by omega)
  have hp : (0 : ℝ) ≤ (3 ^ (d + 1)) ^ (L + g + 7) := by positivity
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right h15 hp).trans
    (le_mul_of_one_le_right (by positivity) (hω.1 l))

open scoped Classical in
/-- `N_b`, the number of the blocks `1 ≤ j ≤ S`, with the top scales `l₀ + j P`, whose good event
fails. -/
noncomputable def badBlockCount {d : ℕ} [NeZero d] (M : ABKModel d) (Cd : ℝ) (Lh : ℤ) (L g : ℕ)
    (t : ℝ) (x : Vec d) (l₀ : ℤ) (S : ℕ) (ω : ℤ → ShellField d) : ℕ :=
  ((Finset.Icc 1 S).filter fun j : ℕ ↦
    ¬BlockGood M Cd Lh L g t x (l₀ + j * (L + g + 7 : ℕ)) ω).card

open scoped Classical in
/-- `∑_j 1_{G_j} R̃_j` over the blocks `1 ≤ j ≤ S`. -/
noncomputable def goodBlockRate {d : ℕ} [NeZero d] (M : ABKModel d) (Cd : ℝ) (m Lh : ℤ) (L g : ℕ)
    (t C₅ : ℝ) (x : Vec d) (l₀ : ℤ) (S : ℕ) (ω : ℤ → ShellField d) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 S).filter fun j : ℕ ↦ BlockGood M Cd Lh L g t x (l₀ + j * (L + g + 7 : ℕ)) ω,
    blockRate M m L g C₅ x (l₀ + j * (L + g + 7 : ℕ)) ω

theorem badBlockCount_eq {d : ℕ} [NeZero d] (M : ABKModel d) (Cd : ℝ) (Lh : ℤ) (L g : ℕ)
    (t : ℝ) (x : Vec d) (l₀ : ℤ) (S : ℕ) (ω : ℤ → ShellField d)
    [DecidablePred fun j : ℕ ↦ ¬BlockGood M Cd Lh L g t x (l₀ + j * (L + g + 7 : ℕ)) ω] :
    badBlockCount M Cd Lh L g t x l₀ S ω = ((Finset.Icc 1 S).filter fun j : ℕ ↦
      ¬BlockGood M Cd Lh L g t x (l₀ + j * (L + g + 7 : ℕ)) ω).card := by
  rw [badBlockCount]
  congr

theorem goodBlockRate_eq {d : ℕ} [NeZero d] (M : ABKModel d) (Cd : ℝ) (m Lh : ℤ) (L g : ℕ)
    (t C₅ : ℝ) (x : Vec d) (l₀ : ℤ) (S : ℕ) (ω : ℤ → ShellField d)
    [DecidablePred fun j : ℕ ↦ BlockGood M Cd Lh L g t x (l₀ + j * (L + g + 7 : ℕ)) ω] :
    goodBlockRate M Cd m Lh L g t C₅ x l₀ S ω = ∑ j ∈ (Finset.Icc 1 S).filter
      fun j : ℕ ↦ BlockGood M Cd Lh L g t x (l₀ + j * (L + g + 7 : ℕ)) ω,
        blockRate M m L g C₅ x (l₀ + j * (L + g + 7 : ℕ)) ω := by
  rw [goodBlockRate]
  congr

/-- The iteration of a good and a bad one-step bound. -/
private theorem iterate_blocks {Φ T R : ℕ → ℝ} {C B : ℝ} (p : ℕ → Prop) [DecidablePred p]
    (hT : ∀ j, 0 ≤ T j) :
    ∀ S : ℕ, (∀ j < S, p (j + 1) → Φ j ≤ T (j + 1) * Real.exp (C * R (j + 1)) * Φ (j + 1)) →
      (∀ j < S, Φ j ≤ Real.exp B * T (j + 1) * Φ (j + 1)) →
      Φ 0 ≤ Φ S * (∏ j ∈ Finset.Icc 1 S, T j) *
        Real.exp (C * ∑ j ∈ (Finset.Icc 1 S).filter p, R j +
          B * ((Finset.Icc 1 S).filter fun j ↦ ¬p j).card)
  | 0, _, _ => by simp
  | S + 1, hgood, hbad => by
    refine (iterate_blocks p hT S (fun j hj ↦ hgood j (by omega))
      fun j hj ↦ hbad j (by omega)).trans ?_
    have hP : 0 ≤ ∏ j ∈ Finset.Icc 1 S, T j := Finset.prod_nonneg fun j _ ↦ hT j
    have hI : Finset.Icc 1 (S + 1) = insert (S + 1) (Finset.Icc 1 S) :=
      (Finset.insert_Icc_right_eq_Icc_add_one (by omega)).symm
    have hn : S + 1 ∉ Finset.Icc 1 S := fun h ↦ by
      have := (Finset.mem_Icc.1 h).2
      omega
    rw [hI, Finset.prod_insert hn, Finset.filter_insert, Finset.filter_insert]
    by_cases h : p (S + 1)
    · rw [ite_eq_left h, ite_eq_right (not_not.2 h), Finset.sum_insert
        fun h' ↦ hn (Finset.mem_filter.1 h').1, mul_add, add_assoc,
        Real.exp_add (C * R (S + 1))]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hgood S (by omega) h) hP)
        (Real.exp_nonneg _)).trans_eq (by ring)
    · rw [ite_eq_right h, ite_eq_left h, Finset.card_insert_of_notMem
        fun h' ↦ hn (Finset.mem_filter.1 h').1, Nat.cast_add_one, mul_add, mul_one, ← add_assoc,
        Real.exp_add _ B]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbad S (by omega)) hP)
        (Real.exp_nonneg _)).trans_eq (by ring)

/-- **`(e.ord5.prod)`** (`12-order.tex:220–224`). The blocks have the top scales `l_j = l₀ + j P`,
`P = L + g + 7`, and `Φ_j` is the fit on `x + □_{l_j + 2}`. For every solution for the field `a_m`,
`Φ_0 ≤ Φ_S ∏_{j=1}^S |1 + T_j| exp(C₇ ∑_j 1_{G_j} R̃_j + P log C₈ N_b)`. -/
theorem upperBlock_prod (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    {Cd : ℝ} (hCd : 100 ≤ Cd) :
    ∃ (g : ℕ) (K C₇ C₈ : ℝ), 1 ≤ g ∧ 1 ≤ K ∧ 1 ≤ C₇ ∧ 1 ≤ C₈ ∧
      ∀ L : ℕ, ∃ t₀ C₅ γ₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 1 ≤ C₅ ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ x : Vec d,
      ∀ᵐ ω ∂M.P.toMeasure, ∀ Lh : ℤ, 2 ≤ Lh → ∀ t ≤ t₀, ∀ (l₀ m b : ℤ) (S : ℕ),
      l₀ + S * (L + g + 7 : ℕ) + 2 ≤ m → l₀ + S * (L + g + 7 : ℕ) + 2 ≤ b →
      ∀ u : H1Function (cube x b),
      IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu m ω y) (cube x b) u 0 →
      cubeFit K x (l₀ + 2) u.toFun ≤ cubeFit K x (l₀ + S * (L + g + 7 : ℕ) + 2) u.toFun *
        (∏ j ∈ Finset.Icc 1 S,
          matrixOperatorNorm (1 + activeMatrix M L x (l₀ + (j : ℕ) * (L + g + 7 : ℕ)) ω)) *
        Real.exp (C₇ * goodBlockRate M Cd m Lh L g t C₅ x l₀ S ω +
          (L + g + 7 : ℕ) * Real.log C₈ * badBlockCount M Cd Lh L g t x l₀ S ω) := by
  classical
  obtain ⟨g, K, C₇, C₈, hg, hK, hC₇, hC₈, hstep⟩ := upperBlock_step d hd hcstar hCd
  refine ⟨g, K, C₇, C₈, hg, hK, hC₇, hC₈, fun L ↦ ?_⟩
  obtain ⟨t₀, C₅, γ₀, ht₀, ht₁, hC₅, hγ₀, hstep⟩ := hstep L
  refine ⟨t₀, C₅, γ₀, ht₀, ht₁, hC₅, hγ₀, fun γ M hM hγ x ↦ ?_⟩
  filter_upwards [hstep γ M hM hγ x] with ω hω Lh hLh t ht l₀ m b S hSm hSb u hu
  rw [goodBlockRate_eq, badBlockCount_eq]
  let P : ℕ := L + g + 7
  let Φ (j : ℕ) := cubeFit K x (l₀ + (j : ℕ) * (P : ℤ) + 2) u.toFun
  have hexp : Real.exp ((P : ℝ) * Real.log C₈) = C₈ ^ P := by
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hC₈)]
  have hmono {j : ℕ} (hj : j < S) : l₀ + ((j + 1 : ℕ) : ℤ) * (P : ℤ) + 2 ≤
      l₀ + (S : ℤ) * (P : ℤ) + 2 := by
    have := mul_le_mul_of_nonneg_right (show ((j + 1 : ℕ) : ℤ) ≤ S by omega) (Int.natCast_nonneg P)
    linarith only [this]
  have hprev (j : ℕ) : l₀ + ((j + 1 : ℕ) : ℤ) * (P : ℤ) - (L + g + 7) + 2 = l₀ + j * (P : ℤ) + 2 := by
    dsimp only [P]
    push_cast
    ring
  have h := iterate_blocks (Φ := Φ)
    (T := fun j ↦ matrixOperatorNorm (1 + activeMatrix M L x (l₀ + (j : ℕ) * (P : ℤ)) ω))
    (R := fun j ↦ blockRate M m L g C₅ x (l₀ + (j : ℕ) * (P : ℤ)) ω) (C := C₇)
    (B := (P : ℝ) * Real.log C₈) (fun j ↦ BlockGood M Cd Lh L g t x (l₀ + (j : ℕ) * (P : ℤ)) ω)
    (fun j ↦ matrixOperatorNorm_nonneg _) S
    (fun j hj hG ↦ by
      have h' := (hω.2 Lh hLh _ m b ((hmono hj).trans hSm) ((hmono hj).trans hSb) u hu).1 (hG.mono ht)
      rwa [hprev j] at h')
    (fun j hj ↦ by
      have h' := (hω.2 Lh hLh _ m b ((hmono hj).trans hSm) ((hmono hj).trans hSb) u hu).2
      rw [hprev j] at h'
      rwa [hexp])
  simpa only [Φ, Nat.cast_zero, zero_mul, add_zero] using h

end QuenchedIntermittency.OrderBlock
