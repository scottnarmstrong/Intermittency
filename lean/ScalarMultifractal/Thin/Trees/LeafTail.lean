module

public import ScalarMultifractal.Thin.Trees.SeedTests
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.ExceptionalLeaves.ErrorCount
import ScalarMultifractal.ExceptionalLeaves.UpperShells
import ScalarMultifractal.One.Blocks.Sums

/-! # Most leaves have many good ancestors (Lemma 9.9, Step 2)

Source: `sections/09-thin.tex:106`. Among the `T` cells of the scales `l_i = -(k + 2) + (i + 1) Δ`
around a point `z` of `closure A_*` at least half are not good with probability at most `C e^{-T}`: the
errors of the tests `(b', t')` are counted by Lemma 5.4(a) of AZ, the shells above by their Gaussian
moments, and the chosen seeds fail independently. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local ScalarMultifractal.Thin.Block
open scoped ENNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The cell of scale `l_i` around `z` is good: it passes the tests `(b', t')` and its chosen seed
passes. -/
@[expose] def AncGood [NeZero d] (γ : ℝ) (M : ABKModel d) (b : ℕ) (t : ℝ) (b' : ℕ) (t' : ℝ)
    (S : ℤ → Vec d → Set (ℤ → ShellField d)) (l : ℤ) (z : Vec d) (ω : ℤ → ShellField d) : Prop :=
  PassesTests γ M b' t' (latticePt l (cellOf l z)) l ω ∧ SeedGood γ M b t S l (seedCentre b l z) ω

private theorem level_injective (k : ℕ) {Δ : ℕ} (hΔ : 0 < Δ) : Function.Injective (level k Δ) :=
  (strictMono_nat_of_lt_succ fun i ↦ by have := level_add (k := k) (Δ := Δ) i.lt_succ_self; lia).injective

open Classical in
/-- **Most points have many good cells.** -/
theorem exists_measure_ancestors_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    (b : ℕ) {t : ℝ} (ht : 0 < t) (b' : ℕ) {t' : ℝ} (ht' : 0 < t') {Δ : ℕ}
    (hΔ : 1 + 9 * √d ≤ 5 / 18 * 3 ^ Δ) (hbΔ : b' + 1 ≤ Δ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ γ₀ → ∀ (S : ℤ → Vec d → Set (ℤ → ShellField d)) (k T : ℕ), 4 * (T * Δ) ≤ k → 1 ≤ T →
      2 * (b' + 2) ≤ k →
      (∀ (r : ℤ) (x : Vec d), -((k : ℤ) + 2) - b - 4 ≤ r → r ≤ -2 → cube x r ⊆ cube 0 0 →
        (∀ U : Set (Vec d), closure (cube x (r + 2)) ⊆ U →
          MeasurableSet[sigmaLE M (r + 2) U] (S r x)) ∧
        M.P.toMeasure (S r x)ᶜ ≤ ENNReal.ofReal (Real.exp (-12) / 3)) →
      ∀ z ∈ closure (cube (0 : Vec d) (-2)),
        M.P.toMeasure {ω | T ≤ 2 * (Finset.univ.filter fun i : Fin T ↦
          ¬AncGood γ M b t b' t' S (level k Δ i) z ω).card} ≤
          ENNReal.ofReal ((2 * (b' + 2) + 2) * Real.exp (-(T : ℝ))) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_measure_card_seed_le d hd cstar hc b ht (Real.exp_pos (-12)) hΔ
  obtain ⟨C, γ₂, hC, hγ₂, H₂⟩ := ExceptionalLeaves.exists_errorCount_tail d hd hc ht'
  obtain ⟨c, hc0, H₃⟩ := ExceptionalLeaves.exists_upperShell_gaussian d
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hΔ0 : 0 < Δ := by omega
  have hΔr : (0 : ℝ) < Δ := Nat.cast_pos.2 hΔ0
  have hbr : (b' : ℝ) + 1 ≤ Δ := by exact_mod_cast hbΔ
  set ϑ : ℝ := 1 / (20 * Δ * (b' + 2)) with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  refine ⟨min (min γ₁ γ₂) (min (min (ϑ / C) (1 / (20 * (b' + 2) * C))) ((c / (12 * d ^ 3)) ^ 4)),
    by positivity, fun γ M hM hR hγ S k T hT hT1 hk hS z hz ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have g₁ : γ ≤ γ₁ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g₂ : γ ≤ γ₂ := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g₃ : C * γ ≤ ϑ := by
    have := hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    rwa [le_div_iff₀' hC0] at this
  have g₄ : γ ≤ 1 / (20 * (b' + 2) * C) :=
    hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have g₅ : γ ≤ (c / (12 * d ^ 3)) ^ 4 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  let n := (T + 5) / 6
  have hn : T ≤ 6 * n := by omega
  have hTn := One.two_pow_mul_exp_pow_le (k := T) (n := n) (a := 12) (b := T) (by
    have : (T : ℝ) ≤ 6 * n := by exact_mod_cast hn
    linarith only [this])
  let badE (ω : ℤ → ShellField d) (l : ℤ) := ∃ r ∈ Finset.Icc (l + 2) (l + 2 + b'), ∃ m'' ≥ r,
    t' < cubeError M m'' (latticePt l (cellOf l z)) r (1 / 32) ω
  let badZ (ω : ℤ → ShellField d) (l : ℤ) :=
    γ ^ (-(1 / 8) : ℝ) < upperShellSize γ (latticePt l (cellOf l z)) l ω
  let badS (ω : ℤ → ShellField d) (l : ℤ) := ¬SeedGood γ M b t S l (seedCentre b l z) ω
  let cnt (p : ℤ → Prop) := (Finset.univ.filter fun i : Fin T ↦ p (level k Δ i)).card
  have hlev (i : Fin T) : level k Δ i + 2 + b' ≤ -2 := by have := level_le i.2 hT; lia
  have hsplit (ω : ℤ → ShellField d) (i : Fin T) (h : ¬AncGood γ M b t b' t' S (level k Δ i) z ω) :
      badE ω (level k Δ i) ∨ badZ ω (level k Δ i) ∨ badS ω (level k Δ i) := by
    by_contra! hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    simp only [badE, badZ, badS, not_exists, not_and, not_lt, not_not] at h1 h2 h3
    have hl := hlev i
    exact h ⟨⟨cube_subset_zero hz (Cells.mem_closure_cube_cellOf _ z) (by lia) hl, by lia,
      fun r hr ↦ h1 r hr 0 (by have := Finset.mem_Icc.1 hr; lia),
      h1 _ (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩) _ le_rfl, h2⟩, h3⟩
  have hsub : {ω | T ≤ 2 * (Finset.univ.filter fun i : Fin T ↦
      ¬AncGood γ M b t b' t' S (level k Δ i) z ω).card} ⊆
      {ω | n ≤ cnt (badE ω)} ∪ ({ω | n ≤ cnt (badZ ω)} ∪ {ω | n ≤ cnt (badS ω)}) := by
    intro ω hω
    have h1 : (Finset.univ.filter fun i : Fin T ↦ ¬AncGood γ M b t b' t' S (level k Δ i) z ω).card ≤
        cnt (badE ω) + (cnt (badZ ω) + cnt (badS ω)) := by
      refine (Finset.card_le_card fun i hi ↦ ?_).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hsplit ω i hi
    have h2 : T ≤ 2 * _ := hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    omega
  -- a count over the levels is at most the count over a set of scales
  have hcount (p : ℤ → Prop) (A : Finset ℤ) (hA : ∀ i : Fin T, level k Δ i ∈ A) :
      cnt p ≤ (A.filter p).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ level k Δ i) (fun i hi ↦ ?_) fun i _ j _ hij ↦
      Fin.ext (level_injective k hΔ0 hij)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hA i, (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2⟩)
  -- the errors
  have hE : M.P.toMeasure {ω | n ≤ cnt (badE ω)} ≤
      ENNReal.ofReal ((b' + 2) * (2 * Real.exp (-(T : ℝ)))) := by
    set s : ℤ := -((k : ℤ) + 2) + 2 with hs
    set e : ℤ := -((k : ℤ) + 2) + T * Δ + 2 + b' with he
    have hes : (e : ℝ) - s + 1 = T * Δ + (b' + 1) := by rw [hs, he]; push_cast; ring
    have hse : s ≤ e := by rw [hs, he]; have : (0 : ℤ) ≤ T * Δ := by positivity
                           lia
    have hϑ1 : ϑ ≤ 1 := by
      rw [hϑ, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ0
      nlinarith [(Nat.cast_nonneg b' : (0 : ℝ) ≤ b')]
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((H₂ γ M hM hR g₂ b' z s e hse ϑ ⟨g₃, hϑ1⟩).trans (ENNReal.ofReal_le_ofReal ?_))
    · have h1 := le_trans (α := ℕ) hω (hcount (badE ω) (Finset.Icc (s - 2) (e - 2 - b')) fun i ↦ by
        have h1 := le_level k Δ i
        have h2 : ((i : ℕ) + 1 : ℤ) * Δ ≤ T * Δ := mul_le_mul_of_nonneg_right (by lia) (by lia)
        have h3 : level k Δ i = -((k : ℤ) + 2) + ((i : ℕ) + 1) * Δ := rfl
        exact Finset.mem_Icc.2 ⟨by lia, by rw [h3, he]; linarith only [h2]⟩)
      have h2 : (T : ℝ) ≤ 6 * n := by exact_mod_cast hn
      have h3 := (Nat.cast_le (α := ℝ)).2 h1
      have h4 : (b' + 2) * (ϑ * ((e : ℝ) - s + 1)) = T / 20 + (b' + 1) / (20 * Δ) := by
        rw [hes, hϑ]; field_simp
      have h5 : ((b' : ℝ) + 1) / (20 * Δ) ≤ 1 / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hbr]
      change (b' + 2) * (ϑ * ((e : ℝ) - s + 1)) < _
      rw [h4]
      refine lt_of_lt_of_le ?_ h3
      linarith only [h2, h5, hTr]
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
        (by positivity)
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), hes]
      rw [le_div_iff₀ (by positivity)] at g₄
      have h1 : ϑ * (T * Δ) = T / (20 * (b' + 2)) := by rw [hϑ]; field_simp
      have h2 : (T : ℝ) * (C * γ) ≤ T / (20 * (b' + 2)) := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left g₄ (zero_le_one.trans hTr)
        linarith only [this]
      have h3 : 0 ≤ ϑ * ((b' : ℝ) + 1) := by positivity
      linarith only [h1, h2, h3]
  -- the shells above
  have hZ : M.P.toMeasure {ω | n ≤ cnt (badZ ω)} ≤ ENNReal.ofReal (Real.exp (-(T : ℝ))) := by
    let A : Finset ℤ := Finset.univ.image fun i : Fin T ↦ level k Δ i
    have hA : A.card ≤ T := Finset.card_image_le.trans_eq (by simp)
    have h := (H₃ γ cstar M hM A (fun l hl ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
      have := hlev i
      lia) (fun l ↦ cellOf l z) z fun l _ ↦ Cells.mem_closure_cube_cellOf l z).2 n
        (γ ^ (-(1 / 8) : ℝ)) (by positivity)
    refine (measure_mono fun ω hω ↦ ?_).trans (h.trans (le_trans ?_ hTn))
    · exact le_trans (α := ℕ) hω (hcount (badZ ω) A fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · refine mul_le_mul' (pow_le_pow_right₀ (by norm_num) hA) ?_
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : (γ ^ (-(1 / 8) : ℝ)) ^ 2 = (γ ^ (1 / 4 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hγ0.le, ← Real.rpow_neg hγ0.le]
        norm_num
      have h2 : γ ^ (1 / 4 : ℝ) ≤ c / (12 * d ^ 3) := by
        refine (Real.rpow_le_rpow hγ0.le g₅ (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have h3 : 12 ≤ c / d ^ 3 * (γ ^ (1 / 4 : ℝ))⁻¹ := by
        have h4 : 0 < γ ^ (1 / 4 : ℝ) := by positivity
        rw [← div_eq_mul_inv, le_div_iff₀ h4]
        refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq ?_
        field_simp
      rw [h1]
      have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
      linarith only [this]
  have hF : M.P.toMeasure {ω | n ≤ cnt (badS ω)} ≤ ENNReal.ofReal (Real.exp (-(T : ℝ))) := by
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((H₁ γ M hM hR g₁ S k T hT hS z hz n).trans hTn)
    have h : n ≤ cnt (badS ω) := hω
    change n ≤ _
    convert h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hE
    ((measure_union_le _ _).trans (add_le_add hZ hF))).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end ScalarMultifractal.Thin.Trees
