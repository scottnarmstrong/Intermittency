module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.cubeError
public import ScalarMultifractal.One.Diff.Core.Grid
public import ScalarMultifractal.One.Diff.Core.Variables
import IntermittentField.Frozen.pathError_eq_cubeError
import Mathlib.Analysis.Complex.Exponential
import ScalarMultifractal.One.Diff.Core.Counts
import ScalarMultifractal.One.Diff.Core.Split

/-! # Claim B: the test (T1) along an address

Source: `sections/14b-one.tex:352-436`. The address of the cell `I` is that of its centre `x`; the cells
`Q^{(t)}_buf` and `Q_j` are the cells of the scales `n_t` and `r_j` which contain `x`. (B2) is
`measurable_xiPart` and `measurable_psiPart`: the local variables involve `x` only through the centre of
the cell of scale `n_t`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- `Ξ^loc_k`. -/
@[expose] noncomputable def xiLoc [NeZero d] (M : ABKModel d) (G : BlockGrid) (t : ℕ) (k : ℤ) (x : Vec d) :
    (ℤ → ShellField d) → ℝ≥0∞ :=
  xiPart M (G.marks t) (cellCentre (G.buf t) x) (Set.Ici (G.buf t + 2)) k

/-- `Ψ^loc_k`. -/
@[expose] noncomputable def psiLoc (γ : ℝ) (G : BlockGrid) (t : ℕ) (k : ℤ) (x : Vec d) :
    (ℤ → ShellField d) → ℝ≥0∞ :=
  psiPart γ (G.marks t) (cellCentre (G.buf t) x) (Set.Icc (G.buf t + 2) (G.top t)) k

/-- `Ξ^fine_k`. -/
@[expose] noncomputable def xiFine [NeZero d] (M : ABKModel d) (G : BlockGrid) (t : ℕ) (k : ℤ) (x : Vec d) :
    (ℤ → ShellField d) → ℝ≥0∞ :=
  xiPart M ∅ x (Set.Iio (G.buf t + 2)) k

/-- `Ψ^fine_k`. -/
@[expose] noncomputable def psiFine (γ : ℝ) (G : BlockGrid) (t : ℕ) (k : ℤ) (x : Vec d) :
    (ℤ → ShellField d) → ℝ≥0∞ :=
  psiPart γ (G.marks t) (cellCentre (G.buf t) x) (Set.Iio (G.buf t + 2)) k

/-- `Ψ^coarse_k`. -/
@[expose] noncomputable def psiCoarse (γ : ℝ) (G : BlockGrid) (t : ℕ) (k : ℤ) (x : Vec d) :
    (ℤ → ShellField d) → ℝ≥0∞ :=
  psiPart γ (G.marks t) (cellCentre (G.buf t) x) (Set.Ioi (G.top t)) k

/-- The centre of the path of the buffer cell at the scales of the block `j` is the centre of `Q_j`. -/
theorem pathCentre_marks (G : BlockGrid) {t j : ℕ} (hj : j ∈ G.blocks t) {k : ℤ} (hk : k ∈ G.scales j)
    (x : Vec d) :
    pathCentre (G.marks t) k (cellCentre (G.buf t) x) = cellCentre (G.test j) x := by
  have hk1 := (Set.mem_Icc.1 hk).1
  have hk2 := (Set.mem_Icc.1 hk).2
  have hm : G.test j - 1 ∈ G.marks t := Finset.mem_image_of_mem (fun j ↦ G.test j - 1) hj
  rw [pathCentre_eq hm (by lia) fun s hs hsk ↦ ?_,
    sub_add_cancel, ← cellCentre]
  · exact cellCentre_cellCentre (by have := G.buf_le_test hj; have : (0 : ℤ) ≤ G.s₁ * G.H := by positivity
                                    lia) x
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    rcases lt_or_ge i j with h | h
    · have := G.test_add_le h; lia
    · rcases h.eq_or_lt with rfl | h
      · rfl
      · have := G.test_add_le h; lia

/-- **(B1).** If the test (T1) of the cell `Q_j` fails at the scale `k` with the tolerance `ε`, one of the five
variables exceeds `t_*/4`. -/
theorem exists_claimB_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε : ℝ} (hcstar : 0 < cstar)
    (hε : 0 < ε) :
    ∃ tst γ₀ : ℝ, tst ∈ Set.Ioc 0 1 ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      γ ≤ γ₀ → ∀ᵐ ω ∂M.P.toMeasure, ∀ (G : BlockGrid) (t : ℕ) (i : ℤ) (p : Fin d → ℤ), i ≤ G.buf t →
        ∀ j ∈ G.blocks t, ∀ k ∈ G.scales j, ∀ m ≥ k,
        ε < cubeError M m (cellCentre (G.test j) (latticePt i p)) k (1 / 32) ω →
        ENNReal.ofReal (tst / 4) < xiLoc M G t k (latticePt i p) ω ∨
          ENNReal.ofReal (tst / 4) < psiLoc γ G t k (latticePt i p) ω ∨
          ENNReal.ofReal (tst / 4) < xiFine M G t k (latticePt i p) ω ∨
          ENNReal.ofReal (tst / 4) < psiFine γ G t k (latticePt i p) ω ∨
          ENNReal.ofReal (tst / 4) < psiCoarse γ G t k (latticePt i p) ω := by
  obtain ⟨tst, γ₀, h1, h2, H⟩ := exists_two_centre d hd hcstar hε
  refine ⟨tst, γ₀, h1, h2, fun γ M hM hγ ↦ ?_⟩
  filter_upwards [H γ M hM hγ] with ω hω G t i p hi j hj k hk m hm herr
  have h0 : (0 : ℤ) ≤ G.s₁ * G.H := by positivity
  have hb := G.buf_le_test hj
  have hk1 := (Set.mem_Icc.1 hk).1
  refine hω (G.marks t) (G.buf t) i (G.top t) p hi (fun s hs ↦ ?_) k (by lia) ⟨m, hm, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
    have := G.buf_le_test ha
    lia
  · rw [pathError_eq_cubeError M _ ω _ hm, ← cellCentre, pathCentre_marks G hj hk]
    exact herr

/-- **(B3).** The probability that more than `M'/8` blocks `j ∈ J_t` have `Ξ^loc_k > v` or `Ψ^loc_k > v` at a scale of
their test is at most `2 exp(-c_W M/γ)`. -/
theorem exists_claimB_three (d : ℕ) [NeZero d] {cstar v : ℝ} (hcstar : 0 < cstar) (hv : 0 < v) (b : ℕ) :
    ∃ cW γ₀ : ℝ, 0 < cW ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ (G : BlockGrid), G.b = b → 10 * G.s₁ ≤ G.M →
      ∀ (t : ℕ) (x : Vec d) [∀ ω, DecidablePred fun j ↦ ∃ k ∈ G.scales j,
        ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω],
        M.P.toMeasure {ω | ((G.blocks t).card : ℝ) / 8 < ((G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j,
          ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω).card} ≤
          ENNReal.ofReal (2 * Real.exp (-(cW * G.M / γ))) := by
  classical
  obtain ⟨c₁, γ₁, hc₁, hγ₁, H₁⟩ := exists_xi_count d hcstar hv
  obtain ⟨c₂, γ₂, hc₂, hγ₂, H₂⟩ := exists_psi_count d (cstar := cstar) hv
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  refine ⟨7 * c / 320, min (min γ₁ γ₂) (c / (32 * (b + 1))), by positivity,
    lt_min (lt_min hγ₁ hγ₂) (by positivity), fun γ M hM hR hγ G hG hs t x _ ↦ ?_⟩
  simp only [le_min_iff] at hγ
  obtain ⟨⟨hγa, hγb⟩, hγc⟩ := hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let K : Finset ℤ := (G.blocks t).biUnion fun j ↦ Finset.Icc (G.test j + 2) (G.test j + 2 + G.b)
  have hK : (K.card : ℝ) ≤ (b + 1) * (G.blocks t).card := by
    have h1 : K.card ≤ (G.blocks t).card * (b + 1) := Finset.card_biUnion_le_card_mul _ _ _ fun j _ ↦ by
      rw [Int.card_Icc, ← hG]; lia
    rw [mul_comm]; exact_mod_cast h1
  -- the blocks which fail are at most the scales which fail
  have hcount (P : ℤ → Prop) : ((G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j, P k).card ≤
      (K.filter fun k ↦ ∃ k' ∈ ({k} : Set ℤ), P k').card := by
    choose! f hf hP using fun j (h : ∃ k ∈ G.scales j, P k) ↦ h
    refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) fun i hi j hj hij ↦ ?_
    · obtain ⟨hj, h⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
        ⟨j, hj, Finset.mem_Icc.2 (Set.mem_Icc.1 (hf j h))⟩, _, rfl, hP j h⟩)
    · have h1 := Set.mem_Icc.1 (hf i (Finset.mem_filter.1 hi).2)
      have h2 := Set.mem_Icc.1 (hf j (Finset.mem_filter.1 hj).2)
      rw [hij] at h1
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := G.test_add_le h; lia
      · have := G.test_add_le h; lia
  have hM' : 7 / 10 * (G.M : ℝ) ≤ (G.blocks t).card := by
    rw [G.card_blocks]
    have h1 : 7 * G.M ≤ 10 * (G.M - 3 * G.s₁) := by lia
    have h2 : (7 : ℝ) * G.M ≤ 10 * ((G.M - 3 * G.s₁ : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hrate {a : ℝ} (ha : c ≤ a) : Real.exp (K.card - a / γ * (3 : ℝ) ^ (((0 : ℕ) : ℝ) / 4096) *
      ((G.blocks t).card / 16)) ≤ Real.exp (-(7 * c / 320 * G.M / γ)) := by
    refine Real.exp_le_exp.2 ?_
    rw [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    have h1 : (b + 1 : ℝ) ≤ c / γ / 32 := by
      rw [le_div_iff₀ (by positivity)] at hγc
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    have h2 : c / γ * ((G.blocks t).card / 16) ≤ a / γ * ((G.blocks t).card / 16) := by gcongr
    have h3 : (b + 1 : ℝ) * (G.blocks t).card ≤ c / γ / 32 * (G.blocks t).card := by gcongr
    have h4 : c / γ / 32 * (7 / 10 * G.M) ≤ c / γ / 32 * (G.blocks t).card := by gcongr
    have h5 : 7 * c / 320 * G.M / γ = c / γ / 32 * (7 / 10 * G.M) := by ring
    rw [h5]
    linarith
  have h1 := H₁ γ M hM hR hγa (G.marks t) (cellCentre (G.buf t) x) K (pos := id)
    Function.injective_id.injOn (fun k ↦ {k}) (fun _ ↦ Set.Ici (G.buf t + 2)) 0
    (by rintro k - _ rfl ι - hι; exact ⟨by rw [id, abs_of_nonneg (by lia)], by lia⟩)
    ((G.blocks t).card / 16)
  have h2 := H₂ γ M hM hγb (fun _ ↦ G.marks t) (fun _ ↦ cellCentre (G.buf t) x) K (pos := id)
    Function.injective_id.injOn (fun k ↦ {k}) (fun _ ↦ Set.Icc (G.buf t + 2) (G.top t)) 0
    (by rintro k - _ rfl ι -; exact ⟨le_rfl, abs_nonneg _⟩)
    ((G.blocks t).card / 16)
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans ((add_le_add
    (h1.trans (ENNReal.ofReal_le_ofReal (hrate (min_le_left _ _))))
    (h2.trans (ENNReal.ofReal_le_ofReal (hrate (min_le_right _ _))))).trans_eq ?_))
  · by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
    replace hω : ((G.blocks t).card : ℝ) / 8 < ((G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j,
        ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω).card := by
      convert Set.mem_ofPred_eq ▸ hω
    have h3 := hcount fun k ↦ ENNReal.ofReal v < xiLoc M G t k x ω
    have h4 := hcount fun k ↦ ENNReal.ofReal v < psiLoc γ G t k x ω
    have h5 : ((G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j,
        ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω).card ≤
        ((G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j, ENNReal.ofReal v < xiLoc M G t k x ω).card +
        ((G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j, ENNReal.ofReal v < psiLoc γ G t k x ω).card := by
      refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
      obtain ⟨hj, k, hk, h | h⟩ := Finset.mem_filter.1 hj
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, k, hk, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, k, hk, h⟩)
    have h6 := h5.trans (add_le_add h3 h4)
    have h7 := (Nat.cast_le (α := ℝ)).2 h6
    push_cast at h7
    have h8 : ((K.filter fun k ↦ ∃ k' ∈ ({k} : Set ℤ), ENNReal.ofReal v < xiLoc M G t k' x ω).card : ℝ) <
        (G.blocks t).card / 16 := hn.1
    have h9 : ((K.filter fun k ↦ ∃ k' ∈ ({k} : Set ℤ), ENNReal.ofReal v < psiLoc γ G t k' x ω).card : ℝ) <
        (G.blocks t).card / 16 := hn.2
    linarith
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- The number of blocks from which the tails of (B4) hold. -/
private theorem exists_large_M (d H : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ M₁ : ℕ, 20 ≤ M₁ ∧ ∀ M s₁ : ℕ, M₁ ≤ M → M < 10 * s₁ + 10 → 0 < H →
      1 + 100 * d * Real.log 3 * M * H ≤ q * (3 : ℝ) ^ (((s₁ * H : ℕ) : ℝ) / 4096) := by
  have h3 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  set δ := Real.log 3 / 40960 with hδ
  have hδ0 : 0 < δ := by positivity
  set A := 100 * d * Real.log 3 * H with hA
  refine ⟨max 20 ⌈8 * (1 + A) / (q * δ ^ 2)⌉₊, le_max_left _ _, fun M s₁ hM hs hH ↦ ?_⟩
  have hM1 : (20 : ℝ) ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have hM2 : 8 * (1 + A) / (q * δ ^ 2) ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hM)
  rw [div_le_iff₀ (by positivity)] at hM2
  have h1 : δ * (M / 2) ≤ Real.log 3 * (((s₁ * H : ℕ) : ℝ) / 4096) := by
    have h2 : (M : ℝ) ≤ 10 * s₁ + 9 := by exact_mod_cast (by lia : M ≤ 10 * s₁ + 9)
    have h4 : (s₁ : ℝ) ≤ ((s₁ * H : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right s₁ hH
    rw [hδ]
    calc _ = Real.log 3 * (M / 20 / 4096) := by ring
      _ ≤ _ := by gcongr; linarith
  rw [Real.rpow_def_of_pos three_pos]
  have h5 : (δ * (M / 2)) ^ 2 / 2 ≤ Real.exp (δ * (M / 2)) := by
    linarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ δ * (M / 2 : ℝ) by positivity),
      show 0 ≤ δ * (M / 2 : ℝ) by positivity]
  calc 1 + 100 * d * Real.log 3 * M * H ≤ (1 + A) * M := by rw [hA]; linarith
    _ = 8 * (1 + A) * M / 8 := by ring
    _ ≤ M * (q * δ ^ 2) * M / 8 := by gcongr
    _ = q * ((δ * (M / 2)) ^ 2 / 2) := by ring
    _ ≤ _ := by gcongr; exact h5.trans (Real.exp_le_exp.2 h1)

/-- **(B4).** For `M ≥ M₁` the probability that more than `α T/14` super-blocks have a fine error, a fine
derivative or a coarse derivative above the level `v` is at most `3 · 3^{-100 d T M H}`. -/
theorem exists_claimB_four (d : ℕ) [NeZero d] {cstar v : ℝ} (hcstar : 0 < cstar) (hv : 0 < v) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (b g : ℕ) (α : ℝ), 0 < α → ∃ M₁ : ℕ, 20 ≤ M₁ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ → ∀ (G : BlockGrid), G.b = b → G.g = g →
      M₁ ≤ G.M → G.M < 10 * G.s₁ + 10 → ∀ (T : ℕ) (x : Vec d)
      [∀ ω, DecidablePred fun t ↦ ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < xiFine M G t k x ω]
      [∀ ω, DecidablePred fun t ↦ ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiFine γ G t k x ω]
      [∀ ω, DecidablePred fun t ↦
        ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiCoarse γ G t k x ω],
      M.P.toMeasure {ω | α * T / 14 < ((Finset.range T).filter fun t ↦
          ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < xiFine M G t k x ω).card} +
        M.P.toMeasure {ω | α * T / 14 < ((Finset.range T).filter fun t ↦
          ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiFine γ G t k x ω).card} +
        M.P.toMeasure {ω | α * T / 14 < ((Finset.range T).filter fun t ↦
          ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiCoarse γ G t k x ω).card} ≤
      ENNReal.ofReal (3 * (3 : ℝ) ^ (-(100 * d * T * G.M * G.H : ℝ))) := by
  classical
  obtain ⟨c₁, γ₁, hc₁, hγ₁, H₁⟩ := exists_xi_count d hcstar hv
  obtain ⟨c₂, γ₂, hc₂, hγ₂, H₂⟩ := exists_psi_count d (cstar := cstar) hv
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  refine ⟨min (min γ₁ γ₂) 1, lt_min (lt_min hγ₁ hγ₂) one_pos, fun b g α hα ↦ ?_⟩
  obtain ⟨M₁, hM₁, hlarge⟩ := exists_large_M d (b + g + 3) (q := c * α / 14) (by positivity)
  refine ⟨M₁, hM₁, fun γ M hM hR hγ G hb hg hGM hGs T x _ _ _ ↦ ?_⟩
  simp only [le_min_iff] at hγ
  obtain ⟨⟨hγa, hγb⟩, hγc⟩ := hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hH : G.H = b + g + 3 := by rw [BlockGrid.H, hb, hg]
  have hMpos : 0 < G.M := by lia
  have hsH : (((G.s₁ * G.H : ℕ) : ℤ)) = G.s₁ * G.H := by push_cast; rfl
  have hrate {a : ℝ} (ha : c ≤ a) : Real.exp ((Finset.range T).card - a / γ *
      (3 : ℝ) ^ (((G.s₁ * G.H : ℕ) : ℝ) / 4096) * (α * T / 14)) ≤
      (3 : ℝ) ^ (-(100 * d * T * G.M * G.H : ℝ)) := by
    rw [Real.rpow_def_of_pos three_pos (-(100 * d * T * G.M * G.H : ℝ))]
    refine Real.exp_le_exp.2 ?_
    have h1 := hlarge G.M G.s₁ hGM hGs (by lia)
    rw [← hH] at h1
    have h2 : c ≤ a / γ := by
      rw [le_div_iff₀ hγ0]
      exact (mul_le_of_le_one_right hc0.le hγc).trans ha
    set X := (3 : ℝ) ^ (((G.s₁ * G.H : ℕ) : ℝ) / 4096) with hX
    have h3 : c * X * (α * T / 14) ≤ a / γ * X * (α * T / 14) := by gcongr
    have h4 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) T)
    rw [Finset.card_range]
    linarith
  let A (t : ℕ) : Set ℤ := {k | ∃ j ∈ G.blocks t, k ∈ G.scales j}
  have hA {t : ℕ} {k : ℤ} (hk : k ∈ A t) :
      G.buf t + G.s₁ * G.H + 3 ≤ k ∧ k + G.s₁ * G.H + 1 ≤ G.top t := by
    obtain ⟨j, hj, hk⟩ := hk
    have h1 := G.buf_le_test hj
    have h2 := G.test_le_top hj
    have h3 := Set.mem_Icc.1 hk
    exact ⟨by lia, by lia⟩
  have h0 : (0 : ℤ) ≤ G.s₁ * G.H := by positivity
  have h1 := H₁ γ M hM hR hγa ∅ x (Finset.range T) (pos := G.buf) (G.buf_injective hMpos).injOn A
    (fun t ↦ Set.Iio (G.buf t + 2)) (G.s₁ * G.H) (by
      rintro t - k hk ι hι -
      have h1 := hA hk
      have h2 := Set.mem_Iio.1 hι
      exact ⟨abs_le.2 ⟨by lia, by lia⟩, by lia⟩) (α * T / 14)
  have h2 := H₂ γ M hM hγb G.marks (fun t ↦ cellCentre (G.buf t) x) (Finset.range T) (pos := G.buf)
    (G.buf_injective hMpos).injOn A (fun t ↦ Set.Iio (G.buf t + 2)) (G.s₁ * G.H) (by
      rintro t - k hk ι hι
      have h1 := hA hk
      have h2 := Set.mem_Iio.1 hι
      rw [abs_of_nonneg (show 0 ≤ k - ι by lia)]
      exact ⟨abs_le.2 ⟨by lia, by lia⟩, by lia⟩) (α * T / 14)
  have h3 := H₂ γ M hM hγb G.marks (fun t ↦ cellCentre (G.buf t) x) (Finset.range T) (pos := G.top)
    (G.top_strictAnti hMpos).injective.injOn A (fun t ↦ Set.Ioi (G.top t)) (G.s₁ * G.H) (by
      rintro t - k hk ι hι
      have h1 := hA hk
      have h2 := Set.mem_Ioi.1 hι
      rw [abs_sub_comm k, abs_of_nonneg (show 0 ≤ ι - k by lia)]
      exact ⟨abs_le.2 ⟨by lia, by lia⟩, by lia⟩) (α * T / 14)
  -- the events with the two quantifiers over the blocks and the scales
  have hev (P : ℕ → ℤ → (ℤ → ShellField d) → Prop)
      [∀ ω, DecidablePred fun t ↦ ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, P t k ω] :
      {ω | α * T / 14 < (((Finset.range T).filter fun t ↦
        ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, P t k ω).card : ℝ)} ⊆
      {ω | α * T / 14 ≤ (((Finset.range T).filter fun t ↦ ∃ k ∈ A t, P t k ω).card : ℝ)} := by
    intro ω hω
    refine (le_of_lt (Set.mem_ofPred_eq ▸ hω)).trans (Nat.cast_le.2 (Finset.card_le_card ?_))
    exact Finset.monotone_filter_right _ fun t _ ⟨j, hj, k, hk, h⟩ ↦ ⟨k, ⟨j, hj, hk⟩, h⟩
  refine (add_le_add (add_le_add
    ((measure_mono (hev fun t k ω ↦ ENNReal.ofReal v < xiFine M G t k x ω)).trans (h1.trans
      (ENNReal.ofReal_le_ofReal (hrate (min_le_left _ _)))))
    ((measure_mono (hev fun t k ω ↦ ENNReal.ofReal v < psiFine γ G t k x ω)).trans (h2.trans
      (ENNReal.ofReal_le_ofReal (hrate (min_le_right _ _))))))
    ((measure_mono (hev fun t k ω ↦ ENNReal.ofReal v < psiCoarse γ G t k x ω)).trans (h3.trans
      (ENNReal.ofReal_le_ofReal (hrate (min_le_right _ _)))))).trans_eq ?_
  have h4 : (0 : ℝ) ≤ (3 : ℝ) ^ (-(100 * d * T * G.M * G.H : ℝ)) := by positivity
  rw [← ENNReal.ofReal_add h4 h4, ← ENNReal.ofReal_add (by positivity) h4]
  congr 1; ring

end ScalarMultifractal.One.Diff.Core
