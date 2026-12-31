module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import ScalarMultifractal.Thin.Block.Comparison
public import ScalarMultifractal.Thin.Block.Shells
import AnomalousScaling.Ext.Readout.Locality
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.Count
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.TransferB.Measurability
import AnomalousScaling.Weighted.TransferB.Shells
import IntermittentField.Frozen.pathError_eq_cubeError
import ScalarMultifractal.Thin.Block.ErrorTransfer

/-! # The tests of the cells inside a block (Lemma 9.6, (iii))

Source: `sections/09-thin.tex:78, 80`. For a cell `Q = y + □_s` and the cutoff `m = r + 2` the tests
are `e(y + □_j; m) ≤ t/4` for `s + 2 ≤ j ≤ s + 2 + b`, `e(W_Q; s + 2) ≤ t`, and `Z'_Q ≤ ½ γ^{-1/8}`,
where `Z'_Q` is replaced by its bound by the sizes of the shells `j_k`, `s + 2 < k ≤ m`, on `W_Q`.
They depend on the shells of the scales at most `m` on `W_I`, each cell fails them with a
probability which vanishes with `γ`, and they give the tests `(b, t)` of `Q` if `Z⁺_I ≤ γ^{-1/8}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ}

/-- The tests (iii) of the cell `Q = y + □_s` with the cutoff `m`. -/
@[expose] def CellTests (γ : ℝ) (M : ABKModel d) (b : ℕ) (t : ℝ) (y : Vec d) (s m : ℤ)
    (ω : ℤ → ShellField d) : Prop :=
  (∀ j ∈ Finset.Icc (s + 2) (s + 2 + b), cubeError M m y j (1 / 32) ω ≤ t / 4) ∧
    cubeError M (s + 2) y (s + 2) (1 / 32) ω ≤ t ∧
    2 * (d : ℝ) ^ (3 / 2 : ℝ) * (shellTest γ (s + 2) m (cube y (s + 2)) ω).toReal ≤
      1 / 2 * γ ^ (-(1 / 8) : ℝ)

/-- The error of a cube depends on the shells of the scales at most `m` on a neighbourhood. -/
private theorem measurable_cubeError_sigmaLE (M : ABKModel d) {m L j : ℤ} (hj : j ≤ m) (hm : m ≤ L)
    (y : Vec d) {U : Set (Vec d)} (hU : closure (cube y j) ⊆ U) :
    Measurable[sigmaLE M L U] fun ω ↦ cubeError M m y j (1 / 32) ω := by
  have := neZero_of_model M
  have hU' : closure (rotCube 1 y j) ⊆ U := by rwa [compare_rotCube_one]
  have h := Readout.measurable_cutoff_centered_error M (R := 1) (S := 1) (one_mem _) (one_mem _)
    y y j j hm (hj.trans hm) hU' hU' (s := 1 / 32) (by norm_num) (Annealed.sigmaBar M j).2
  have he : (fun ω ↦ cubeError M m y j (1 / 32) ω) = fun ω ↦ homogErrorS (1 / 32) 1 y j
      (fun z ↦ coeffField M.nu m ω z - volumeAverageMat (rotCube 1 y j)
        (fun w ↦ coeffField M.nu m ω w - coeffField M.nu j ω w)) (sigmaBar M j) := by
    funext ω
    simp only [cubeError, Root.rootCutoffShift, ite_eq_left hj]
  rw [he]
  exact h

/-- The weighted sum of the shell sizes on a cube depends on the shells on a neighbourhood. -/
private theorem measurable_shellTest_sigmaLE (γ : ℝ) (M : ABKModel d) (i m : ℤ) (y : Vec d)
    {U : Set (Vec d)} (hU : cube y i ⊆ U) :
    Measurable[sigmaLE M m U] fun ω ↦ shellTest γ i m (cube y i) ω := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M m U
  exact Finset.measurable_fun_sum _ fun k hk ↦ (Weighted.measurable_shellSize_of_eval γ k
    (cube_isDomain y i).1 subset_rfl (j := fun ω : ℤ → ShellField d ↦ ω k) fun z hz a b ↦
      Weighted.measurable_shell_sigmaLE M (Finset.mem_Ioc.1 hk).2 (hU hz) a b).const_mul _

/-- **Locality of the tests (iii).** -/
theorem measurableSet_cellTests (γ : ℝ) (M : ABKModel d) (b : ℕ) (t : ℝ) (y : Vec d) {s m : ℤ}
    (hs : s + 2 + b ≤ m) {U : Set (Vec d)} (hU : closure (cube y (s + 2 + b)) ⊆ U) :
    MeasurableSet[sigmaLE M m U] {ω | CellTests γ M b t y s m ω} := by
  have hsub (j : ℤ) (hj : j ≤ s + 2 + b) : closure (cube y j) ⊆ U :=
    (closure_mono (TwoLevel.chainA_cube_subset y hj)).trans hU
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M m U
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · have h : {ω : ℤ → ShellField d | ∀ j ∈ Finset.Icc (s + 2) (s + 2 + b),
        cubeError M m y j (1 / 32) ω ≤ t / 4} =
        ⋂ j ∈ Finset.Icc (s + 2) (s + 2 + b), {ω | cubeError M m y j (1 / 32) ω ≤ t / 4} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    change MeasurableSet {ω : ℤ → ShellField d | _}
    rw [h]
    refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
    have hj' := (Finset.mem_Icc.1 hj).2
    exact measurableSet_le (measurable_cubeError_sigmaLE M (hj'.trans hs) le_rfl y (hsub j hj'))
      measurable_const
  · exact measurableSet_le (measurable_cubeError_sigmaLE M le_rfl (by lia) y (hsub _ (by lia)))
      measurable_const
  · exact measurableSet_le ((measurable_shellTest_sigmaLE γ M (s + 2) m y
      (subset_closure.trans (hsub _ (by lia)))).ennreal_toReal.const_mul _) measurable_const

/-- The mean of the weighted sum of the shell sizes is bounded. -/
private theorem exists_lintegral_shellTest_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (M : ABKModel d), M.gamma ≤ 1 / 4 → ∀ (i m : ℤ) (y : Vec d),
      ∫⁻ ω, shellTest M.gamma i m (cube y i) ω ∂M.P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, H⟩ := Root.eLpNorm_shellSize_le
  refine ⟨C * (Real.sqrt 1 + Real.sqrt (Real.log (1 + (1 : ℕ)))), ?_, fun d M hγ i m y ↦ ?_⟩
  · have := Real.sqrt_nonneg (Real.log (1 + (1 : ℕ)))
    rw [Real.sqrt_one]
    positivity
  set A := C * (Real.sqrt 1 + Real.sqrt (Real.log (1 + (1 : ℕ)))) with hA
  have hm (k : ℤ) : Measurable fun ω : ℤ → ShellField d ↦
      Root.shellSize M.gamma k (cube y i) (ω k) :=
    (Root.measurable_shellSize _ _ _).comp (measurable_pi_apply k)
  have h (k : ℤ) (hk : k ∈ Finset.Ioc i m) :
      ∫⁻ ω, Root.shellSize M.gamma k (cube y i) (ω k) ∂M.P.toMeasure ≤ ENNReal.ofReal A := by
    have h₁ := H d M k (cube y i) 1 (fun _ ↦ y) (fun z hz ↦ Set.mem_iUnion.2 ⟨0, subset_closure
      (TwoLevel.chainA_cube_subset y (Finset.mem_Ioc.1 hk).1.le hz)⟩) 1 le_rfl
    rwa [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm (hm k).aestronglyMeasurable] at h₁
  unfold shellTest
  rw [lintegral_finsetSum _ fun k _ ↦ (hm k).const_mul _]
  calc ∑ k ∈ Finset.Ioc i m, ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - i)))) *
        Root.shellSize M.gamma k (cube y i) (ω k) ∂M.P.toMeasure
      ≤ ∑ k ∈ Finset.Ioc i m, ENNReal.ofReal ((3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - i)))) *
          ENNReal.ofReal A := Finset.sum_le_sum fun k hk ↦ by
        rw [lintegral_const_mul _ (hm k)]
        exact mul_le_mul_right (h k hk) _
    _ ≤ 1 * ENNReal.ofReal A := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
        exact mul_le_mul_left (ENNReal.ofReal_le_one.2 (Weighted.shellWeights_sum_le_one hγ i m)) _
    _ = _ := one_mul _

/-- **The probability of the tests (iii).** For `b`, `t` and `ε` there is `γ₀`, depending on them and
on `d` and `c_*`, such that for `γ ≤ γ₀` every cell fails its tests with probability at most `ε`. -/
theorem exists_measure_not_cellTests_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    (b : ℕ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ γ₀ → ∀ (y : Vec d) (s m : ℤ), s + 2 + b ≤ m →
        M.P.toMeasure {ω | ¬CellTests γ M b t y s m ω} ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨C, γ₁, hC, hγ₁, H⟩ := pre_count d hd cstar (min (t / 4) (1 / 2)) hc
    ⟨by positivity, min_le_right _ _⟩
  obtain ⟨C', hC', H'⟩ := exists_lintegral_shellTest_le
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set D : ℝ := (d : ℝ) ^ (3 / 2 : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos d)) _
  set κ : ℝ := ε / (8 * D * C') with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨min (min γ₁ (1 / (2 * C))) (min (min (1 / 4) (ε / (8 * C * (b + 1)))) (κ ^ 8)),
    by positivity, ?_⟩
  intro γ M hM hR hγ y s m hs
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have g₁ : γ ≤ γ₁ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g₂ : γ ≤ 1 / (2 * C) := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g₃ : γ ≤ 1 / 4 := hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have g₄ : γ ≤ ε / (8 * C * (b + 1)) :=
    hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have g₅ : γ ≤ κ ^ 8 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the errors, by the count of AZ on one scale
  let bad (j : ℤ) : Set (ℤ → ShellField d) := {ω | ∃ m' ≥ j,
    min (t / 4) (1 / 2) < pathError M.nu (sigmaBar M) ∅ 1 ω y j m'}
  have hbad (j : ℤ) : M.P.toMeasure (bad j) ≤ ENNReal.ofReal (ε / (2 * (b + 1))) := by
    have hCγ : C * γ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left g₂ hC0.le
      rwa [mul_one_div, mul_comm 2 C, div_mul_cancel_left₀ hC0.ne', ← one_div] at this
    have h := (H γ M hM hR g₁ ∅ 1 (one_mem _)).1 y j j le_rfl (1 / 2) ⟨hCγ, by norm_num⟩
    refine (measure_mono fun ω hω ↦ ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    · have hcard : 1 ≤ ((Finset.Icc j j).filter fun l ↦ ∃ m' ≥ l, min (t / 4) (1 / 2) <
          pathError M.nu (sigmaBar M) ∅ 1 ω y l m').card :=
        Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩, by exact hω⟩⟩
      have hcard' := (Nat.one_le_cast (α := ℝ)).2 hcard
      change 1 / 2 * ((j : ℝ) - j + 1) < _
      rw [sub_self]
      linarith only [hcard']
    · have hx : 0 < C * γ := by positivity
      rw [sub_self, zero_add, mul_one]
      set z := 1 / 2 / (C * γ) with hz
      have hz0 : 0 < z := by positivity
      have h₁ : Real.exp (-z) ≤ z⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hz0 (by linarith only [Real.add_one_le_exp z])
      have h₂ : z⁻¹ = 2 * (C * γ) := by rw [hz]; field_simp
      rw [neg_div, ← hz]
      refine (mul_le_mul_of_nonneg_left (h₁.trans_eq h₂) zero_le_two).trans ?_
      rw [le_div_iff₀ (by positivity)] at g₄ ⊢
      linarith only [g₄]
  -- the shells
  let big : Set (ℤ → ShellField d) := {ω | ENNReal.ofReal (γ ^ (-(1 / 8) : ℝ) / (4 * D)) ≤
    shellTest γ (s + 2) m (cube y (s + 2)) ω}
  have hbig : M.P.toMeasure big ≤ ENNReal.ofReal (ε / 2) := by
    have hg : 0 < γ ^ (-(1 / 8) : ℝ) := by positivity
    have hm : Measurable fun ω ↦ shellTest γ (s + 2) m (cube y (s + 2)) ω :=
      Finset.measurable_fun_sum _ fun k _ ↦
        ((Root.measurable_shellSize _ _ _).comp (measurable_pi_apply k)).const_mul _
    have h := H' d M (hM.1.trans_le g₃) (s + 2) m y
    rw [hM.1] at h
    have h₁ := (meas_ge_le_lintegral_div hm.aemeasurable (μ := M.P.toMeasure)
      (ENNReal.ofReal_pos.2 (by positivity : 0 < γ ^ (-(1 / 8) : ℝ) / (4 * D))).ne'
      ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right h _)
    refine h₁.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hγκ : γ ^ (1 / 8 : ℝ) ≤ κ := by
      refine (Real.rpow_le_rpow hγ0.le g₅ (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]
      norm_num
    have e : C' / (γ ^ (-(1 / 8) : ℝ) / (4 * D)) = 4 * D * C' * γ ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_neg hγ0.le]
      field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left hγκ (by positivity)).trans_eq ?_
    rw [hκ]
    field_simp
    norm_num
  have hsub : {ω | ¬CellTests γ M b t y s m ω} ⊆
      (⋃ j ∈ Finset.Icc (s + 2) (s + 2 + b), bad j) ∪ big := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨h₁, h₂⟩ := hcon
    have herr (j : ℤ) (hj : j ∈ Finset.Icc (s + 2) (s + 2 + b)) (m' : ℤ) (hm' : j ≤ m') :
        cubeError M m' y j (1 / 32) ω ≤ t / 4 := by
      by_contra hc'
      refine h₁ j hj ⟨m', hm', (min_le_left _ _).trans_lt ?_⟩
      rw [pathError_eq_cubeError M ∅ ω y hm', pathCentre_empty]
      exact not_le.1 hc'
    refine hω ⟨fun j hj ↦ herr j hj m ((Finset.mem_Icc.1 hj).2.trans hs), ?_, ?_⟩
    · exact (herr (s + 2) (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩) (s + 2) le_rfl).trans
        (by linarith only [ht])
    · have hT := shellTest_ne_top γ (s + 2) m (cube_isDomain y (s + 2)).2.1 ω
      have h₃ := (ENNReal.lt_ofReal_iff_toReal_lt hT).1 (not_le.1 h₂)
      rw [lt_div_iff₀ (by positivity)] at h₃
      linarith only [h₃]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hU : M.P.toMeasure (⋃ j ∈ Finset.Icc (s + 2) (s + 2 + b), bad j) ≤ ENNReal.ofReal (ε / 2) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hbad j).trans_eq ?_)
    have hcard : (Finset.Icc (s + 2) (s + 2 + (b : ℤ))).card = b + 1 := by
      rw [Int.card_Icc]
      lia
    rw [Finset.sum_const, hcard, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    field_simp
  refine (add_le_add hU hbig).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **The tests `(b, t)` of the cells of a block.** For `t ≤ 1` there is `γ₀` such that for `γ ≤ γ₀`
a cell `Q = y + □_s` with `V_Q ⊆ I = x + □_r ⊆ D`, `s < r ≤ -2`, which passes the tests (iii) with the
cutoff `r + 2` passes the tests `(b, t)`, if `Z⁺_I ≤ γ^{-1/8}`. -/
theorem exists_passesTests_of_cellTests (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (b : ℕ) (x y : Vec d) (r s : ℤ) (ω : ℤ → ShellField d), r + 2 ≤ 0 → s + 2 + b ≤ r →
        cube x r ⊆ cube 0 0 → cube y (s + 2 + b) ⊆ cube x r →
        upperShellSize γ x r ω ≤ γ ^ (-(1 / 8) : ℝ) → CellTests γ M b t y s (r + 2) ω →
        PassesTests γ M b t y s ω := by
  obtain ⟨γ₁, hγ₁, H⟩ := exists_cubeError_zero_le d hd cstar hc ht
  refine ⟨min γ₁ (1 / 4), by positivity, ?_⟩
  intro γ M hM hγ b x y r s ω hr hs hI hV hZ ⟨h₁, h₂, h₃⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ4 : γ ≤ 1 / 4 := hγ.trans (min_le_right _ _)
  have hIW : cube x r ⊆ cube x (r + 2) := TwoLevel.chainA_cube_subset x (by lia)
  have hsub (j : ℤ) (hj : j ≤ s + 2 + b) : cube y j ⊆ cube x (r + 2) :=
    ((TwoLevel.chainA_cube_subset y hj).trans hV).trans hIW
  refine ⟨hV.trans hI, by lia, fun j hj ↦ ?_, h₂, ?_⟩
  · have hj' := (Finset.mem_Icc.1 hj).2
    exact H γ M hM (hγ.trans (min_le_left _ _)) x y r j ω hr (by lia) (hsub j hj') hZ (h₁ j hj)
  · refine (upperShellSize_child_le γ (by lia : s ≤ r) hr (hsub (s + 2) (by lia)) ω).trans ?_
    have h₄ : (3 : ℝ) ^ (-((1 - γ) * ((r : ℝ) - s))) ≤ 1 / 2 := by
      have hrs : (2 : ℝ) ≤ (r : ℝ) - s := by
        have : ((s + 2 : ℤ) : ℝ) ≤ r := Int.cast_le.2 (by lia)
        push_cast at this
        linarith only [this]
      have h₅ : (1 : ℝ) ≤ (1 - γ) * ((r : ℝ) - s) := by
        have := mul_le_mul (by linarith only [hγ4] : 3 / 4 ≤ 1 - γ) hrs zero_le_two
          (by linarith only [hγ4])
        linarith only [this]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h₅)).trans ?_
      rw [Real.rpow_neg_one]
      norm_num
    have h₅ := mul_le_mul h₄ hZ (upperShellSize_nonneg γ x r ω) (by norm_num)
    linarith only [h₃, h₅]

/-- For the window `D = □_0` there is no shell above: `Z⁺_{A_*} = 0`. -/
theorem upperShellSize_neg_two (γ : ℝ) (ω : ℤ → ShellField d) :
    upperShellSize γ (0 : Vec d) (-2) ω = 0 := by
  have h (k : ℤ) (hk : k = 0) : skewSize ((3 : ℝ) ^ (γ * (k : ℝ))) k (cube (0 : Vec d) k)
      (shellBand ω k 0) = 0 := by
    subst hk
    have h := skewSize_band_le_shellTest γ (le_refl (0 : ℤ)) (0 : Vec d) ω
    rwa [shellTest, Finset.Ioc_self, Finset.sum_empty, mul_zero, nonpos_iff_eq_zero] at h
  rw [upperShellSize, h (-2 + 2) (by norm_num), ENNReal.toReal_zero, mul_zero]

end ScalarMultifractal.Thin.Block
