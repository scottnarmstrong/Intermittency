module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Tree.Induction.Fourth
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Corollaries.Separations.Pair
import IntermittentField.Exponents.Dimension.Cells
import LagrangianIntermittency.Frozen.decay_cell_functions
import LagrangianIntermittency.Frozen.invariance_cell_scale
import LagrangianIntermittency.Tree.Reduction.Exit
import LagrangianIntermittency.Tree.Reduction.Mean

/-! # Lemma 16.2, Step 4: the second and the fourth term along the sequence

`sections/13-tree.tex:66-69`. The second term `P_t w`, `w = [g]_n − [g]_{s−K}`, is small by the
decay on functions of the cells (Proposition 4.8, `n' = s`, `U = V`, `o = 2`): `K = 2k` gives a
bound `C 3^{-k}` for its `L¹` norm. The fourth term tends to zero for every `K`, by the invariance
principle at the scale `s` (Proposition 4.6(a)) and the exit estimate `e.tree.exit`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ}

/-- **The second term** of Step 4 (`13:66`): along the sequence, `‖P_t([B]_n − [B]_{s−2k})‖_{L¹}`
is eventually at most `C 3^{-k}`, with `C` independent of `k`, of the sequence and of `B`. -/
theorem lltree3_decay_term (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R lam : ℝ) (hlam : 0 ≤ lam) (αm αp : ℝ)
    (hα : 0 < αm ∧ αm ≤ αp) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32), Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) →
    ∀ m n s : ℕ → ℤ, (∀ N, n N < s N ∧ s N < m N - 2) →
      Tendsto (fun N ↦ s N - n N) atTop atTop → Tendsto (fun N ↦ m N - s N) atTop atTop →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) →
    ∀ a : ℕ → ℝ, (∀ N, a N ∈ Set.Icc αm αp) →
    ∀ B : ℕ → (ℤ → ShellField d) × Vec d → ℝ, (∀ N, Measurable (B N)) → (∀ N p, |B N p| ≤ 1) →
    ∀ k : ℕ, 2 ≤ k → ∀ᶠ N in atTop,
      ∫⁻ p, ENNReal.ofReal |Process.killedIntegral hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) p.1
          (cube 0 (m N - 2)) (a N * diffusiveTime (M N) (s N)).toNNReal
          (fun y ↦ lltree3_cellMean (n N) (m N - 2) (fun z ↦ B N (p.1, z)) y -
            lltree3_cellMean (s N - 2 * k) (m N - 2) (fun z ↦ B N (p.1, z)) y) p.2|
        ∂treeStart (M N) (m N) ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(k : ℤ))) := by
  obtain ⟨Cs, hCs, hdecay⟩ := LagrangianIntermittency.decay_cell_functions d hd cstar hcstar R lam
    hlam αm αp hα
  refine ⟨(Cs + 2) / 2, by linarith, ?_⟩
  intro γ hγ hγ0 M hM hRot m n s hs hsn hms hϱ hlim a ha B hB hB1 k hk
  have : NeZero d := ⟨by omega⟩
  -- the functions `w`
  set g : ℕ → ℤ → (ℤ → ShellField d) × Vec d → ℝ := fun N l p ↦
    lltree3_cellMean l (m N - 2) (fun z ↦ B N (p.1, z)) p.2 with hg
  have hgm (N : ℕ) (l : ℤ) : Measurable (g N l) := lltree3_measurable_cellMean l (m N - 2) (hB N)
  have hg1 (N : ℕ) (l : ℤ) (p : (ℤ → ShellField d) × Vec d) : |g N l p| ≤ 1 :=
    lltree3_abs_cellMean_le _ _ zero_le_one (fun y ↦ hB1 _ _) _
  set w : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ω x ↦
    if n N ≤ s N - 2 * k then g N (n N) (ω, x) - g N (s N - 2 * k) (ω, x) else 0 with hw
  have hwm (N : ℕ) : Measurable (Function.uncurry (w N)) := by
    by_cases h : n N ≤ s N - 2 * k
    · have e : Function.uncurry (w N) = fun p ↦ g N (n N) p - g N (s N - 2 * k) p := by
        funext p
        simp only [Function.uncurry, hw, ite_eq_left h]
      rw [e]
      exact (hgm N _).sub (hgm N _)
    · have e : Function.uncurry (w N) = fun _ ↦ 0 := by
        funext p
        simp only [Function.uncurry, hw, ite_eq_right h]
      rw [e]
      exact measurable_const
  have hw2 (N : ℕ) (ω : ℤ → ShellField d) (x : Vec d) : |w N ω x| ≤ 2 := by
    simp only [hw]
    split_ifs
    · exact (abs_sub _ _).trans (by linarith [hg1 N (n N) (ω, x), hg1 N (s N - 2 * k) (ω, x)])
    · rw [abs_zero]
      exact zero_le_two
  have hwcells (N : ℕ) (ω : ℤ → ShellField d) :
      (∀ y ∈ cellIndex d (n N) (m N - 2), ∀ x ∈ cube (latticePt (n N) y) (n N),
        ∀ x' ∈ cube (latticePt (n N) y) (n N), w N ω x = w N ω x') ∧
      ∀ y ∈ cellIndex d (s N - ((2 * k : ℕ) : ℤ)) (m N - 2),
        ∫ x in cube (latticePt (s N - ((2 * k : ℕ) : ℤ)) y) (s N - ((2 * k : ℕ) : ℤ)),
          w N ω x = 0 := by
    have e2 : s N - ((2 * k : ℕ) : ℤ) = s N - 2 * k := by push_cast; ring
    rw [e2]
    by_cases h : n N ≤ s N - 2 * k
    swap
    · simp only [hw, ite_eq_right h, integral_zero, implies_true, and_self]
    have hl : s N - 2 * k ≤ m N - 2 := by have := (hs N).2; omega
    have hnk : n N ≤ m N - 2 := h.trans hl
    simp only [hw, ite_eq_left h, hg]
    refine ⟨fun y hy x hx x' hx' ↦ ?_, fun y hy ↦ ?_⟩
    · rw [lltree3_cellMean_const le_rfl hnk hy hx hx', lltree3_cellMean_const h hl hy hx hx']
    · have hint (l : ℤ) : IntegrableOn (fun x ↦ lltree3_cellMean l (m N - 2)
          (fun z ↦ B N (ω, z)) x) (cube (latticePt (s N - 2 * k) y) (s N - 2 * k)) :=
        IntegrableOn.of_bound (volume_cube_lt_top _ _)
          (lltree3_measurable_cellMean_apply _ _ _).aestronglyMeasurable 1
          (ae_of_all _ fun x ↦ by
            simpa using lltree3_abs_cellMean_le _ _ zero_le_one (fun y ↦ hB1 _ _) x)
      rw [integral_sub (hint _) (hint _),
        lltree3_setIntegral_cellMean_coarse h hl hy (f := fun z ↦ B N (ω, z))
          ((hB N).comp measurable_prodMk_left) zero_le_one (fun z ↦ hB1 _ _),
        lltree3_setIntegral_cellMean hy, sub_self]
  -- Proposition 4.8
  have hdec := hdecay γ hγ hγ0 M hM hRot m n s hs hsn hms hϱ hlim 2 (Or.inl rfl)
    ((2 * k : ℕ) : ℤ) (by omega) false
  dsimp only at hdec
  have h3 : (0 : ℝ) < 3 ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
  have h32 : (0 : ℝ) < 3 ^ (-((2 * k : ℕ) : ℤ)) := zpow_pos (by norm_num) _
  have hlt : ENNReal.ofReal (Cs * (3 : ℝ) ^ (-((2 * k : ℕ) : ℤ))) <
      ENNReal.ofReal ((Cs + 1) * (3 : ℝ) ^ (-((2 * k : ℕ) : ℤ))) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) h32)).2
      (mul_lt_mul_of_pos_right (lt_add_one _) h32)
  filter_upwards [eventually_lt_of_limsup_lt (hdec.trans_lt hlt), hsn.eventually_ge_atTop
    (2 * k : ℤ)] with N hN hsnN
  have h : n N ≤ s N - 2 * k := by omega
  set P : (ℤ → ShellField d) × Vec d → ℝ := fun p ↦
    Process.killedIntegral hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) p.1 (cube 0 (m N - 2))
      (a N * diffusiveTime (M N) (s N)).toNNReal (fun y ↦ w N p.1 y) p.2 with hP
  have hPm : Measurable P :=
    lltree3_measurable_killed (M N) hd (hγ N) (m N) (m N - 2) _ (F := Function.uncurry (w N))
      (hwm N)
  have hPsq : Measurable fun p ↦ ENNReal.ofReal (P p ^ 2) := (hPm.pow_const 2).ennreal_ofReal
  -- the second moment
  have h2 : ∫⁻ p, ENNReal.ofReal (P p ^ 2) ∂treeStart (M N) (m N) ≤
      ENNReal.ofReal ((Cs + 1) * (3 : ℝ) ^ (-((2 * k : ℕ) : ℤ))) := by
    have hmem : w N ∈ {g : (ℤ → ShellField d) → Vec d → ℝ | Measurable (Function.uncurry g) ∧
        (∀ ω x, |g ω x| ≤ 2) ∧ ∀ ω ∈ OmegaReg d (γ N),
          (∀ y ∈ cellIndex d (n N) (m N - 2), ∀ x ∈ cube (latticePt (n N) y) (n N),
            ∀ x' ∈ cube (latticePt (n N) y) (n N), g ω x = g ω x') ∧
          ∀ y ∈ cellIndex d (s N - ((2 * k : ℕ) : ℤ)) (m N - 2),
            ∫ x in cube (latticePt (s N - ((2 * k : ℕ) : ℤ)) y) (s N - ((2 * k : ℕ) : ℤ)),
              g ω x = 0} := ⟨hwm N, hw2 N, fun ω _ ↦ hwcells N ω⟩
    refine le_trans (le_of_eq ?_) (le_trans (le_iSup₂_of_le (a N) (ha N)
      (le_iSup₂_of_le (w N) hmem le_rfl)) hN.le)
    rw [treeStart, lintegral_prod _ hPsq.aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    rfl
  -- from the second moment to the first
  set c : ℝ := (3 : ℝ) ^ (-(k : ℤ)) with hc
  have e32 : (3 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) = c * c := by
    rw [hc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    push_cast
    ring
  have hpt (p : (ℤ → ShellField d) × Vec d) : ENNReal.ofReal |P p| ≤
      ENNReal.ofReal (2 * c)⁻¹ * ENNReal.ofReal (P p ^ 2) + ENNReal.ofReal (c / 2) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)),
      ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 (by positivity)) (sq_nonneg _))
        (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (P p), show (2 * c)⁻¹ * |P p| ^ 2 + c / 2 = (|P p| ^ 2 + c ^ 2) / (2 * c) by
      field_simp, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|P p| - c)]
  have e : (fun p : (ℤ → ShellField d) × Vec d ↦ ENNReal.ofReal
      |Process.killedIntegral hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) p.1 (cube 0 (m N - 2))
        (a N * diffusiveTime (M N) (s N)).toNNReal (fun y ↦
          lltree3_cellMean (n N) (m N - 2) (fun z ↦ B N (p.1, z)) y -
            lltree3_cellMean (s N - 2 * k) (m N - 2) (fun z ↦ B N (p.1, z)) y) p.2|) =
      fun p ↦ ENNReal.ofReal |P p| := by
    funext p
    simp only [hP, hw, ite_eq_left h, hg]
  rw [e]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hPsq, lintegral_const,
    measure_univ, mul_one]
  refine (add_le_add (mul_le_mul_right h2 _) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)),
    ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 (by positivity))
      (mul_nonneg (by linarith) h32.le)) (by positivity), e32]
  congr 1
  field_simp
  ring

/-- **The fourth term** of Step 4 (`13:67-69`) tends to zero along the sequence, for every `K`. -/
theorem lltree3_tendsto_four (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (αm αp : ℝ) (hα : 0 < αm ∧ αm ≤ αp)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n s : ℕ → ℤ)
    (hs : ∀ N, n N < s N ∧ s N < m N - 2) (hsn : Tendsto (fun N ↦ s N - n N) atTop atTop)
    (hms : Tendsto (fun N ↦ m N - s N) atTop atTop) (a : ℕ → ℝ) (ha : ∀ N, a N ∈ Set.Icc αm αp)
    (B : ℕ → (ℤ → ShellField d) × Vec d → ℝ) (hB : ∀ N, Measurable (B N))
    (hB1 : ∀ N p, |B N p| ≤ 1) (K : ℕ) :
    let h := fun (N : ℕ) (p : (ℤ → ShellField d) × Vec d) ↦
      lltree3_boxAvg (s N - 2 * K) (lltree3_cellMean (s N - K) (m N - 2) fun z ↦ B N (p.1, z)) p.2
    Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal
        (lltree3_dev (M N) hd (hγ N) (m N) (n N) (s N) (a N) p.1 (fun y ↦ h N (p.1, y))
          (fun y ↦ h N (p.1, y)) p.2) ∂treeStart (M N) (m N)) atTop (𝓝 0) := by
  intro h
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₂, N₂, c, hγ₂, -, hc, hinv⟩ :=
    LagrangianIntermittency.invariance_cell_scale d hd cstar hcstar αp (hα.1.trans_le hα.2)
  obtain ⟨η, hη0, hη, hinv⟩ := hinv αm hα.1 hα.2
  obtain ⟨γe, hγe, -, ke, ε, hε, hex⟩ := lltree2_exit d hd cstar hcstar
  set i : ℕ → ℤ := fun N ↦ n N + (s N - n N) / 2 with hi
  set κ : ℕ → ℤ := fun N ↦ min ⌈|Real.logb 3 (γ N)| / 24⌉
    (⌊((m N - s N : ℤ) : ℝ) / 2⌋ - 4) with hκ
  set c4 : ℝ := 2 * d * (3 : ℝ) ^ (2 * (K : ℤ)) with hc4
  set err : ℕ → ℝ := fun N ↦ η (γ N) (m N - s N).toNat with herr
  set δ : ℕ → ℝ := fun N ↦
    Real.exp (-(c * γ N ^ (-(1 / 3 : ℝ)) / |Real.log (γ N)| ^ 6)) with hδ
  set ek : ℕ → ℝ := fun N ↦ max (ε (i N - n N).toNat) 0 with hek
  -- the limits
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have hγpos : Tendsto γ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall fun N ↦ (hγ N).1⟩
    have hnat : Tendsto (fun N ↦ (m N - s N).toNat) atTop atTop := by
      refine tendsto_atTop.2 fun b ↦ ?_
      filter_upwards [hms.eventually_ge_atTop (b : ℤ)] with N hN
      omega
    exact hη.comp (hγpos.prodMk hnat)
  have hδ0 : Tendsto δ atTop (𝓝 0) := lltree2_bad_event γ hγ hγ0 hc
  have hin : Tendsto (fun N ↦ (i N - n N).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [hsn.eventually_ge_atTop (2 * (b : ℤ))] with N hN
    simp only [hi]
    omega
  have hek0 : Tendsto ek atTop (𝓝 0) := by
    simpa using (hε.comp hin).max (tendsto_const_nhds (x := (0 : ℝ)))
  have h3i : Tendsto (fun N ↦ (3 : ℝ) ^ (i N - s N)) atTop (𝓝 0) := by
    refine IntermittentField.crsepn_tendsto_zpow (tendsto_atBot.2 fun b ↦ ?_)
    filter_upwards [hsn.eventually_ge_atTop (2 * (1 - b))] with N hN
    simp only [hi]
    omega
  have h3κ : Tendsto (fun N ↦ (3 : ℝ) ^ (s N + κ N - (m N - 2))) atTop (𝓝 0) := by
    refine IntermittentField.crsepn_tendsto_zpow (tendsto_atBot.2 fun b ↦ ?_)
    filter_upwards [hms.eventually_ge_atTop (max 0 (2 * (-2 - b)))] with N hN
    have h1 : κ N ≤ ⌊((m N - s N : ℤ) : ℝ) / 2⌋ - 4 := min_le_right _ _
    have h2 : ⌊((m N - s N : ℤ) : ℝ) / 2⌋ ≤ (m N - s N + 1) / 2 := by
      refine Int.floor_le_iff.2 ?_
      have h3 : m N - s N < ((m N - s N + 1) / 2 + 1) * 2 := by omega
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast h3
    omega
  set S : ℕ → ℝ := fun N ↦ (c4 + 1) * err N + c4 * (3 : ℝ) ^ (i N - s N) / 2 + 2 * ek N +
    2 * δ N + 2 * d * (3 : ℝ) ^ (s N + κ N - (m N - 2)) with hS
  have hS0 : Tendsto S atTop (𝓝 0) := by
    have h := ((((herr0.const_mul (c4 + 1)).add ((h3i.const_mul c4).div_const 2)).add
      (hek0.const_mul 2)).add (hδ0.const_mul 2)).add (h3κ.const_mul (2 * (d : ℝ)))
    simpa only [mul_zero, zero_div, add_zero] using h
  have hS' := ENNReal.tendsto_ofReal hS0
  rw [ENNReal.ofReal_zero] at hS'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS'
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hγ0.eventually_le_const hγ₂, hγ0.eventually_le_const hγe,
    hms.eventually_ge_atTop (max 10 (N₂ : ℤ)), hsn.eventually_ge_atTop (2 * (ke : ℤ) + 2)]
    with N h2 he hmsN hsnN
  have hsN := hs N
  have haN := ha N
  have ha0 : 0 < a N := hα.1.trans_le haN.1
  have hlog : 0 < |Real.logb 3 (γ N)| := by
    refine abs_pos.2 (Real.logb_neg (by norm_num) (hγ N).1 ((hγ N).2.trans_lt (by norm_num))).ne
  have hfl : (5 : ℤ) ≤ ⌊((m N - s N : ℤ) : ℝ) / 2⌋ := by
    refine Int.le_floor.2 ((le_div_iff₀ (by norm_num)).2 ?_)
    exact_mod_cast (show (5 : ℤ) * 2 ≤ m N - s N by omega)
  have hflu : ⌊((m N - s N : ℤ) : ℝ) / 2⌋ ≤ m N - s N := by
    refine Int.floor_le_iff.2 ?_
    have : (0 : ℝ) ≤ ((m N - s N : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ m N - s N by omega)
    linarith
  have hκ1 : 1 ≤ κ N :=
    le_min (Int.one_le_ceil_iff.2 (div_pos hlog (by norm_num))) (by omega)
  have hκm : s N + κ N ≤ m N - 2 := by
    have : κ N ≤ ⌊((m N - s N : ℤ) : ℝ) / 2⌋ - 4 := min_le_right _ _
    omega
  have his : i N ≤ s N := by simp only [hi]; omega
  have hni : n N ≤ i N := by simp only [hi]; omega
  have hke : ke ≤ (i N - n N).toNat := by simp only [hi]; omega
  have hgm : Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      lltree3_cellMean (s N - K) (m N - 2) (fun z ↦ B N (p.1, z)) p.2 :=
    lltree3_measurable_cellMean _ _ (hB N)
  have hg1 (ω : ℤ → ShellField d) (y : Vec d) :
      |lltree3_cellMean (s N - K) (m N - 2) (fun z ↦ B N (ω, z)) y| ≤ 1 :=
    lltree3_abs_cellMean_le _ _ zero_le_one (fun y ↦ hB1 _ _) _
  have hhm : Measurable (h N) := lltree3_measurable_boxAvg (s N - 2 * K) hgm
  have hc41 : 1 ≤ c4 := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have h9 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * (K : ℤ)) := one_le_zpow₀ (by norm_num) (by omega)
    rw [hc4]
    nlinarith
  refine lltree3_lintegral_dev_four (M N) hd (hγ N) ha0 hκm hκ1 his hhm
    (fun p ↦ lltree3_abs_boxAvg_le _ (hg1 _) _) (c := c4) (e := err N) (δ := δ N) (ε := ek N) hc41
    (hη0 _ _) (Real.exp_pos _).le (le_max_right _ _) ?_ ?_ ?_
  · -- the Lipschitz constant
    intro ω y y'
    have h1 := lltree3_abs_boxAvg_sub_le (s N - 2 * K)
      (h := lltree3_cellMean (s N - K) (m N - 2) fun z ↦ B N (ω, z))
      (lltree3_measurable_cellMean_apply _ _ _) (B := 1) (hg1 ω) y y'
    refine h1.trans_eq ?_
    rw [hc4, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    field_simp
  · -- the invariance principle
    intro x
    obtain ⟨G, hGP, hG⟩ := hinv (γ N) (hγ N) h2 (M N) (hM N) (hRot N) (s N) (m N)
      (by omega) x
    refine ⟨G, hGP, fun ω hω x' hx' ↦ ?_⟩
    obtain ⟨hclt, hout, -⟩ := hG ω hω ω (Set.mem_insert _ _) x' hx'
    refine ⟨fun ψ h1 h2 ↦ hclt (a N) haN ψ h1 h2, (measure_mono fun w hw ↦ ?_).trans hout⟩
    refine le_trans (show ContinuousPath.exitTime (cube x (s N + κ N)) w ≤
      ENNReal.ofReal (a N * diffusiveTime (M N) (s N)) from hw) (ENNReal.ofReal_le_ofReal ?_)
    have hτ := lltree2_diffusiveTime_pos (M N) (s N)
    exact mul_le_mul_of_nonneg_right (by linarith [haN.2]) hτ.le
  · -- the exit from `x + □_i`
    intro x
    have hik : i N - ((i N - n N).toNat : ℤ) = n N := by omega
    have h1 := hex (γ N) (hγ N) he (M N) (hM N) (hRot N) (m N) (i N) (i N - n N).toNat hke
      (by omega) x x (subset_closure (by
        have h3 : (0 : ℝ) < 3 ^ (i N - 1) := zpow_pos (by norm_num) _
        rw [IntermittentField.Dimension.cube_eq_ball]
        exact Metric.mem_ball_self (by positivity)))
    rw [hik] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end

end LagrangianIntermittency.Tree
