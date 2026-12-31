module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import ScalarMultifractal.Increments.Viscous.Cell
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Common.Range.Arithmetic
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Genealogy.Descent.Startup
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.OrderTwo
import QuenchedIntermittency.Window.Lower.Main.Maximal
import QuenchedIntermittency.Window.Lower.Net.Slopes
import ScalarMultifractal.BrownianTree.HeightOne
import ScalarMultifractal.Increments.Direction.Window
import ScalarMultifractal.Increments.Viscous.FineTail
import ScalarMultifractal.Increments.Viscous.Translate

/-! # The probability that a cell passes the tests (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "Step 1: constants" and "Resampling". The constants
of the tests are chosen in the order: the constants of the cells of height one, the net of slopes and the alignment,
the constants of the lower bound for a window, the bounds of the observables. Then every cell of scale `l` passes the
tests, with the small cells of scale `l - ⌊1/(γ log 3)⌋`, with a probability at least `0.99`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root
open AnomalousScaling.Weighted IntermittentField QuenchedIntermittency QuenchedIntermittency.Window
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ}

/-- If every event has a probability at most `ρ`, more than a tenth of them occur with a probability at most `10 ρ`. -/
private theorem count_tail {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Finset ι) (A : ι → Set Ω) {ρ : ℝ}
    (hA : ∀ i ∈ T, μ (A i) ≤ ENNReal.ofReal ρ) :
    μ {ω | ¬ ({i | i ∈ T ∧ ω ∈ A i}.ncard : ℝ) ≤ 1 / 10 * T.card} ≤ ENNReal.ofReal (10 * ρ) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have hc : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
  let g (ω : Ω) : ℝ≥0∞ := ∑ i ∈ T, (toMeasurable μ (A i)).indicator 1 ω
  have hg : Measurable g := Finset.measurable_sum _ fun i _ ↦
    measurable_one.indicator (measurableSet_toMeasurable μ (A i))
  have hint : ∫⁻ ω, g ω ∂μ ≤ ENNReal.ofReal (T.card * ρ) := by
    rw [lintegral_finsetSum _ fun i _ ↦ measurable_one.indicator (measurableSet_toMeasurable μ (A i))]
    refine (Finset.sum_le_card_nsmul T _ (ENNReal.ofReal ρ) fun i hi ↦ ?_).trans_eq ?_
    · rw [lintegral_indicator_one (measurableSet_toMeasurable μ (A i)), measure_toMeasurable]
      exact hA i hi
    · rw [nsmul_eq_mul, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_natCast]
  have hsub : {ω | ¬ ({i | i ∈ T ∧ ω ∈ A i}.ncard : ℝ) ≤ 1 / 10 * T.card} ⊆
      {ω | ENNReal.ofReal (1 / 10 * T.card) ≤ g ω} := fun ω hω ↦ by
    have hω := not_le.1 hω
    have hs : {i | i ∈ T ∧ ω ∈ A i} = ↑(T.filter fun i ↦ ω ∈ A i) := by
      ext i
      simp
    rw [hs, Set.ncard_coe_finset] at hω
    refine (ENNReal.ofReal_le_ofReal hω.le).trans ?_
    rw [ENNReal.ofReal_natCast, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h
    · rw [Set.indicator_of_mem (subset_toMeasurable μ _ h), Pi.one_apply]
    · exact bot_le
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hg.aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hint _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- The tail of the observables of one window, from the one of their averages. -/
private theorem observable_tail [NeZero d] (M : ABKModel d) {C : ℝ} (hC : 1 ≤ C) {p : ℝ} (hp : 1 ≤ p) {S : ℝ≥0∞}
    {F : (ℤ → ShellField d) → ℝ≥0∞}
    (H : ∀ {η : ℝ≥0∞}, η ≠ 0 → η ≠ ⊤ → M.P.toMeasure {ω | (d : ℝ≥0∞) * ENNReal.ofReal (C ^ p) * S / η < F ω} ≤ η) :
    M.P.toMeasure {ω | ¬ F ω ≤ ENNReal.ofReal ((6000 * d * C) ^ p) * S} ≤ ENNReal.ofReal (1 / 6000) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_neZero d
  refine (measure_mono fun ω hω ↦ ?_).trans
    (H (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 6000)).ne' ENNReal.ofReal_ne_top)
  refine lt_of_le_of_lt ?_ (not_le.1 hω)
  rw [div_eq_mul_inv, mul_right_comm, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_natCast d,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have h : 6000 * (d : ℝ) ≤ (6000 * d) ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hd] : 1 ≤ 6000 * (d : ℝ)) hp
  have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C ^ p)
  norm_num
  linarith only [this]

/-- **The tests have a small probability to fail.** The constants of the tests depend on `d`, `c_*` and `κ`
only. The direction `f` depends on the tested cell. -/
theorem exists_largeCell_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ}
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ T : TestConstants d, T.Admissible ∧ IsRegularityTriple d cstar T.ε₀ T.δcnt T.CX ∧ 0 < T.δ ∧ T.δ ≤ 1 ∧
      T.cdir ≤ 1 ∧ ∃ cflat K₆ : ℝ, 0 < cflat ∧ 10 ≤ K₆ ∧
      ∀ (b : ℕ) (ε : ℝ), 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / (blockLength κ γ : ℝ) →
      ∀ {k l L : ℤ}, k = l - ⌊(γ * Real.log 3)⁻¹⌋ →
      n + (max 2 ⌈K₆ * p / blockLength κ γ⌉ * blockLength κ γ + 2) ≤ k → ∀ hnk : n + 2 ≤ k + 2, l + 2 + b ≤ L →
      ∀ e e' : Vec d, vecNorm e = 1 → vecNorm e' = 1 → ∀ w : Fin d → ℤ,
      ∃ f : Vec d, vecNorm f = 1 ∧
        M.P.toMeasure {ω | ¬ LargeCell T M ε b (blockLength κ γ).toNat p n L k l e f
          (structureFn M e' p (k + 2) n hnk) w ω} ≤ 1 / 100 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_neZero d
  obtain ⟨δ₀, C₂, hδ₀, hδ₀8, hC₂, Hh⟩ := BrownianTree.height_one_cells d hd
  obtain ⟨cf, hcf, Hw⟩ := window_lower_bound d hd cstar hcstar κ hκ
  have hθ : 0 < δ₀ / (C₂ + 2) := by positivity
  obtain ⟨K₆, cdir, hK₆, hcdir, hcdir1, Hw⟩ := Hw (δ₀ / (C₂ + 2)) hθ (by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hδ₀8, hC₂])
  obtain ⟨δ, γ₁, hδ, hδ1, hγ₁, Hw⟩ := Hw (1 / 6000) (by norm_num) (by norm_num)
  obtain ⟨Cδ, c, C, hCδ, hc, -, hC, Hm⟩ := qiwinlowB_maximal_sum d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, Hm⟩ := Hm 1 zero_le_one
  obtain ⟨C', γ₃, hC', hγ₃, Ht⟩ := OrderLocalWindow.structureFn_two_le d hd cstar hcstar κ hκ
  obtain ⟨ε₀, δcnt, CX, hε₀, hδcnt, hCX, hreg⟩ := exists_isRegularityTriple d hd hcstar.1
  obtain ⟨net, hnet₁, hnet⟩ := qiwinlowA_exists_net d (show 0 < δ₀ / C₂ by positivity)
  obtain ⟨γ₄, hγ₄, Hh⟩ := Hh cstar hcstar κ hκ net hnet₁
  let T : TestConstants d :=
    { ε₀ := ε₀, δcnt := δcnt, CX := CX, Cδ := Cδ, δ₀ := δ₀, C₂ := C₂
      K₂ := (6000 * d * C) ^ (2 : ℝ) * Real.exp (4 * C'), K₃ := 6000 * d * C
      θ := δ₀ / (C₂ + 2), cdir := cdir, δ := δ, net := net }
  have hT : T.Admissible :=
    { CX := hCX
      Cδ := by linarith only [hCδ]
      δ₀ := hδ₀
      δ₀_le := by linarith only [hδ₀8]
      C₂ := by linarith only [hC₂]
      K₂ := by positivity
      K₃ := by positivity
      cdir := hcdir
      θ := (div_mul_cancel₀ _ (by positivity)).le
      net_unit := hnet₁
      net := fun ζ hζ ↦ by
        obtain ⟨ζ₀, h₀, h⟩ := hnet ζ hζ
        exact ⟨ζ₀, h₀, (le_div_iff₀' (by positivity)).1 h⟩ }
  refine ⟨T, hT, hreg, hδ, hδ1, hcdir1, min cf c, K₆, lt_min hcf hc, hK₆, fun b ε hε ↦ ?_⟩
  obtain ⟨γ₅, hγ₅, Hf⟩ := exists_fineCell_tail hd hcstar.1 hε hε₀.1 hδcnt hCX (show (0 : ℝ) < 1 / 6000 by norm_num) b
  obtain ⟨γ₆, hγ₆, hγ₆1, Hb⟩ := Range.exists_block_length_threshold hκ.1 1 (by norm_num : (0 : ℝ) < 1 / 2) 1 one_pos
  refine ⟨min (min γ₁ γ₂) (min (min γ₃ γ₄) (min γ₅ γ₆)),
    lt_min (lt_min hγ₁ hγ₂) (lt_min (lt_min hγ₃ hγ₄) (lt_min hγ₅ hγ₆)), ?_⟩
  intro γ hγ hle M hM hR p hp hpmax n hmol k l L hkl hk hnk hL e e' he he' w
  simp only [le_min_iff] at hle
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := hle
  have hγ1 : γ ≤ 1 := h₆.trans (hγ₆1.trans (by norm_num))
  have hb0 : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hpow : 0 ≤ (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le (by exact_mod_cast hb0)) _
  have hpw : p ≤ cf * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hpmax.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow)
  have hpm : p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hpmax.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow)
  have hp1 : 1 ≤ p := by linarith only [hp]
  have hlog : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le three_pos]
    linarith only [Real.exp_one_lt_d9]
  have ht0 : 0 ≤ ⌊(γ * Real.log 3)⁻¹⌋ := Int.floor_nonneg.2 (by positivity)
  have ht1 : γ * ((⌊(γ * Real.log 3)⁻¹⌋ : ℤ) : ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Int.floor_le _) hγ.le).trans ?_
    rw [mul_inv, mul_inv_cancel_left₀ hγ.ne']
    exact inv_le_one_of_one_le₀ hlog
  have hkl' : k ≤ l := by omega
  have hnk' : n ≤ k := by omega
  have hmolk : molecularRatio M.nu γ cstar (k + 2) ≤ 1 / (blockLength κ γ : ℝ) :=
    (zcells_molecularRatio_mono hγ hcstar.1 hnk').trans hmol
  obtain ⟨f, hf, G, hG, hGP, HG⟩ := Hw γ hγ h₁ M hM hR p hp hpw n hmol (k + 2) (by linarith only [hk]) e e' he he'
  refine ⟨f, hf, ?_⟩
  set S := structureFn M e' p (k + 2) n hnk with hS
  set h := (blockLength κ γ).toNat with hh
  -- the small cells
  have hsmall (z : Fin d → ℤ) : M.P.toMeasure {ω | ¬ SmallCell T M ε b h p n L k e f S z ω} ≤
      ENNReal.ofReal (1 / 2000) := by
    have e₁ := Hf γ M hM hR h₅ h z (show k + 2 + b ≤ L by omega)
    have e₂ := observable_tail M hC hp1 (S := S) (F := fun ω ↦ ∑ i : Fin d,
      flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (k + 2) (cellWindow k z) ω) fun {η} hη hη' ↦ by
        have h := (Hm γ hγ h₂ M hM hR p hp hpm n hmol e' he' (k + 2) hnk (k + 2) le_rfl).2 Unit
          (fun _ ↦ cellWindow k z) (fun _ ↦ rfl) hη hη'
        simpa only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one, div_one] using h
    have e₃ := measure_translate_le M hR (latticePt k z) hG hGP
      (A := {ω | ∀ ζ v : Vec d, vecNorm ζ = 1 → vecNorm v = 1 → T.θ ≤ |vecDot f ζ| → vecNorm (v - e) ≤ T.δ →
        ENNReal.ofReal (T.cdir ^ p) * S ≤ ENNReal.ofReal (cellAvg (lowCellsOf n k z) fun y ↦
          |vecDot v (matVecMul (cubeMatrix M.nu_pos (k + 2) (latticePt k z) (cube (latticePt n y) n) ω) ζ)| ^ p)})
      fun ω hω ζ v hζ hv hθ' hve ↦ by
        refine (HG _ hω ζ v hζ hv hθ' hve).trans_eq (congrArg ENNReal.ofReal ?_)
        rw [cellAvg_lowCellsOf hnk' z fun y ↦
          |vecDot v (matVecMul (cubeMatrix M.nu_pos (k + 2) (latticePt k z) (cube (latticePt n y) n) ω) ζ)| ^ p]
        refine Eq.trans ?_ (gndesc_cellAvg_congr_set
          (show cellIndex d n (k + 2 - 2) = cellIndex d n k by rw [add_sub_cancel_right]) fun i ↦ |vecDot v (matVecMul
          (cubeMatrix M.nu_pos (k + 2) (latticePt k z) (cube (latticePt n (i + dcScale n k z)) n) ω) ζ)| ^ p)
        refine congrArg (cellAvg _) (funext fun i ↦ ?_)
        rw [cubeMatrix_translate M.nu_pos hnk' hnk z (i := i) (by rw [sub_zero]; exact i.2) ω]
    refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans (add_le_add e₁ e₂)) e₃).trans_eq ?_))
    · by_contra hc
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hc
      exact hω ⟨not_not.1 hc.1.1, not_not.1 hc.1.2, hc.2⟩
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  -- the large cell
  have e₁ := Hf γ M hM hR h₅ h w hL
  have hS₂ : structureFn M e' 2 (l + 2) k (by omega) ≤ ENNReal.ofReal (Real.exp (4 * C')) := by
    refine (Ht γ hγ h₃ M hM hR k (l + 2) (by omega) hmolk e' he').trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have h7 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
    have h8 : γ * (((l + 2 : ℤ) : ℝ) - k) ≤ 3 := by
      rw [hkl]
      push_cast
      linarith only [ht1, hγ1]
    have := mul_le_mul_of_nonneg_left (add_le_add h7 h8) (zero_le_one.trans hC')
    linarith only [this]
  have e₂ := observable_tail M hC (p := 2) one_le_two (S := structureFn M e' 2 (l + 2) k (by omega))
    (F := fun ω ↦ ∑ i : Fin d,
      flatObservable (sigmaBar M) Cδ M.nu k (Pi.single i 1) 2 (l + 2) (cellWindow l w) ω) fun {η} hη hη' ↦ by
        have h := (Hm γ hγ h₂ M hM hR 2 le_rfl (hp.trans hpm) k hmolk e' he' (l + 2) (by omega) (l + 2) le_rfl).2 Unit
          (fun _ ↦ cellWindow l w) (fun _ ↦ rfl) hη hη'
        simpa only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one, div_one] using h
  subst hkl
  obtain ⟨G', hG', hGP', HG'⟩ := Hh γ hγ h₄ M hM hR f hf l hmolk
  have e₃ := measure_translate_le M hR (latticePt l w) hG' hGP'
    (A := {ω | ∀ ζ ∈ T.net, 95 / 100 * ((lowCellsOf (l - ⌊(γ * Real.log 3)⁻¹⌋) l w).ncard : ℝ) ≤
      ({y | y ∈ lowCellsOf (l - ⌊(γ * Real.log 3)⁻¹⌋) l w ∧
        MatrixChaos.frobNorm (cubeMatrix M.nu_pos (l + 2) (latticePt l w)
          (cube (latticePt (l - ⌊(γ * Real.log 3)⁻¹⌋) y) (l - ⌊(γ * Real.log 3)⁻¹⌋)) ω) ≤ T.C₂ ∧
        3 * T.δ₀ ≤ |vecDot f (matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l w)
          (cube (latticePt (l - ⌊(γ * Real.log 3)⁻¹⌋) y) (l - ⌊(γ * Real.log 3)⁻¹⌋)) ω) ζ)|}.ncard : ℝ)})
    fun ω hω ζ hζ ↦ by
      have h := HG' _ hω ζ hζ
      rw [lowCellsOf_ncard hkl' w, ncard_lowCellsOf hkl' w fun y ↦ MatrixChaos.frobNorm (cubeMatrix M.nu_pos (l + 2)
        (latticePt l w) (cube (latticePt (l - ⌊(γ * Real.log 3)⁻¹⌋) y) (l - ⌊(γ * Real.log 3)⁻¹⌋)) ω) ≤ T.C₂ ∧
        3 * T.δ₀ ≤ |vecDot f (matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l w)
          (cube (latticePt (l - ⌊(γ * Real.log 3)⁻¹⌋) y) (l - ⌊(γ * Real.log 3)⁻¹⌋)) ω) ζ)|]
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective] at h
      refine h.trans_eq (congrArg (fun s : Set (Fin d → ℤ) ↦ (s.ncard : ℝ)) ?_)
      ext i
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.2, ?_⟩
        rw [cubeMatrix_translate M.nu_pos hkl' (by omega) w (i := y)
          (by rw [sub_zero, add_sub_cancel_right]; exact y.2) ω]
        exact hy
      · rintro ⟨hi, hy⟩
        rw [cubeMatrix_translate M.nu_pos hkl' (by omega) w (i := i)
          (by rw [sub_zero, add_sub_cancel_right]; exact hi) ω] at hy
        exact ⟨⟨i, hi⟩, hy, rfl⟩
  have e₄ := count_tail M.P.toMeasure (lowCellsOf_finite hkl' w).toFinset
    (fun z ↦ {ω | ¬ SmallCell T M ε b h p n L _ e f S z ω}) fun z _ ↦ hsmall z
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add e₁ e₂)) e₃))
      e₄).trans ?_))
  · by_contra hc
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hc
    refine hω ⟨not_not.1 hc.1.1.1, ?_, hc.1.2, ?_⟩
    · refine (not_not.1 hc.1.1.2).trans ((mul_le_mul_right hS₂ _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
    · have := not_not.1 hc.2
      simp only [Set.Finite.mem_toFinset, ← Set.ncard_eq_toFinset_card _ (lowCellsOf_finite hkl' w)] at this
      exact this
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    refine (ENNReal.ofReal_le_ofReal (by norm_num : _ ≤ (1 / 100 : ℝ))).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

end ScalarMultifractal.Viscous
