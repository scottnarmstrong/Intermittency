module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix

import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Inviscid.MeasureProps.Props.Basic

/-! # Moments of the cell gradients and the cells next to the boundary (`sections/09:73-99`)

`ljlowB_columnMoment` is `E ⨍_{Q ∈ 𝒞_n(□_{m−2})} 1_S(Q) |𝔹_Q ξ|^r`, with `Q = y + □_n`. The set
`ljlowB_interiorCells` is `𝒞°` of Step 3, the cells with `Q_{n+1} ⊆ □_{m−2}`; its complement is a
proportion at most `2d·3^{−(m−n−2)}` of all cells. `ljlowB_columnMoment_le_add` is the Hölder
inequality of Case 1 of Step 5. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- `E ⨍_{Q ∈ 𝒞_n(□_{m−2})} 1_S(Q) |𝔹_Q ξ|^r` (`sections/09:79-99`), `Q = y + □_n` indexed by
`y ∈ S`. With `S = Set.univ` this is the column moment of the cell matrices at the slope `ξ`. -/
@[expose] noncomputable def ljlowB_columnMoment (M : ABKModel d) (r : ℝ) (m n : ℤ)
    (S : Set (Fin d → ℤ)) (ξ : Vec d) : ℝ≥0∞ :=
  haveI := neZero_of_model M
  ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
    S.indicator (fun z ↦ Book.Ch02.vecNorm
      (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ r) y.1) ∂M.P.toMeasure

/-- `𝒞°`: the centres `y` of the cells `Q = y + □_n` with `Q_{n+1} = y + □_{n+1} ⊆ □_{m−2}`
(`sections/09:73`). -/
@[expose] def ljlowB_interiorCells (d : ℕ) (n m : ℤ) : Set (Fin d → ℤ) :=
  {y | cube (latticePt n y) (n + 1) ⊆ cube (0 : Vec d) (m - 2)}

/-- The cells outside `𝒞°` are a proportion at most `2d·3^{−(m−n−2)}` of `𝒞_n(□_{m−2})`
(`sections/09:73`). -/
theorem ljlowB_ncard_diff_interiorCells_le {n m : ℤ} (hm : n + 2 ≤ m) :
    (((cellIndex d n (m - 2)) \ ljlowB_interiorCells d n m).ncard : ℝ) ≤
      2 * d * (3 : ℝ) ^ (-((m : ℝ) - n - 2)) * (cellIndex d n (m - 2)).ncard := by
  set k : ℕ := (m - 2 - n).toNat with hk
  have hkm : (k : ℤ) = m - 2 - n := Int.toNat_of_nonneg (by omega)
  obtain ⟨a, ha⟩ : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
  have haR : (3 : ℝ) ^ k = 2 * a + 1 := by exact_mod_cast ha
  have ha0 : 0 ≤ a := by
    have : (0 : ℤ) < 3 ^ k := by positivity
    omega
  have hpow : (3 : ℝ) ^ (m - 2) = (3 : ℝ) ^ n * (3 : ℝ) ^ k := by
    rw [← zpow_natCast (3 : ℝ) k, ← zpow_add₀ (by norm_num), hkm]
    congr 1
    ring
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  -- the norm of a lattice point
  have hnorm : ∀ (y : Fin d → ℤ) (t : ℝ), 0 < t →
      (‖latticePt n y‖ < (3 : ℝ) ^ n * t ↔ ∀ i, |(y i : ℝ)| < t) := fun y t ht ↦ by
    rw [pi_norm_lt_iff (by positivity)]
    refine forall_congr' fun i ↦ ?_
    rw [show latticePt n y i = (3 : ℝ) ^ n * (y i : ℝ) from rfl, Real.norm_eq_abs, abs_mul,
      abs_of_pos h3n, mul_lt_mul_iff_right₀ h3n]
  have hmem : ∀ y : Fin d → ℤ, y ∈ cellIndex d n (m - 2) ↔ ∀ i, |y i| ≤ a := fun y ↦ by
    rw [ivcells_mem_cellIndex, Dimension.cube_eq_ball, mem_ball_zero_iff, hpow, mul_div_assoc,
      hnorm y _ (by positivity)]
    refine forall_congr' fun i ↦ ?_
    rw [haR, ← Int.cast_abs]
    constructor
    · intro h
      have : ((|y i| : ℤ) : ℝ) < ((a + 1 : ℤ) : ℝ) := by push_cast at h ⊢; linarith
      have := Int.cast_lt.1 this
      omega
    · intro h
      have : ((|y i| : ℤ) : ℝ) ≤ (a : ℝ) := Int.cast_le.2 h
      linarith
  have hint : ∀ y : Fin d → ℤ, (∀ i, |y i| ≤ a - 1) → y ∈ ljlowB_interiorCells d n m :=
    fun y hy ↦ by
    have ha1 : (0 : ℝ) < a - 1 / 2 ∨ d = 0 := by
      rcases Nat.eq_zero_or_pos d with h | h
      · exact .inr h
      · have h1 : (1 : ℤ) ≤ a := by
          have := hy ⟨0, h⟩
          have := abs_nonneg (y ⟨0, h⟩)
          omega
        have : (1 : ℝ) ≤ a := by exact_mod_cast h1
        exact .inl (by linarith)
    rcases ha1 with ha1 | rfl
    swap
    · intro x _
      rw [Dimension.cube_eq_ball, mem_ball_zero_iff, Subsingleton.elim x 0, norm_zero]
      positivity
    change cube (latticePt n y) (n + 1) ⊆ cube (0 : Vec d) (m - 2)
    rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball]
    refine Metric.ball_subset_ball' ?_
    have ha1' : (1 : ℝ) ≤ a := by
      have : (0 : ℝ) < a := by linarith
      have : 0 < a := by exact_mod_cast this
      exact_mod_cast (show 1 ≤ a by omega)
    have hle : ‖latticePt n y‖ ≤ (3 : ℝ) ^ n * (a - 1) := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg h3n.le (by linarith))).2 fun i ↦ ?_
      rw [show latticePt n y i = (3 : ℝ) ^ n * (y i : ℝ) from rfl, Real.norm_eq_abs, abs_mul,
        abs_of_pos h3n, ← Int.cast_abs]
      refine mul_le_mul_of_nonneg_left ?_ h3n.le
      exact_mod_cast hy i
    rw [dist_zero_right, hpow, haR, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    linarith
  set I : Finset ℤ := Finset.Icc (-a) a
  have hI : I.card = 3 ^ k := by
    have : (I.card : ℤ) = 3 ^ k := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega), ha]
      ring
    exact_mod_cast this
  have hsub : (cellIndex d n (m - 2)) \ ljlowB_interiorCells d n m ⊆
      ↑(Finset.univ.biUnion fun i : Fin d ↦
        Fintype.piFinset (Function.update (fun _ ↦ I) i {-a, a})) := by
    rintro y ⟨hy, hyi⟩
    rw [hmem] at hy
    obtain ⟨i, hi⟩ : ∃ i, ¬ |y i| ≤ a - 1 := not_forall.1 fun h ↦ hyi (hint y h)
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe, Fintype.mem_piFinset]
    refine ⟨i, fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Finset.mem_insert, Finset.mem_singleton]
      have h1 : |y j| = a := le_antisymm (hy j) (by omega)
      rcases (abs_eq ha0).1 h1 with h | h
      · exact .inr h
      · exact .inl h
    · rw [Function.update_of_ne hj]
      exact Finset.mem_Icc.2 (abs_le.1 (hy j))
  have hface : ∀ i : Fin d, (Fintype.piFinset (Function.update (fun _ ↦ I) i {-a, a})).card ≤
      2 * (3 ^ k) ^ (d - 1) := fun i ↦ by
    rw [Fintype.card_piFinset,
      show (fun j ↦ (Function.update (fun _ : Fin d ↦ I) i {-a, a} j).card) =
        Function.update (fun _ : Fin d ↦ I.card) i ({-a, a} : Finset ℤ).card from
        funext fun j ↦ Function.apply_update (fun _ s ↦ Finset.card s) _ _ _ _,
      Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const, hI,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
    exact Nat.mul_le_mul_right _ Finset.card_le_two
  have hcard : ((cellIndex d n (m - 2)) \ ljlowB_interiorCells d n m).ncard ≤
      d * (2 * (3 ^ k) ^ (d - 1)) := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ hface i).trans ?_
    simp
  have hall : (cellIndex d n (m - 2)).ncard = (3 ^ k) ^ d := by
    rw [TwoLevel.ncard_cellIndex_eq_pow (by omega : n ≤ m - 2), ← hk, ← pow_mul, mul_comm]
  have h3 : (3 : ℝ) ^ (-((m : ℝ) - n - 2)) = ((3 : ℝ) ^ k)⁻¹ := by
    have h : (k : ℝ) = (m : ℝ) - n - 2 := by
      have : ((k : ℤ) : ℝ) = ((m - 2 - n : ℤ) : ℝ) := by rw [hkm]
      push_cast at this
      linarith
    rw [← h, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hall, h3]
  refine (Nat.cast_le.2 hcard).trans (le_of_eq ?_)
  push_cast
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · simp [h0]
  have e : ((3 : ℝ) ^ k) ^ d = ((3 : ℝ) ^ k) ^ (d - 1) * (3 : ℝ) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel h0]
  rw [e]
  field_simp

/-- Hölder's inequality with exponents `h`, `h/(h−1)` over the cells only:
`⨍ 1_{Sᶜ} a^{p(1−1/h)} ≤ ρ^{1/h} (⨍ a^p)^{1−1/h}`. -/
private theorem ljlowB_cellAvg_compl_le {s : Set (Fin d → ℤ)} (hs : s.Finite)
    (S : Set (Fin d → ℤ)) {ρ h p : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ((s \ S).ncard : ℝ) ≤ ρ * s.ncard)
    (hh : 1 < h) (a : (Fin d → ℤ) → ℝ) (ha : ∀ y, 0 ≤ a y) :
    cellAvg s (fun y ↦ Sᶜ.indicator (fun w ↦ a w ^ (p * (1 - 1 / h))) y.1) ≤
      ρ ^ (1 / h) * (cellAvg s fun y ↦ a y.1 ^ p) ^ (1 - 1 / h) := by
  have := hs.fintype
  have hh0 : h ≠ 0 := by positivity
  have hh1 : h - 1 ≠ 0 := by linarith
  have hθ : 0 < 1 - 1 / h := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hh
  set N : ℝ := ((Nat.card s : ℕ) : ℝ) with hN
  have hNs : (s.ncard : ℝ) = N := by rw [hN, Nat.card_coe_set_eq]
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ N from Nat.cast_nonneg _) with hN0 | hN0
  · simp only [cellAvg, ← hN, ← hN0, div_zero]
    positivity
  simp only [cellAvg, ← hN, finsum_eq_sum_of_fintype]
  set χ : s → ℝ := fun y ↦ Sᶜ.indicator (fun _ ↦ 1) y.1 with hχ
  have hχ0 : ∀ y, 0 ≤ χ y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hχpow : ∀ y, χ y ^ h = χ y := fun y ↦ by
    by_cases hy : y.1 ∈ Sᶜ
    · simp only [hχ, Set.indicator_of_mem hy, Real.one_rpow]
    · simp only [hχ, Set.indicator_of_notMem hy, Real.zero_rpow hh0]
  have hterm : ∀ y : s, Sᶜ.indicator (fun w ↦ a w ^ (p * (1 - 1 / h))) y.1 =
      χ y * a y.1 ^ (p * (1 - 1 / h)) := fun y ↦ by
    by_cases hy : y.1 ∈ Sᶜ
    · simp only [hχ, Set.indicator_of_mem hy, one_mul]
    · simp only [hχ, Set.indicator_of_notMem hy, zero_mul]
  have hsum : ∑ y, χ y ≤ ρ * N := by
    classical
    refine le_of_eq_of_le ?_ (hNs ▸ hρ)
    have e : ∑ y, χ y = ∑ y ∈ hs.toFinset, Sᶜ.indicator (fun _ ↦ (1 : ℝ)) y :=
      (Finset.sum_subtype hs.toFinset (fun _ ↦ hs.mem_toFinset)
        (Sᶜ.indicator fun _ ↦ (1 : ℝ))).symm
    simp only [e, Set.indicator_apply, Finset.sum_boole]
    rw [Set.ncard_eq_toFinset_card _ (hs.subset Set.sdiff_subset)]
    congr 2
    ext y
    simp
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (p := h) (q := h / (h - 1)) (f := χ) (g := fun y : s ↦ a y.1 ^ (p * (1 - 1 / h)))
    (Real.HolderConjugate.conjExponent hh) (fun y _ ↦ hχ0 y)
    (fun y _ ↦ Real.rpow_nonneg (ha _) _)
  have hq : ∀ y : s, (a y.1 ^ (p * (1 - 1 / h))) ^ (h / (h - 1)) = a y.1 ^ p := fun y ↦ by
    rw [← Real.rpow_mul (ha _)]
    congr 1
    field_simp
  have h1q : 1 / (h / (h - 1)) = 1 - 1 / h := by field_simp
  simp only [hχpow, hq, h1q] at hH
  simp_rw [hterm]
  have hA : 0 ≤ ∑ y : s, a y.1 ^ p := Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (ha _) _
  rw [div_le_iff₀ hN0, Real.div_rpow hA hN0.le]
  refine hH.trans ?_
  have hN' : N ^ (1 / h) * N ^ (1 - 1 / h) = N := by
    rw [← Real.rpow_add hN0, add_sub_cancel, Real.rpow_one]
  have hNθ : (N ^ (1 - 1 / h)) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  calc (∑ y, χ y) ^ (1 / h) * (∑ y : s, a y.1 ^ p) ^ (1 - 1 / h)
      ≤ (ρ * N) ^ (1 / h) * (∑ y : s, a y.1 ^ p) ^ (1 - 1 / h) := by
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
          (Finset.sum_nonneg fun y _ ↦ hχ0 y) hsum (by positivity)) (by positivity)
    _ = ρ ^ (1 / h) * ((∑ y : s, a y.1 ^ p) ^ (1 - 1 / h) / N ^ (1 - 1 / h)) * N := by
        rw [Real.mul_rpow hρ0 hN0.le]
        conv_rhs => arg 2; rw [← hN']
        field_simp

private theorem ljlowB_measurable_column [NeZero d] (M : ABKModel d) {n m : ℤ} (hm : n + 2 ≤ m)
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2)) :
    Measurable fun z : Vec d × (ℤ → ShellField d) ↦ Book.Ch02.vecNorm
      (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) z.2) z.1) := by
  have hy' : y - 0 ∈ cellIndex d n (m - 2) := by rwa [sub_zero]
  have h0 : latticePt n (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [latticePt]
  have hB : ∀ ω, cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω =
      cellMatrix M.nu_pos hm (z := 0) (z' := y) hy' ω := fun ω ↦ by
    rw [← cubeMatrix_eq_cellMatrix M.nu_pos hm hy' ω, h0]
  simp only [hB]
  have hv : Measurable fun z : Vec d × (ℤ → ShellField d) ↦
      matVecMul (cellMatrix M.nu_pos hm (z := 0) (z' := y) hy' z.2) z.1 :=
    Measurable.of_eval fun i ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_cellMatrix M.nu_pos hm hy' i j).comp measurable_snd).mul
        ((measurable_pi_apply j).comp measurable_fst)
  exact (continuous_norm.comp (PiLp.continuous_toLp 2 _)).measurable.comp hv

/-- The Hölder step of Case 1 (`sections/09:91`): the cells outside `S`, a proportion at most `ρ`,
contribute at most `ρ^{1/h} Φ_p^{1−1/h}` to the moment of order `p(1−1/h)`, averaged over any law
`π` of the slope. -/
theorem ljlowB_columnMoment_le_add (M : ABKModel d) {n m : ℤ} (hm : n + 2 ≤ m)
    (S : Set (Fin d → ℤ)) {ρ h p : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : (((cellIndex d n (m - 2)) \ S).ncard : ℝ) ≤ ρ * (cellIndex d n (m - 2)).ncard)
    (hh : 1 < h) (π : Measure (Vec d)) [IsProbabilityMeasure π] :
    ∫⁻ ξ, ljlowB_columnMoment M (p * (1 - 1 / h)) m n Set.univ ξ ∂π ≤
      ∫⁻ ξ, ljlowB_columnMoment M (p * (1 - 1 / h)) m n S ξ ∂π +
        ENNReal.ofReal (ρ ^ (1 / h)) *
          (∫⁻ ξ, ljlowB_columnMoment M p m n Set.univ ξ ∂π) ^ (1 - 1 / h) := by
  have := neZero_of_model M
  have hfin := finite_cellIndex d n (m - 2)
  have := hfin.fintype
  have hθ : 0 < 1 - 1 / h := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hh
  have hθ1 : 1 - 1 / h ≤ 1 := sub_le_self _ (div_nonneg zero_le_one (by linarith))
  -- `|𝔹_{y+□_n} ξ|` as a function of the slope, the environment and `y`
  obtain ⟨a, ha⟩ : ∃ a : Vec d × (ℤ → ShellField d) → (Fin d → ℤ) → ℝ, a = fun z y ↦
      Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) z.2) z.1) :=
    ⟨_, rfl⟩
  have ha0 : ∀ z y, 0 ≤ a z y := fun _ _ ↦ by
    rw [ha]
    exact norm_nonneg _
  have hameas : ∀ y : cellIndex d n (m - 2), Measurable fun z ↦ a z y.1 := fun y ↦ by
    simp only [ha]
    exact ljlowB_measurable_column M hm y.2
  have hFmeas : ∀ (T : Set (Fin d → ℤ)) (r : ℝ), Measurable fun z ↦ ENNReal.ofReal
      (cellAvg (cellIndex d n (m - 2)) fun y ↦ T.indicator (fun w ↦ a z w ^ r) y.1) :=
    fun T r ↦ by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    refine ((Finset.measurable_sum _ fun y _ ↦ ?_).div_const _).ennreal_ofReal
    by_cases hy : y.1 ∈ T
    · simp only [Set.indicator_of_mem hy]
      exact (hameas y).pow_const r
    · simp only [Set.indicator_of_notMem hy]
      exact measurable_const
  have hmoment : ∀ (T : Set (Fin d → ℤ)) (r : ℝ) (ξ : Vec d),
      ljlowB_columnMoment M r m n T ξ = ∫⁻ ω, ENNReal.ofReal
        (cellAvg (cellIndex d n (m - 2)) fun y ↦
          T.indicator (fun w ↦ a (ξ, ω) w ^ r) y.1) ∂M.P.toMeasure := fun _ _ _ ↦ by
    subst ha
    rfl
  have hF0 : ∀ (T : Set (Fin d → ℤ)) (r : ℝ) z,
      0 ≤ cellAvg (cellIndex d n (m - 2)) fun y ↦ T.indicator (fun w ↦ a z w ^ r) y.1 :=
    fun T r z ↦ div_nonneg (finsum_nonneg fun y ↦ Set.indicator_nonneg
      (fun _ _ ↦ Real.rpow_nonneg (ha0 _ _) _) _) (Nat.cast_nonneg _)
  have hpt : ∀ z, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        Set.univ.indicator (fun w ↦ a z w ^ (p * (1 - 1 / h))) y.1) ≤
      ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        S.indicator (fun w ↦ a z w ^ (p * (1 - 1 / h))) y.1) +
      ENNReal.ofReal (ρ ^ (1 / h)) * ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        Set.univ.indicator (fun w ↦ a z w ^ p) y.1) ^ (1 - 1 / h) := by
    intro z
    have hsplit : (cellAvg (cellIndex d n (m - 2)) fun y ↦
          Set.univ.indicator (fun w ↦ a z w ^ (p * (1 - 1 / h))) y.1) =
        (cellAvg (cellIndex d n (m - 2)) fun y ↦
          S.indicator (fun w ↦ a z w ^ (p * (1 - 1 / h))) y.1) +
        cellAvg (cellIndex d n (m - 2)) fun y ↦
          Sᶜ.indicator (fun w ↦ a z w ^ (p * (1 - 1 / h))) y.1 := by
      simp only [cellAvg, finsum_eq_sum_of_fintype, ← add_div, ← Finset.sum_add_distrib,
        Set.indicator_self_add_compl_apply, Set.indicator_univ]
    have hle : (cellAvg (cellIndex d n (m - 2)) fun y ↦
          Sᶜ.indicator (fun w ↦ a z w ^ (p * (1 - 1 / h))) y.1) ≤
        ρ ^ (1 / h) * (cellAvg (cellIndex d n (m - 2)) fun y ↦
          Set.univ.indicator (fun w ↦ a z w ^ p) y.1) ^ (1 - 1 / h) := by
      simp only [Set.indicator_univ]
      exact ljlowB_cellAvg_compl_le hfin S hρ0 hρ hh (a z) (ha0 z)
    rw [hsplit, ENNReal.ofReal_add (hF0 _ _ _) (hF0 _ _ _),
      ENNReal.ofReal_rpow_of_nonneg (hF0 _ _ _) hθ.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0 _)]
    gcongr
  simp_rw [hmoment]
  have hin : ∀ (T : Set (Fin d → ℤ)) (r : ℝ), Measurable fun ξ ↦ ∫⁻ ω, ENNReal.ofReal
      (cellAvg (cellIndex d n (m - 2)) fun y ↦
        T.indicator (fun w ↦ a (ξ, ω) w ^ r) y.1) ∂M.P.toMeasure :=
    fun T r ↦ (hFmeas T r).lintegral_prod_right'
  have hsec : ∀ (T : Set (Fin d → ℤ)) (r : ℝ) (ξ : Vec d), Measurable fun ω ↦ ENNReal.ofReal
      (cellAvg (cellIndex d n (m - 2)) fun y ↦ T.indicator (fun w ↦ a (ξ, ω) w ^ r) y.1) :=
    fun T r ξ ↦ (hFmeas T r).comp measurable_prodMk_left
  refine (lintegral_mono fun ξ ↦ (?_ : _ ≤
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          S.indicator (fun w ↦ a (ξ, ω) w ^ (p * (1 - 1 / h))) y.1) ∂M.P.toMeasure) +
        ENNReal.ofReal (ρ ^ (1 / h)) *
          (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            Set.univ.indicator (fun w ↦ a (ξ, ω) w ^ p) y.1) ∂M.P.toMeasure) ^
              (1 - 1 / h))).trans ?_
  · refine (lintegral_mono fun ω ↦ hpt (ξ, ω)).trans ?_
    rw [lintegral_add_left (hsec _ _ _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact ivprop_lintegral_rpow_le (hsec _ _ _).aemeasurable hθ hθ1
  · rw [lintegral_add_left (hin _ _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact ivprop_lintegral_rpow_le (hin _ _).aemeasurable hθ hθ1

end LagrangianIntermittency.PathMoments
