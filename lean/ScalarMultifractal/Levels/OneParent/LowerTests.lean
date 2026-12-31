module

public import AnomalousScaling.Model.Core.Model
public import ScalarMultifractal.Levels.OneParent.LowerBad
public import ScalarMultifractal.Levels.OneParent.Regions
public import ScalarMultifractal.Levels.Parent.Statement
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import QuenchedIntermittency.Lower.Main.Interior
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import ScalarMultifractal.Levels.OneParent.Local

/-!
# The lower tests of several surfaces

Source: `sections/07-levels.tex:118` (Step 4 of the proof of Proposition 7.5). A surface fails the lower tests if for
some cell `U` of scale `v` near it the bad cells of scale `v - k`, `k = k_prep`, in the interior of `U` fill more than
the fraction `3^{-T}` of `U`. The event depends on the shells of index at most `l̄` near the surface. So the surfaces
of a set `J` all fail with probability at most `(m+1)^{-4 #J}`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open IntermittentField QuenchedIntermittency ScalarMultifractal.Levels.Surfaces ScalarMultifractal.Viscous
open ScalarMultifractal.Levels.Parent
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The bad region of the cell `U` of scale `v` and index `z`: the base cells of scale `v - k` in the interior of `U` with few
good ancestors. -/
@[expose] def cellBadRegion {Ω : Type*} (v k : ℤ) (Δ : ℕ) (good : ℤ → (Fin d → ℤ) → Set Ω) (z : Fin d → ℤ) (ω : Ω) : Set (Vec d) :=
  lowBadRegion (v - k) (lowInteriorRegion (cube (latticePt v z) v) (v - lowS k)) (fewGood (v - k) Δ (lowT Δ k) good) ω

/-- The surface `Σ_j` fails the lower tests. -/
@[expose] def lowerFail {Ω : Type*} (c : Vec d) (m j : ℕ) (Δ : ℕ) (good : ℤ → (Fin d → ℤ) → Set Ω) : Set Ω :=
  {ω | ∃ z ∈ nearCells c m j, (1 / 3) ^ lowT Δ (prepDepth m) * volume (cube (latticePt (boxScale d m) z) (boxScale d m)) <
    volume (cellBadRegion (boxScale d m) (prepDepth m) Δ good z ω)}

/-- The numbers of the lower tests of one surface. -/
private theorem eventually_numbers (d : ℕ) (hd : 1 ≤ d) (Δ b : ℕ) (hΔ : 4 ≤ Δ) : ∀ᶠ m : ℕ in atTop,
    25 * (Δ : ℤ) ≤ prepDepth m ∧ 2 * (b : ℤ) + 20 ≤ prepDepth m ∧ 1 ≤ m ∧
    ENNReal.ofReal ((432000 * d * ((m : ℝ) + 1) ^ 7) ^ d) * ((4 * (1 / 9) ^ lowT Δ (prepDepth m) +
      ENNReal.ofReal ((m + 6000 * d * (m + 1)) * (486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2)))) /
        (1 / 3) ^ lowT Δ (prepDepth m)) ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) := by
  have hx : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hc₀ := lowC0_pos (show 0 < Δ by omega)
  have hlog := Real.tendsto_log_atTop.comp hx
  have hlit : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ 1 / 2 * x := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop 0]
      with x h h0
    rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg h0] at h
    exact h
  set A : ℝ := (432000 * d) ^ d with hA
  set B : ℝ := A * ((1 + 6000 * d) * (486000 * d) ^ d) with hB
  have hpe : Tendsto (fun x : ℝ ↦ 2 * B * (x ^ (8 * d + 5) * Real.exp (-x))) atTop (𝓝 (2 * B * 0)) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero _).const_mul _
  rw [mul_zero] at hpe
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  filter_upwards [hlog.eventually_ge_atTop (25 * Δ + 2 * b + 21), hlog.eventually_ge_atTop ((7 * d + 5) / lowC0 Δ),
    hx.eventually hlit, hx.eventually_ge_atTop (8 * A), hx.eventually_ge_atTop 7, (hpe.comp hx).eventually_le_const one_pos,
    eventually_ge_atTop 1] with m h1 h2 h3 h4 h5 h6 hm
  set x : ℝ := (m : ℝ) + 1 with hxdef
  simp only [Function.comp_apply] at h1 h2 h6
  have hx0 : 0 < x := by positivity
  have hk : Real.log x ^ 2 ≤ prepDepth m := Nat.le_ceil _
  have hk' : (prepDepth m : ℝ) ≤ Real.log x ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl1 : 1 ≤ Real.log x := by linarith [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hkk : (25 * Δ + 2 * b + 21 : ℝ) ≤ prepDepth m := by nlinarith
  have hk1 : 25 * Δ + 2 * b + 21 ≤ prepDepth m := by exact_mod_cast hkk
  refine ⟨by omega, by omega, hm, ?_⟩
  set T := lowT Δ (prepDepth m) with hT
  have h3T : (1 / 3 : ℝ≥0∞) ^ T = ENNReal.ofReal ((1 / 3) ^ T) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h9T : (1 / 9 : ℝ≥0∞) ^ T = ENNReal.ofReal ((1 / 9) ^ T) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hm9 : (m : ℝ) + 6000 * d * (m + 1) ≤ (1 + 6000 * d) * x := by
    rw [hxdef]
    linarith
  rw [h3T, h9T, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the first term
  have t1 : (1 / 3 : ℝ) ^ T ≤ x ^ (-((7 * d + 5 : ℕ) : ℝ)) := by
    have h := three_zpow_neg_lowT_le (Δ := Δ) hΔ (k := prepDepth m) (by omega)
    rw [zpow_neg, zpow_natCast, ← hT, ← inv_pow] at h
    rw [one_div]
    refine h.trans ?_
    rw [Real.rpow_def_of_pos hx0]
    refine Real.exp_le_exp.2 ?_
    have h7 : (7 * d + 5 : ℝ) ≤ Real.log x * lowC0 Δ := (div_le_iff₀ hc₀).1 h2
    have h8 : Real.log x * (7 * d + 5) ≤ lowC0 Δ * (prepDepth m : ℤ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h7 (zero_le_one.trans hl1), mul_le_mul_of_nonneg_left hk hc₀.le]
    push_cast at h8 ⊢
    linarith
  -- the second term
  have t2 : (3 : ℝ) ^ T * Real.exp (-((m : ℝ) ^ 2)) ≤ Real.exp (-x) := by
    have hTk : (T : ℝ) ≤ Real.log x ^ 2 + 1 := by
      refine le_trans ?_ hk'
      have h := lowT_mul_le (show 0 < Δ by omega) (k := prepDepth m) (by omega)
      have h8 : (T : ℤ) ≤ (Δ : ℤ) * T := le_mul_of_one_le_left (Nat.cast_nonneg T) (by omega)
      rw [← hT] at h
      have h7 : (T : ℤ) ≤ prepDepth m := by omega
      exact_mod_cast h7
    have he : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc (3 : ℝ) ^ T * Real.exp (-((m : ℝ) ^ 2)) ≤ (Real.exp 2) ^ T * Real.exp (-((m : ℝ) ^ 2)) := by gcongr
      _ = Real.exp (T * 2 - (m : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; rfl
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : (m : ℝ) = x - 1 := by rw [hxdef]; ring
        rw [this]
        nlinarith
  have e3 : ((1 / 3 : ℝ) ^ T)⁻¹ = 3 ^ T := by rw [one_div, inv_pow, inv_inv]
  have e9 : (1 / 9 : ℝ) ^ T * 3 ^ T = (1 / 3) ^ T := by rw [← mul_pow]; norm_num
  have hP : (432000 * (d : ℝ) * x ^ 7) ^ d = A * x ^ (7 * d) := by rw [hA, mul_pow _ (x ^ 7), ← pow_mul]
  have x4 : x ^ (-4 : ℝ) = (x ^ 4)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  calc _ = 4 * A * x ^ (7 * d) * ((1 / 9) ^ T * 3 ^ T) + A * x ^ (7 * d) *
          (((m : ℝ) + 6000 * d * (m + 1)) * (486000 * d * (m + 1)) ^ d) * (3 ^ T * Real.exp (-((m : ℝ) ^ 2))) := by
        rw [hP, div_eq_mul_inv, e3]
        ring
    _ ≤ 4 * A * x ^ (7 * d) * x ^ (-((7 * d + 5 : ℕ) : ℝ)) + A * x ^ (7 * d) *
          (((1 + 6000 * d) * x) * (486000 * d * x) ^ d) * Real.exp (-x) := by
        rw [e9]
        gcongr
    _ = 4 * A * (x ^ 5)⁻¹ + B * (x ^ (8 * d + 5) * Real.exp (-x)) * (x ^ 4)⁻¹ := by
        rw [Real.rpow_neg hx0.le, Real.rpow_natCast, pow_add x (7 * d) 5, hB, show 8 * d + 5 = 7 * d + d + 1 + 4 by ring,
          pow_add x (7 * d + d + 1), pow_add x (7 * d + d), pow_add x (7 * d) d, mul_pow (486000 * (d : ℝ))]
        field_simp
    _ ≤ 1 / 2 * (x ^ 4)⁻¹ + 1 / 2 * (x ^ 4)⁻¹ := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        rw [show x ^ 5 = x * x ^ 4 by ring, mul_inv, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← div_eq_mul_inv, div_le_iff₀ hx0]
        linarith
    _ = _ := by rw [x4]; ring

/-- The scales of the tests are below the scale of the cell. -/
private theorem scale_le {v k : ℤ} {Δ b : ℕ} (hΔ : 0 < Δ) (hk : 2 * (b : ℤ) + 20 ≤ k) (t : Fin (lowT Δ k)) :
    v - k + Δ ≤ lowScale (v - k) 0 Δ (t.val + 1) ∧ lowScale (v - k) 0 Δ (t.val + 1) + 2 + b ≤ v - lowS k := by
  have h := lowScale_top_le hΔ (m' := v) hk
  have h1 : ((t.val + 1 : ℕ) : ℤ) * Δ ≤ (lowT Δ k : ℤ) * Δ := by gcongr; exact t.2
  have h2 : (1 : ℤ) * Δ ≤ ((t.val + 1 : ℕ) : ℤ) * Δ := by gcongr; omega
  unfold lowScale at h ⊢
  omega

variable [NeZero d]

/-- The bad region of a cell depends on the shells of index at most `l̄` within `2 · 3^v` of its centre. -/
private theorem cellBadRegion_congr (M : ABKModel d) {ω ω' : ℤ → ShellField d} (e' : Vec d) (p : ℝ) {n : ℤ}
    (cw Cδ K2 ε₂ ε₀ δcnt h CX : ℝ) {b Δ : ℕ} {lb v k : ℤ} (hΔ : 0 < Δ) (hk : 2 * (b : ℤ) + 20 ≤ k) (hv : v ≤ lb) (hn : n + 5 ≤ v - k + Δ)
    (z : Fin d → ℤ) (ha : CutoffsAgree M lb (Metric.closedBall (latticePt v z) (2 * (3 : ℝ) ^ v)) ω ω') :
    cellBadRegion v k Δ (lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b lb) z ω =
      cellBadRegion v k Δ (lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b lb) z ω' := by
  classical
  have hs : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  have hs' : lowS k ≤ k := by unfold lowS; omega
  have key (z₀ : Fin d → ℤ) (hz₀ : latticePt (v - k) z₀ ∈ lowInteriorRegion (cube (latticePt v z) v) (v - lowS k)) :
      ω ∈ fewGood (v - k) Δ (lowT Δ k) (lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b lb) z₀ ↔
        ω' ∈ fewGood (v - k) Δ (lowT Δ k) (lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b lb) z₀ := by
    have hU := (qilowC_interior_base_cells (by omega) (by omega) z).2 z₀ hz₀ (TwoLevel.twoRem_centre_mem_cube _ _)
    have hg (t : Fin (lowT Δ k)) : ω ∈ lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b lb (lowScale (v - k) 0 Δ (t.val + 1))
          (cellOf (lowScale (v - k) 0 Δ (t.val + 1)) (latticePt (v - k) z₀)) ↔
        ω' ∈ lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b lb (lowScale (v - k) 0 Δ (t.val + 1))
          (cellOf (lowScale (v - k) 0 Δ (t.val + 1)) (latticePt (v - k) z₀)) := by
      obtain ⟨h1, h2⟩ := scale_le (v := v) hΔ hk t
      generalize lowScale (v - k) 0 Δ (t.val + 1) = l at h1 h2
      set y := cellOf l (latticePt (v - k) z₀)
      have hsub : closure (cube (latticePt l y) (l + 2 + b)) ⊆ Metric.closedBall (latticePt v z) (2 * (3 : ℝ) ^ v) := by
        rw [Dimension.cube_eq_ball]
        refine Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall' ?_)
        have h3 := mem_cube_iff_norm_sub_lt.1 (qilowB_lattice_mem_ancestor (show v - k ≤ l by omega) z₀)
        have h4 := mem_cube_iff_norm_sub_lt.1 hU
        rw [norm_sub_rev] at h3
        have h5 := norm_sub_le_norm_sub_add_norm_sub (latticePt l y) (latticePt (v - k) z₀) (latticePt v z)
        have h6 : (3 : ℝ) ^ (l + 2 + b) ≤ (3 : ℝ) ^ v := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h7 : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ v := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h8 : (0 : ℝ) < (3 : ℝ) ^ v := by positivity
        rw [dist_eq_norm]
        linarith
      have h3 := ha.mono hsub
      have h4 : CutoffsAgree M (l + 2) (closure (cube (latticePt l y) (l + 2))) ω ω' := fun r hr ↦
        (h3 r (by omega)).mono (closure_mono (TwoLevel.chainA_cube_subset _ (by omega)))
      have sym {L : ℤ} {U : Set (Vec d)} {η η' : ℤ → ShellField d} (h : CutoffsAgree M L U η η') : CutoffsAgree M L U η' η :=
        fun r hr ↦ (h r hr).symm
      exact ⟨fun ⟨a1, a2⟩ ↦ ⟨localTop_congr M (by omega) h3 a1, localBottom_congr M (by omega) h4 a2⟩,
        fun ⟨a1, a2⟩ ↦ ⟨localTop_congr M (by omega) (sym h3) a1, localBottom_congr M (by omega) (sym h4) a2⟩⟩
    simp only [fewGood, Set.mem_ofPred_eq, hg]
  unfold cellBadRegion lowBadRegion
  exact Set.iUnion_congr fun z₀ ↦ Set.iUnion_congr fun hz₀ ↦ Set.iUnion_congr_Prop (key z₀ hz₀) fun _ ↦ rfl

/-- **The lower tests of several surfaces.** If the bad cells of *Quenched intermittency* with the top `l̄` have
probability at most `3 · 9^{-T}`, the surfaces of `J` all fail the lower tests with probability at most
`(m+1)^{-4 #J}`. -/
theorem exists_measure_iInter_lowerFail_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ Δ b : ℕ, 4 ≤ Δ → ∀ᶠ m : ℕ in atTop, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (e' : Vec d) (p : ℝ) (n : ℤ) (cw Cδ K2 ε₂ ε₀ δcnt h CX : ℝ), n + 5 ≤ boxScale d m - prepDepth m + Δ →
        (∀ z, M.P.toMeasure (lowBadCellEvent (boxScale d m - prepDepth m) Δ (lowT Δ (prepDepth m)) (fun l z ↦ {ω | ∃ hnl : n ≤ l,
          LowGoodCell M ω e' p n cw Cδ K2 (ε₂ / 2) ε₀ δcnt h CX b (testCutoff d m) l hnl z}) z) ≤
            3 * (1 / 9) ^ lowT Δ (prepDepth m)) →
        ∀ (c : Vec d) (J : Finset ℕ), (∀ j ∈ J, j ≤ m) →
          M.P.toMeasure (⋂ j ∈ J, lowerFail c m j Δ (lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b (testCutoff d m))) ≤
            ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ^ J.card := by
  classical
  obtain ⟨γ₀, hγ₀, H⟩ := exists_measure_fewGood_le d hd cstar
  have hd1 : 1 ≤ d := by omega
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  refine ⟨γ₀, hγ₀, fun Δ b hΔ ↦ ?_⟩
  filter_upwards [H, eventually_numbers d hd1 Δ b hΔ] with m H ⟨hk1, hk2, hm, hnum⟩ γ M hM hγ e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX
    hn hBB c J hJ
  obtain rfl : M.gamma = γ := hM.1
  set v := boxScale d m with hv
  set lb := testCutoff d m with hlb
  set k : ℤ := ((prepDepth m : ℕ) : ℤ) with hk
  set T := lowT Δ k with hT
  set good := lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b lb with hgood
  have hvl : v ≤ lb := boxScale_le d m
  have hv0 : (0 : ℝ) < (3 : ℝ) ^ v := by positivity
  have hvl' : (3 : ℝ) ^ v ≤ (3 : ℝ) ^ lb := zpow_le_zpow_right₀ (by norm_num) hvl
  have hs : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  have hs' : lowS k ≤ k := by unfold lowS; omega
  have htop : lowScale (v - k) 0 Δ T + 2 ≤ v := by
    have := lowScale_top_le (show 0 < Δ by omega) (m' := v) hk2
    rw [hT]
    unfold lowScale at this ⊢
    omega
  -- one surface
  have hone (j : ℕ) (hj : j ≤ m) : M.P.toMeasure (lowerFail c m j Δ good) ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) := by
    obtain ⟨F, hF, hFc⟩ := exists_finset_nearCells hd1 c hj
    have hcell (z : Fin d → ℤ) (hz : z ∈ nearCells c m j) : M.P.toMeasure {ω | (1 / 3) ^ T * volume (cube (latticePt v z) v) <
        volume (cellBadRegion v k Δ good z ω)} ≤ (4 * (1 / 9) ^ T +
          ENNReal.ofReal ((m + 6000 * d * (m + 1)) * (486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2)))) / (1 / 3) ^ T := by
      obtain ⟨hfin, hbase⟩ := qilowC_interior_base_cells (L := v - k) (s := v - lowS k) (m' := v) (by omega) (by omega) z
      let cover (z₀ : Fin d → ℤ) := toMeasurable M.P.toMeasure (fewGood (v - k) Δ T good z₀)
      refine (measure_mono fun ω hω ↦ ?_).trans (qilowB_bad_region_volume M.P.toMeasure volume (v - k) hfin hbase
        (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne cover (fun _ ↦ measurableSet_toMeasurable _ _) (fun z₀ hz₀ ↦ ?_)
        (by norm_num) (by norm_num))
      · refine lt_of_lt_of_le hω (measure_mono fun x hx ↦ ?_)
        simp only [cellBadRegion, lowBadRegion, Set.mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨z₀, hz₀, hbad, hx⟩ := hx
        exact ⟨z₀, hz₀, subset_toMeasurable _ _ hbad, hx⟩
      · refine (measure_toMeasurable _).trans_le ((H M.gamma M hM hγ e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b Δ T (v - k) (by omega) htop
          c z₀ ?_ (hBB z₀)).trans (add_le_add le_rfl (measure_shellEvent_compl_le hd1 M c hm)))
        have h1 := mem_cube_iff_norm_sub_lt.1 (hbase z₀ hz₀ (TwoLevel.twoRem_centre_mem_cube _ _))
        have h2 := (abs_le.1 (mem_nearCells_iff.1 hz)).2
        have h3 := surfaceRadius_le hj
        have h4 := zpow_boxScale_le_cell hd1 m
        have h5 := norm_sub_le_norm_sub_add_norm_sub (latticePt (v - k) z₀) (latticePt v z) c
        linarith
    calc M.P.toMeasure (lowerFail c m j Δ good)
        ≤ M.P.toMeasure (⋃ z ∈ F, {ω | (1 / 3) ^ T * volume (cube (latticePt v z) v) < volume (cellBadRegion v k Δ good z ω)}) :=
          measure_mono fun ω ⟨z, hz, h⟩ ↦ Set.mem_iUnion₂.2 ⟨z, (hF z).2 hz, h⟩
      _ ≤ ∑ z ∈ F, _ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ F, _ := Finset.sum_le_sum fun z hz ↦ hcell z ((hF z).1 hz)
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine le_trans (mul_le_mul' ?_ le_rfl) hnum
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hFc
  -- all the surfaces
  let ι := J.orderIsoOfFin rfl
  let U (t : Fin J.card) : Set (Vec d) := {x | ∃ z ∈ nearCells c m (ι t).1, x ∈ Metric.closedBall (latticePt v z) (2 * (3 : ℝ) ^ v)}
  have hloc := measure_iInter_le_of_local M hM.2.2 lb U (fun s t hst x ⟨z, hz, hx⟩ y ⟨z', hz', hy⟩ ↦ ?_)
    (Cutoff.ae_lowerTailGood M) (fun t ↦ lowerFail c m (ι t).1 Δ good) fun t ω hω ω' hω' hag ⟨z, hz, hlt⟩ ↦ ?_
  · refine (measure_mono fun ω h ↦ Set.mem_iInter.2 fun t ↦ Set.mem_iInter₂.1 h _ (ι t).2).trans (hloc.trans ?_)
    refine (Finset.prod_le_prod fun t _ ↦ hone _ (hJ _ (ι t).2)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hij : (ι s).1 ≠ (ι t).1 := fun h ↦ hst (ι.injective (Subtype.ext h))
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
    have h1 := le_norm_sub_of_nearCells hd1 hij hz hz' hx hy
    have h2 : Real.sqrt d ≤ d := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    have h3 : (0 : ℝ) < (3 : ℝ) ^ lb := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3.le
    have h5 := mul_le_mul_of_nonneg_right hd1' h3.le
    have h6 : ‖x - y‖ ≤ Book.Ch02.vecNorm (x - y) := norm_le_vecNorm (x - y)
    linarith
  · refine ⟨z, hz, hlt.trans_eq ?_⟩
    rw [cellBadRegion_congr M e' p cw Cδ K2 ε₂ ε₀ δcnt h CX (by omega) hk2 hvl hn z
      (cutoffsAgree_of_shells M hω hω' fun r hr x hx ↦ hag r hr x ⟨z, hz, hx⟩)]

end ScalarMultifractal.Levels.OneParent
