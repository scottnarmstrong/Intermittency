module

public import QuenchedIntermittency.Moments.Window.Spatial.WindowMoment
public import IntermittentField.Frozen.Defs.chainOscillation
public import AnomalousScaling.Prelim.Pullback.Measurable
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Ext.Tree.PressureRange
import QuenchedIntermittency.Moments.Scales.Near.Geometry
import QuenchedIntermittency.Moments.Second.PairGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Dissipation.Moments.Osc.Averages
import IntermittentField.Exponents.Quenched.Cells
import QuenchedIntermittency.Moments.Second.PairSum
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Variance.Main.Cells
import Mathlib.Tactic.FinCases
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Peclet.Upper.Unit
import Mathlib.Data.Fin.VecNotation
import QuenchedIntermittency.Moments.Window.Spatial.Cells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Frozen.chainOscillation_moment_growing_le
import IntermittentField.Ceiling.Basic.HeightBounds
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import Mathlib.Tactic.Linarith

import QuenchedIntermittency.Ext.Window.OrderRestriction

/-! # Pair moments on a band of fine-cell distances -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField LagrangianIntermittency
open Algsuperdiff.Section4.Support (normalizedL2On_nonneg)
open scoped ENNReal

namespace QuenchedIntermittency

open Classical in
/-- In a symmetric class of separated windows, the normalized pair moment is
controlled by the maximal number of partners and the full-cube oscillation moment. -/
theorem qisecond_class_moment_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    (p < 2 → ∀ (j : Fin d) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n (Pi.single j 1) (Pi.single j 1) p κ r 2 b) →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l) (hm : l + jd + 7 ≤ m), ∀ ξ : Vec d, vecNorm ξ = 1 →
    let I := cellIndex d (l - 2) (m - 2)
    letI : Fintype I := (finite_cellIndex ..).fintype
    let w : I → Window d := fun a ↦ ⟨1, latticePt (l - 2) a.1, l, ⟨a.1, rfl⟩⟩
    let hI (a : I) : cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m := by
      change cube (latticePt (l - 2) a.1) (l - 2) ⊆ cube 0 m
      simpa only [zero_add, latticePt] using ((cube_cellPartition (show l - 2 ≤ m - 2 by omega) (0 : Vec d)).2.1 a.1 a.2).trans
        (compare_cube_mono _ (show m - 2 ≤ m by omega))
    ∀ (R : I → I → Prop) (N : ℕ),
      (∀ a b, R a b → R b a) →
      (∀ a b, R a b → (3 : ℝ) ^ (l + jd + 5) < ‖(w a).centre - (w b).centre‖) →
      (∀ a, (Finset.univ.filter (R a)).card ≤ N) →
      (Fintype.card I : ℝ≥0∞)⁻¹ ^ 2 *
        (∑ a, ∑ b, if R a b then (∫⁻ ω,
          Moments.windowCellAvg M n m p (w a) hn (hI a) ξ ω *
          Moments.windowCellAvg M n m p (w b) hn (hI b) ξ ω ∂M.P.toMeasure) else 0) ≤
      ENNReal.ofReal (C ^ p) * structureFn M e p l n hn ^ 2 *
        (2 * N * (Fintype.card I : ℝ≥0∞)⁻¹) *
        (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          chainOscillation M m ξ n y (l + jd + 5) ω ^ (20 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  obtain ⟨D, -, H⟩ := Moments.qiwinB2_multi_of_growth d hd hcstar hκ hjd
  obtain ⟨C, hC, c₀, hc₀, H⟩ := H D le_rfl
  let K : ℝ := (3 : ℝ) ^ (1 + (d : ℝ) / 2)
  have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨C * K ^ 2, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hK), c₀, hc₀, fun c hc Cmol hCmol ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc Cmol hCmol
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot n hmol hGrowth e he m l hn hm ξ hξ I w hI R N hSym hsep hN
  let J := cellIndex d n (l - 2)
  let L := cellIndex d n (m - 2)
  let : Fintype I := (finite_cellIndex ..).fintype
  let : Fintype J := (finite_cellIndex ..).fintype
  let : Fintype L := (finite_cellIndex ..).fintype
  let : Nonempty I := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let : Nonempty L := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let : Nonempty J := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let t : I × J ≃ L := crvar2Equiv (by omega) (by omega)
  let r : ℝ := 20 / 7 * p
  have hr₀ : 0 ≤ r := by dsimp [r]; linarith [hr.2.2.1]
  choose x hx using fun a : I ↦ quenched_round (w a).centre l
  have hcube (a : I) := Moments.qiscaleB_window_cubes (by omega : l + jd + 6 ≤ m)
    (ivcells_mem_cellIndex.mp a.2) (hx a)
  let G (y : L) (ω : ℤ → ShellField d) := chainOscillation M m ξ n y.1 (l + jd + 5) ω
  let Q (a : I) := ∫⁻ ω, Moments.cubeOscAvg M (l + jd) m (latticePt l (x a)) ξ (subset_closure.trans (hcube a).1) ω ^ r ∂M.P.toMeasure
  let B (a : I) (ω : ℤ → ShellField d) := cellAvg J fun b ↦ G (t (a, b)) ω ^ r
  have hG (y : L) : Measurable (fun ω ↦ G y ω ^ r) :=
    (limomA_measurable_chainOscillation M m ξ (by omega) y.2).pow_const _
  have hG₀ (y : L) (ω : ℤ → ShellField d) : 0 ≤ G y ω :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  have hpoint (a b : I) (hab : R a b) :
      (∫⁻ ω, Moments.windowCellAvg M n m p (w a) hn (hI a) ξ ω *
        Moments.windowCellAvg M n m p (w b) hn (hI b) ξ ω ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p) * structureFn M e p l n hn ^ 2 *
          (Q a ^ (7 / 10 : ℝ) + Q b ^ (7 / 10 : ℝ)) := by
    let u : Fin 2 → I := ![a, b]
    have hu : Pairwise (fun i j ↦ (3 : ℝ) ^ (l + jd + 5) < ‖(w (u i)).centre - (w (u j)).centre‖) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hsep a b hab
      · exact hsep b a (hSym a b hab)
      · exact (hij rfl).elim
    have H' := H hr M hM hrot hM.2.2 n hmol hGrowth e he m l hn (by omega) 2 (by decide)
      le_rfl (fun i ↦ w (u i)) (fun i ↦ latticePt l (x (u i))) (fun _ ↦ ⟨rfl, rfl⟩)
      (fun i ↦ hx (u i)) hu (fun i ↦ (hcube (u i)).1) ξ hξ
    simpa only [Fin.prod_univ_two, Fin.sum_univ_two, Q, r, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Nat.cast_ofNat, show (10 / 7 : ℝ) * (2 * p) = 20 / 7 * p by ring] using H'
  have hInt (a : I) : Q a ≤ ENNReal.ofReal (K ^ r) * ∫⁻ ω, ENNReal.ofReal (B a ω) ∂M.P.toMeasure := by
    have hterm (b : J) : Q a ≤ ENNReal.ofReal (K ^ r) *
        ∫⁻ ω, ENNReal.ofReal (G (t (a, b)) ω ^ r) ∂M.P.toMeasure := by
      have hy : latticePt n (t (a, b)).1 ∈ cube (w a).centre (l - 2) := by
        exact mem_cube_iff_norm_sub_lt.mpr (qisecond_fine_dist (by omega) (by omega) a b)
      have hh := (hcube a).2 _ hy
      rw [← lintegral_const_mul _ (hG (t (a, b))).ennreal_ofReal]
      refine lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow
        (Moments.qiscaleB_osc_le M _ ξ _ hh.1 hh.2 ω) hr₀).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀, ← ENNReal.ofReal_rpow_of_nonneg hK₀ hr₀,
        ← ENNReal.ofReal_rpow_of_nonneg (hG₀ (t (a, b)) ω) hr₀]
    let v : ℝ≥0∞ := (Fintype.card J : ℝ≥0∞)⁻¹
    have hv : ENNReal.ofReal ((Nat.card J : ℝ)⁻¹) = v := by
      rw [Nat.card_eq_fintype_card, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
    rw [show (∫⁻ ω, ENNReal.ofReal (B a ω) ∂M.P.toMeasure) = _ from
      osc_lintegral_cellAvg _ J _ (fun b ↦ hG (t (a, b))) (fun b ω ↦ Real.rpow_nonneg (hG₀ (t (a, b)) ω) r), hv]
    calc
      Q a = v * ∑ _b : J, Q a := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Finset.card_univ,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
      _ ≤ _ := by
        rw [mul_left_comm (ENNReal.ofReal (K ^ r)), Finset.mul_sum (a := ENNReal.ofReal (K ^ r))]
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun b _ ↦ hterm b)
  have hB (a : I) : Measurable (fun ω ↦ ENNReal.ofReal (B a ω)) := by
    simp only [B, crvar2_cellAvg_eq]
    exact (measurable_const.mul (Finset.measurable_sum _ fun b _ ↦ hG (t (a, b)))).ennreal_ofReal
  let Z := ∫⁻ ω, ENNReal.ofReal (cellAvg L fun y ↦ G y ω ^ r) ∂M.P.toMeasure
  have hmean : (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a, Q a ≤ ENNReal.ofReal (K ^ r) * Z := by
    have havg (ω : ℤ → ShellField d) :
        ENNReal.ofReal (cellAvg L (fun y ↦ G y ω ^ r)) =
          (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a, ENNReal.ofReal (B a ω) := by
      rw [show cellAvg L (fun y ↦ G y ω ^ r) = cellAvg I (fun a ↦ B a ω) from
        crvar2_cellAvg_group (show n ≤ l - 2 by omega) (show l - 2 ≤ m - 2 by omega) _]
      exact lipeu_ofReal_cellAvg (fun a ↦
        div_nonneg (finsum_nonneg fun b ↦ Real.rpow_nonneg (hG₀ (t (a, b)) ω) r) (Nat.cast_nonneg _))
    simp only [Z, havg]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun a _ ↦ hB a),
      lintegral_finsetSum _ (fun a _ ↦ hB a), mul_left_comm (ENNReal.ofReal (K ^ r)), Finset.mul_sum (a := ENNReal.ofReal (K ^ r))]
    exact mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ hInt a)
  have hg := ENNReal.rpow_le_rpow hmean (by norm_num : (0 : ℝ) ≤ 7 / 10)
  rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (K ^ r)) Z (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.rpow_mul hK₀, show r * (7 / 10 : ℝ) = 2 * p by dsimp [r]; ring,
    Real.rpow_mul hK₀, Real.rpow_ofNat] at hg
  refine (qisecond_weighted_class_le R (fun {_ _} h ↦ hSym _ _ h) hN Q _ _ hpoint).trans
    ((mul_le_mul' le_rfl hg).trans_eq ?_)
  calc
    _ = (ENNReal.ofReal (C ^ p) * ENNReal.ofReal ((K ^ 2) ^ p)) * structureFn M e p l n hn ^ 2 *
        (2 * N * (Fintype.card I : ℝ≥0∞)⁻¹) * Z ^ (7 / 10 : ℝ) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hC) _),
        ← Real.mul_rpow (zero_le_one.trans hC) (sq_nonneg K)]

open Classical in
/-- In a symmetric class of separated windows, the normalized pair moment is
controlled by the maximal number of partners and the full-cube oscillation moment. -/
theorem qisecond_class_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l) (hm : l + jd + 7 ≤ m), ∀ ξ : Vec d, vecNorm ξ = 1 →
    let I := cellIndex d (l - 2) (m - 2)
    letI : Fintype I := (finite_cellIndex ..).fintype
    let w : I → Window d := fun a ↦ ⟨1, latticePt (l - 2) a.1, l, ⟨a.1, rfl⟩⟩
    let hI (a : I) : cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m := by
      change cube (latticePt (l - 2) a.1) (l - 2) ⊆ cube 0 m
      simpa only [zero_add, latticePt] using ((cube_cellPartition (show l - 2 ≤ m - 2 by omega) (0 : Vec d)).2.1 a.1 a.2).trans
        (compare_cube_mono _ (show m - 2 ≤ m by omega))
    ∀ (R : I → I → Prop) (N : ℕ),
      (∀ a b, R a b → R b a) →
      (∀ a b, R a b → (3 : ℝ) ^ (l + jd + 5) < ‖(w a).centre - (w b).centre‖) →
      (∀ a, (Finset.univ.filter (R a)).card ≤ N) →
      (Fintype.card I : ℝ≥0∞)⁻¹ ^ 2 *
        (∑ a, ∑ b, if R a b then (∫⁻ ω,
          Moments.windowCellAvg M n m p (w a) hn (hI a) ξ ω *
          Moments.windowCellAvg M n m p (w b) hn (hI b) ξ ω ∂M.P.toMeasure) else 0) ≤
      ENNReal.ofReal (C ^ p) * structureFn M e p l n hn ^ 2 *
        (2 * N * (Fintype.card I : ℝ≥0∞)⁻¹) *
        (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          chainOscillation M m ξ n y (l + jd + 5) ω ^ (20 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  refine qwindow_restrict_window_order (qisecond_class_moment_of_growth d hd hcstar hκ hjd) ?_
  intro _ _ _ _ hp G M hM hrot n hmol
  exact G M hM hrot n hmol (fun h ↦ (not_lt_of_ge hp h).elim)

/-- The nonnegative directional cell moment is a.e. measurable at every cell
of the inner partition. -/
theorem qisecond_cell_measurable {d : ℕ} [NeZero d] (M : ABKModel d) {m n : ℤ}
    (hn : n + 2 ≤ m) (p : ℝ) (ξ : Vec d) (y : cellIndex d n (m - 2)) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal
      (vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω) ξ) ^ p))
      M.P.toMeasure := by
  have hs := (cube_cellPartition (show n ≤ m - 2 by omega) (0 : Vec d)).2.1 y.1 y.2
  rw [zero_add] at hs
  exact ((liratio_aemeasurable_cubeMatrix_norm M m n _ ξ
    (hs.trans (compare_cube_mono _ (by omega)))).pow_const p).ennreal_ofReal

open Classical in
/-- The fine-cell pairs in a distance band fit in separated window pairs
with bounded multiplicity, so the class estimate applies to the whole band. -/
theorem qisecond_band_moment_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    (p < 2 → ∀ (j : Fin d) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n (Pi.single j 1) (Pi.single j 1) p κ r 2 b) →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l + jd + 7 ≤ m → ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ h : ℕ, jd + 11 ≤ h →
    let L := cellIndex d n (m - 2)
    letI : Fintype L := (finite_cellIndex ..).fintype
    let F (a : L) (ω : ℤ → ShellField d) :=
      ENNReal.ofReal (vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n a.1) n) ω) ξ) ^ p)
    let R (a b : L) :=
      (3 : ℝ) ^ (l + jd + 7) < ‖latticePt n a.1 - latticePt n b.1‖ ∧
        ‖latticePt n a.1 - latticePt n b.1‖ ≤ (3 : ℝ) ^ (l + h + jd + 7)
    let cardI := 3 ^ (d * (m - l).toNat)
    (Fintype.card L : ℝ≥0∞)⁻¹ ^ 2 *
        (∑ a, ∑ b, if R a b then (∫⁻ ω, F a ω * F b ω ∂M.P.toMeasure) else 0) ≤
      ENNReal.ofReal (C ^ p) * structureFn M e p l n hn ^ 2 *
        (2 * (min cardI (3 ^ (d * (2 * h))) : ℕ) * (cardI : ℝ≥0∞)⁻¹) *
        (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          chainOscillation M m ξ n y (l + jd + 5) ω ^ (20 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  obtain ⟨C, hC, c₀, hc₀, H⟩ := qisecond_class_moment_of_growth d hd hcstar hκ hjd
  refine ⟨C, hC, c₀, hc₀, fun c hc Cmol hCmol ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc Cmol hCmol
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot n hmol hGrowth e he m l hn hm ξ hξ h hh L F R cardI
  classical
  let I := cellIndex d (l - 2) (m - 2)
  let J := cellIndex d n (l - 2)
  let : Fintype L := (finite_cellIndex ..).fintype
  let : Fintype I := (finite_cellIndex ..).fintype
  let : Fintype J := (finite_cellIndex ..).fintype
  let : Nonempty I := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let : Nonempty L := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let : Nonempty J := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let hnl : n ≤ l - 2 := by omega
  let hlm : l - 2 ≤ m - 2 := by omega
  let t : I × J ≃ L := crvar2Equiv hnl hlm
  let w (a : I) : Window d := ⟨1, latticePt (l - 2) a.1, l, ⟨a.1, rfl⟩⟩
  have hI (a : I) : cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m := by
    change cube (latticePt (l - 2) a.1) (l - 2) ⊆ cube 0 m
    simpa only [zero_add, latticePt] using ((cube_cellPartition hlm (0 : Vec d)).2.1 a.1 a.2).trans
      (compare_cube_mono _ (show m - 2 ≤ m by omega))
  let W (a b : I) :=
    (3 : ℝ) ^ (l + jd + 5) < ‖(w a).centre - (w b).centre‖ ∧
      ‖(w a).centre - (w b).centre‖ < (3 : ℝ) ^ (l - 2 + ((2 * h : ℕ) : ℤ)) / 2
  let : DecidableRel W := fun _ _ ↦ Classical.propDecidable _
  have hcard : Fintype.card I = cardI := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow hlm]
    dsimp [cardI]
    congr 2
    omega
  have hdegree (a : I) : (Finset.univ.filter (W a)).card ≤ min cardI (3 ^ (d * (2 * h))) := by
    refine le_min ?_ ?_
    · rw [← hcard, ← Finset.card_univ]
      exact Finset.card_filter_le _ _
    · refine (Finset.card_le_card ?_).trans (qisecond_lattice_degree (S := I) (l - 2) (2 * h) a.1)
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩
  have hcov (a b : L) (hab : R a b) : W (t.symm a).1 (t.symm b).1 := by
    let u := (w (t.symm a).1).centre
    let v := (w (t.symm b).1).centre
    let x := latticePt n a.1
    let y := latticePt n b.1
    have hx : ‖x - u‖ < (3 : ℝ) ^ (l - 2) / 2 := by
      have H' := qisecond_fine_dist hnl hlm (t.symm a).1 (t.symm a).2
      change ‖latticePt n (t (t.symm a)).1 - _‖ < _ at H'
      rwa [Equiv.apply_symm_apply] at H'
    have hy : ‖y - v‖ < (3 : ℝ) ^ (l - 2) / 2 := by
      have H' := qisecond_fine_dist hnl hlm (t.symm b).1 (t.symm b).2
      change ‖latticePt n (t (t.symm b)).1 - _‖ < _ at H'
      rwa [Equiv.apply_symm_apply] at H'
    have hdist : |‖x - y‖ - ‖u - v‖| ≤ ‖x - u‖ + ‖y - v‖ := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using dist_dist_dist_le x y u v
    obtain ⟨hlow, hhigh⟩ := abs_le.mp hdist
    have hLo : (3 : ℝ) ^ (l - 2) ≤ 3 ^ (l + jd + 5) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hLo' : (3 : ℝ) ^ (l + jd + 7) = 3 ^ (l + jd + 5) * 9 := by
      rw [show l + (jd : ℤ) + 7 = l + jd + 5 + 2 by omega, zpow_add₀ (by norm_num)]
      norm_num
    have hHi : (3 : ℝ) ^ (l + h + jd + 7) ≤ 3 ^ (l - 2 + ((2 * h : ℕ) : ℤ) - 2) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hHi' : (3 : ℝ) ^ (l - 2 + ((2 * h : ℕ) : ℤ)) =
        3 ^ (l - 2 + ((2 * h : ℕ) : ℤ) - 2) * 9 := by
      conv_lhs => rw [show l - 2 + ((2 * h : ℕ) : ℤ) = l - 2 + ((2 * h : ℕ) : ℤ) - 2 + 2 by omega]
      rw [zpow_add₀ (by norm_num)]
      norm_num
    have hHi₀ : (3 : ℝ) ^ (l - 2) ≤ 3 ^ (l - 2 + ((2 * h : ℕ) : ℤ) - 2) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hlo := hab.1
    have hhi := hab.2
    change (3 : ℝ) ^ _ < ‖x - y‖ at hlo
    change ‖x - y‖ ≤ (3 : ℝ) ^ _ at hhi
    change (3 : ℝ) ^ _ < ‖u - v‖ ∧ ‖u - v‖ < (3 : ℝ) ^ _ / 2
    exact ⟨by linarith only [hx, hy, hhigh, hlo, hLo, hLo', zpow_pos (by norm_num : (0 : ℝ) < 3) (l + jd + 5)],
      by linarith only [hx, hy, hlow, hhi, hHi, hHi', hHi₀,
        zpow_pos (by norm_num : (0 : ℝ) < 3) (l - 2 + ((2 * h : ℕ) : ℤ) - 2)]⟩
  have hA (a : I) (ω : ℤ → ShellField d) :
      Moments.windowCellAvg M n m p (w a) hn (hI a) ξ ω =
        (Fintype.card J : ℝ≥0∞)⁻¹ * ∑ b, F (t (a, b)) ω := by
    let z := (3 : ℤ) ^ (l - 2 - n).toNat • a.1
    let f (y : Fin d → ℤ) := vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ p
    have hz : latticePt n z = (w a).centre := crvar2_latticePt_smul hnl a.1
    unfold Moments.windowCellAvg
    change ENNReal.ofReal (cellAvg _ (fun y ↦ f y.1)) = _
    rw [Moments.qiwinB2_cellAvg_eq (w a) hz f, ← Nat.card_coe_set_eq, ← finsum_set_coe_eq_finsum_mem]
    change ENNReal.ofReal (cellAvg J (fun b ↦ f (b.1 + z))) = _
    rw [lipeu_ofReal_cellAvg (fun b ↦ Real.rpow_nonneg (vecNorm_nonneg _) p)]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ by
      change ENNReal.ofReal (f (b.1 + z)) = ENNReal.ofReal (f (t (a, b)).1)
      rw [crvar2Equiv_val hnl hlm, crvar2Fine, add_comm b.1]
  have hF (a : L) : AEMeasurable (F a) M.P.toMeasure := qisecond_cell_measurable M (by omega) p ξ a
  let B (a : I) := Moments.windowCellAvg M n m p (w a) hn (hI a) ξ
  have hB (a : I) : AEMeasurable (B a) M.P.toMeasure := by
    rw [show B a = _ from funext (hA a)]
    exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun b _ ↦ hF (t (a, b)))
  have hSym (a b : I) (hab : W a b) : W b a := by
    simpa only [W, norm_sub_rev (w b).centre (w a).centre] using hab
  have hcMoment := H hr M hM hrot n hmol hGrowth e he m l hn hm ξ hξ W _ hSym (fun _ _ hb ↦ hb.1) hdegree
  rw [hcard] at hcMoment
  refine le_trans ?_ hcMoment
  rw [← qisecond_lintegral_pairs R F hF, ← qisecond_lintegral_pairs W B hB]
  have hfinite (T : Type) [Fintype T] [Nonempty T] : (Fintype.card T : ℝ≥0∞)⁻¹ ^ 2 ≠ ∞ := by
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [← hcard, ← lintegral_const_mul' _ _ (hfinite L), ← lintegral_const_mul' _ _ (hfinite I)]
  exact lintegral_mono fun ω ↦ by
    simp only [B, hA]
    exact qisecond_reindex t R W hcov (fun a ↦ F a ω)

open Classical in
/-- The fine-cell pairs in a distance band fit in separated window pairs
with bounded multiplicity, so the class estimate applies to the whole band. -/
theorem qisecond_band_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l + jd + 7 ≤ m → ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ h : ℕ, jd + 11 ≤ h →
    let L := cellIndex d n (m - 2)
    letI : Fintype L := (finite_cellIndex ..).fintype
    let F (a : L) (ω : ℤ → ShellField d) :=
      ENNReal.ofReal (vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n a.1) n) ω) ξ) ^ p)
    let R (a b : L) :=
      (3 : ℝ) ^ (l + jd + 7) < ‖latticePt n a.1 - latticePt n b.1‖ ∧
        ‖latticePt n a.1 - latticePt n b.1‖ ≤ (3 : ℝ) ^ (l + h + jd + 7)
    let cardI := 3 ^ (d * (m - l).toNat)
    (Fintype.card L : ℝ≥0∞)⁻¹ ^ 2 *
        (∑ a, ∑ b, if R a b then (∫⁻ ω, F a ω * F b ω ∂M.P.toMeasure) else 0) ≤
      ENNReal.ofReal (C ^ p) * structureFn M e p l n hn ^ 2 *
        (2 * (min cardI (3 ^ (d * (2 * h))) : ℕ) * (cardI : ℝ≥0∞)⁻¹) *
        (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          chainOscillation M m ξ n y (l + jd + 5) ω ^ (20 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  refine qwindow_restrict_window_order (qisecond_band_moment_of_growth d hd hcstar hκ hjd) ?_
  intro _ _ _ _ hp G M hM hrot n hmol
  exact G M hM hrot n hmol (fun h ↦ (not_lt_of_ge hp h).elim)

/-- At order `20p/7`, the oscillation term in the two-window estimate grows
at most exponentially in `p² γ (m-j+2)`. -/
theorem qisecond_osc_growth_of_one_le (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∃ c γ₀ D A H₀ : ℝ,
      0 < c ∧ c ≤ 1 ∧ 0 < γ₀ ∧ 1 ≤ D ∧ 0 < A ∧ 1 ≤ H₀ ∧
    ∀ R ≥ (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → H₀ * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ n m j : ℤ, n + 3 ≤ j → j ≤ m - kb - 3 →
    molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y j ω ^ (20 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) ≤
      ENNReal.ofReal (D ^ p * Real.exp (A * p ^ 2 * γ * ((m : ℝ) - j + 2))) := by
  obtain ⟨kb, hkb, H⟩ := chainOscillation_moment_growing_le d hd
  obtain ⟨cx, γ₀, C, H₀, hcx, hcx', hγ₀, hC, hH₀, H⟩ := H cstar hcstar κ hκ
  let c := 7 / 20 * cx
  let A := 2 * (1 + C) * Real.log 3
  have hc : 0 < c := by dsimp [c]; positivity
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨kb, hkb, c, γ₀, C ^ 2, A, H₀, hc, by dsimp [c]; linarith,
    hγ₀, one_le_pow₀ hC, by dsimp [A]; positivity, hH₀, ?_⟩
  intro R hR γ hγ hγmax hbig M hM hrot ξ hξ n m j hnj hjm hmol p hp hpmax
  let h : ℝ := blockLength κ γ
  let r : ℝ := 20 / 7 * p
  let B := height M.nu γ cstar m (j - 2)
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hr₀ : 0 < r := by linarith
  have hrmax : r ≤ cx * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    calc
      r ≤ 20 / 7 * (c * (γ * h) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hpmax (by norm_num)
      _ = _ := by dsimp [c]; ring
  have hh : 1 + R ≤ h := (le_mul_of_one_le_left (by linarith) hH₀).trans hbig
  have hh₀ : 0 < h := by linarith
  have hB : 0 ≤ B := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hBmax : B ≤ γ * ((m : ℝ) - j + 2) * Real.log 3 := by
    simpa only [Int.cast_sub, Int.cast_ofNat, sub_sub_eq_add_sub, add_sub_right_comm] using
      height_le_mul_sub M.nu hγ hcstar.1 (show j - 2 + 2 ≤ m by omega)
  have hErr : heightError R B ≤ h * B :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hh hB)
  have hSum : B + C / h * heightError R B ≤ (1 + C) * B := by
    calc
      _ ≤ B + C / h * (h * B) := by gcongr
      _ = _ := by field_simp
  have hA₀ : 0 ≤ growthExponent d r := by unfold growthExponent; positivity
  have hExp : (7 / 10 : ℝ) * growthExponent d r * (B + C / h * heightError R B) ≤
      A * p ^ 2 * γ * ((m : ℝ) - j + 2) := by
    have hexp : (7 / 10 : ℝ) * growthExponent d r ≤ 2 * p ^ 2 :=
      (mul_le_mul_of_nonneg_left (PathMoments.ljmpar_growthExponent_le d hr) (by norm_num)).trans
        (by dsimp [r]; nlinarith only [sq_nonneg p])
    have hsum' := hSum.trans (mul_le_mul_of_nonneg_left hBmax (by positivity : 0 ≤ 1 + C))
    calc
      _ ≤ (2 * p ^ 2) * ((1 + C) * (γ * ((m : ℝ) - j + 2) * Real.log 3)) := by
        exact (mul_le_mul_of_nonneg_left hsum' (by positivity)).trans
          (mul_le_mul_of_nonneg_right hexp (mul_nonneg (by positivity) (hB.trans hBmax)))
      _ = _ := by dsimp [A]; ring
  have hosc := (H R hR γ hγ hγmax hbig M hM hrot ξ hξ n m (by omega)
    hmol j hnj hjm r hr hrmax).2
  have hp' := ENNReal.rpow_le_rpow hosc (show 0 ≤ 7 / 10 * r by positivity)
  rw [← ENNReal.rpow_mul, show 1 / r * (7 / 10 * r) = 7 / 10 by field_simp,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.mul_rpow hC₀ (by positivity),
    ← Real.exp_mul, show (growthExponent d r / r * (B + C / h * heightError R B)) *
        (7 / 10 * r) = 7 / 10 * growthExponent d r * (B + C / h * heightError R B) by field_simp,
    show (7 / 10 : ℝ) * r = (2 : ℝ) * p by dsimp [r]; ring,
    Real.rpow_mul hC₀, Real.rpow_ofNat] at hp'
  exact hp'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hExp) (by positivity)))

/-- At order `20p/7`, the oscillation term in the two-window estimate grows
at most exponentially in `p² γ (m-j+2)`. -/
theorem qisecond_osc_growth (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∃ c γ₀ D A H₀ : ℝ,
      0 < c ∧ c ≤ 1 ∧ 0 < γ₀ ∧ 1 ≤ D ∧ 0 < A ∧ 1 ≤ H₀ ∧
    ∀ R ≥ (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → H₀ * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ n m j : ℤ, n + 3 ≤ j → j ≤ m - kb - 3 →
    molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y j ω ^ (20 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) ≤
      ENNReal.ofReal (D ^ p * Real.exp (A * p ^ 2 * γ * ((m : ℝ) - j + 2))) := by
  obtain ⟨kb, hkb, c, γ₀, D, A, H₀, hc, hc', hγ₀, hD, hA, hH₀, H⟩ :=
    qisecond_osc_growth_of_one_le d hd hcstar hκ
  exact ⟨kb, hkb, c, γ₀, D, A, H₀, hc, hc', hγ₀, hD, hA, hH₀,
    fun R hR γ hγ hγmax hbig M hM hrot ξ hξ n m j hnj hjm hmol p hp ↦
      H R hR γ hγ hγmax hbig M hM hrot ξ hξ n m j hnj hjm hmol p (one_le_two.trans hp)⟩

end QuenchedIntermittency
