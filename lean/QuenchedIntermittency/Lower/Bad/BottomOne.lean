module

public import QuenchedIntermittency.Lower.Cells.Good
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Block.Decoupling.Reindex
import QuenchedIntermittency.Window.Lower.Main.Main
public import QuenchedIntermittency.Window.Lower.Net.Points
import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Prelim.Shared.Subdivision
import IntermittentField.Inviscid.Cells.Structure
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Genealogy.Descent.Stationary
import IntermittentField.Exponents.Quenched.Cells

/-! # The unweakened bottom test

The centered estimate of Proposition 6.3 applies at every lattice translate
of the cell and its excluded subcell (`sections/05-lower.tex:32`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem qilowB_far_translate {l : ℤ} (zQ uJ : Fin d → ℤ) (y : Vec d) :
    latticePt l zQ + y ∈ lowFarRegion l zQ (uJ + IntermittentField.dcScale (l - 5) l zQ) ↔
      y ∈ lowFarRegion l 0 uJ := by
  let a := IntermittentField.dcScale (l - 5) l zQ
  have hzero : latticePt l (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  have hgeom (x v : Vec d) (r : ℤ) :
      latticePt l zQ + v ∈ cube (latticePt l zQ + x) r ↔ v ∈ cube x r := by
    simp only [rootNear_mem_cube_iff, Pi.add_apply, add_sub_add_left_eq_sub]
  have hindex (u : Fin d → ℤ) :
      u + a ∈ lowFarIndex l zQ (uJ + a) ↔ u ∈ lowFarIndex l 0 uJ := by
    unfold lowFarIndex
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_sub_add_right_eq_sub,
      a, latticePt_add_lowShift (show l - 5 ≤ l by omega), hzero]
    simpa only [add_zero] using and_congr_left (c := ∃ i, 46 ≤ |u i - uJ i|)
      (fun _ ↦ hgeom 0 (latticePt (l - 5) u) l)
  simp only [lowFarRegion, Set.mem_iUnion]
  constructor
  · rintro ⟨u, hu, hy⟩
    let j := u - a
    have hj : j + a = u := sub_add_cancel _ _
    refine ⟨j, (hindex j).1 (hj ▸ hu), (hgeom _ _ _).1 ?_⟩
    rwa [← latticePt_add_lowShift (show l - 5 ≤ l by omega), show j + IntermittentField.dcScale (l - 5) l zQ = u from hj]
  · rintro ⟨u, hu, hy⟩
    refine ⟨u + a, (hindex u).2 hu, ?_⟩
    rw [show u + a = u + IntermittentField.dcScale (l - 5) l zQ from rfl,
      latticePt_add_lowShift (show l - 5 ≤ l by omega)]
    exact (hgeom _ _ _).2 hy

private theorem qilowB_far_subset (l : ℤ) (uJ : Fin d → ℤ) :
    lowFarRegion l 0 uJ ⊆ cube (0 : Vec d) l := by
  have hzero : latticePt l (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  intro y hy
  obtain ⟨u, hu, hyu⟩ := Set.mem_iUnion₂.1 hy
  simpa only [hzero] using qiwinlowA_farCube_subset hu hyu

/-- The bottom test has the same failure probability after a lattice translation. -/
theorem qilowB_bottom_one_translate (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (e' : Vec d) {p : ℝ} (hp : 0 ≤ p) {n l : ℤ} (hnl : n ≤ l) (cw : ℝ)
    (zQ uJ : Fin d → ℤ) :
    M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cw l hnl zQ (uJ + IntermittentField.dcScale (l - 5) l zQ)} =
      M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cw l hnl 0 uJ} := by
  classical
  let a := IntermittentField.dcScale n l zQ
  let x := latticePt l zQ
  let I := {z : Fin d → ℤ | latticePt n z ∈ lowFarRegion l 0 uJ}
  let J := {z : Fin d → ℤ | latticePt n z ∈
    lowFarRegion l zQ (uJ + IntermittentField.dcScale (l - 5) l zQ)}
  have himage : J = (fun z ↦ z + a) '' I := by
    ext z
    constructor
    · intro hz
      refine ⟨z - a, ?_, sub_add_cancel _ _⟩
      apply (qilowB_far_translate zQ uJ _).1
      rwa [← latticePt_add_lowShift hnl, show (z - a) + IntermittentField.dcScale n l zQ = z from sub_add_cancel ..]
    · rintro ⟨j, hj, rfl⟩
      change latticePt n (j + IntermittentField.dcScale n l zQ) ∈ lowFarRegion l zQ (uJ + IntermittentField.dcScale (l - 5) l zQ)
      rw [latticePt_add_lowShift hnl]
      exact (qilowB_far_translate zQ uJ _).2 hj
  have hI : I.Finite := (Weighted.finite_cellIndex_window hnl).subset fun z hz ↦
    ivcells_mem_cellIndex.2 (qilowB_far_subset l uJ hz)
  have hJ : J.Finite := himage ▸ hI.image _
  have hinj : Function.Injective (fun z : Fin d → ℤ ↦ z + a) :=
    fun _ _ h ↦ add_right_cancel h
  have hsum (f : (Fin d → ℤ) → ℝ) :
      cellAvg J (fun j ↦ f j) = cellAvg I (fun i ↦ f (i + a)) := by
    have hfin : hJ.toFinset = hI.toFinset.image (fun i ↦ i + a) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Finset.mem_image]
      rw [himage]
      rfl
    have hcard : J.ncard = I.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hJ, Set.ncard_eq_toFinset_card _ hI, hfin,
        Finset.card_image_of_injective _ hinj]
    rw [quenched_cellAvg_eq hJ f, quenched_cellAvg_eq hI (fun i ↦ f (i + a)), hcard, hfin,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  let c (i : I) : CubePair d := ⟨((0, l + 2), (latticePt n i, n)), by
    have hsub := cube_add_cell_subset (0 : Vec d) hnl
      (ivcells_mem_cellIndex.2 (qilowB_far_subset l uJ i.2))
    simpa only [zero_add, latticePt] using hsub.trans (TwoLevel.chainA_cube_subset _ (by omega))⟩
  let L : ℝ≥0∞ := ENNReal.ofReal (cw ^ p) * structureFn M e' p (l + 2) n (by omega)
  have := hI.to_subtype
  let F (A : I → Mat d) (ζ : Vec d) :=
    ENNReal.ofReal (cellAvg I fun i ↦ Book.Ch02.vecNorm (matVecMul (A i) ζ) ^ p)
  let E : Set (I → Mat d) := {A | ¬ ∀ ζ : Vec d, Book.Ch02.vecNorm ζ = 1 → L ≤ F A ζ}
  have hE : MeasurableSet E := by
    have hUnion : E = ⋃ ζ : {ζ : Vec d // Book.Ch02.vecNorm ζ = 1}, {A | F A ζ < L} := by
      ext A
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, not_forall, not_le, Subtype.exists]
    rw [hUnion]
    apply IsOpen.measurableSet
    refine isOpen_iUnion fun ζ ↦ isOpen_lt ?_ continuous_const
    let : Fintype I := Fintype.ofFinite I
    simp only [F, cellAvg, finsum_eq_sum_of_fintype]
    apply ENNReal.continuous_ofReal.comp
    refine (continuous_finsetSum _ fun i _ ↦ (Real.continuous_rpow_const hp).comp ?_).div_const _
    have hv : Continuous fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul B ζ.1) := by
      unfold Book.Ch02.vecNorm matVecMul
      fun_prop
    exact hv.comp (continuous_apply i)
  have hproj : Measurable (fun A : CubePair d → Mat d ↦ fun i : I ↦ A (c i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (c i)
  have hid := ((gndesc_identDistrib_translate d hd cstar γ hcstar M hM hrot x).comp hproj).measure_mem_eq hE
  have hzero : latticePt l (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  have hleft (ω : ℤ → ShellField d) (ζ : Vec d) :
      lowCellMoment M.nu_pos (l + 2) x n p
          (lowFarRegion l zQ (uJ + IntermittentField.dcScale (l - 5) l zQ)) ω ζ =
        cellAvg I (fun i ↦ Book.Ch02.vecNorm (matVecMul
          (cubeMatrix M.nu_pos (l + 2) x (cube (x + latticePt n i) n) ω) ζ) ^ p) := by
    change cellAvg J (fun j ↦ Book.Ch02.vecNorm (matVecMul
      (cubeMatrix M.nu_pos (l + 2) x (cube (latticePt n j) n) ω) ζ) ^ p) = _
    rw [hsum (fun j ↦ Book.Ch02.vecNorm (matVecMul
      (cubeMatrix M.nu_pos (l + 2) x (cube (latticePt n j) n) ω) ζ) ^ p)]
    simp only [a, x, latticePt_add_lowShift hnl]
  simp only [LowBottomOne, ← show x = latticePt l zQ from rfl, hzero, hleft]
  simpa only [E, F, L, c, Set.preimage_ofPred_eq, Function.comp_apply, add_zero, lowCellMoment] using hid

/-- The probability of failing the unweakened (B1) test of Step 3, at any lattice cell, any excluded
subcell and any order `p ≥ 1` of the range. The constants are those of Proposition 6.3, with
`c_win = c_d / (32 d² e^{1/2})`. -/
theorem qilowB_bottom_one_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let cwin : ℝ := qiwinlowA_density d / (32 * (d : ℝ) ^ 2 * Real.exp (1 / 2))
    ∃ C₆ cflat : ℝ, 10 ≤ C₆ ∧ 0 < cwin ∧ cwin ≤ 1 ∧ 0 < cflat ∧ cflat ≤ 1 ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γwin : ℝ, 0 < γwin ∧ γwin ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γwin → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 1 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ l : ℤ,
    let h := blockLength κ γ
    let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
    ∀ (_ : n + kin ≤ l) (hnl : n ≤ l) (zQ uJ : Fin d → ℤ),
      M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cwin l hnl zQ uJ} ≤
        ENNReal.ofReal (1 / 500) := by
  let : NeZero d := ⟨by omega⟩
  intro cwin
  obtain ⟨C₆, cflat, hC₆, hcw, hcw₁, hf, hf₁, H⟩ :=
    Window.qiwinlowB_window_of_one_le d hd cstar hcstar κ hκ
  refine ⟨C₆, cflat, hC₆, hcw, hcw₁, hf, hf₁, fun Cmol hmol ↦ ?_⟩
  obtain ⟨γwin, hw, hw₁, H'⟩ := H Cmol hmol
  refine ⟨γwin, hw, hw₁, ?_⟩
  intro γ hγ hγw M hM hrot p hp hpf n hn e' he l h kin hdepth hnl zQ uJ
  let a := IntermittentField.dcScale (l - 5) l zQ
  have htranslate := qilowB_bottom_one_translate d hd hcstar M hM hrot e' (p := p) (by linarith) hnl cwin zQ (uJ - a)
  rw [show uJ - a + IntermittentField.dcScale (l - 5) l zQ = uJ from sub_add_cancel ..] at htranslate
  rw [htranslate]
  exact H' γ hγ hγw M hM hrot p hp hpf n hn e' he l hdepth (by omega) (uJ - a)

/-- The probability of failing the unweakened (B1) test of Step 3, at any
lattice cell and any excluded subcell. The constants are those of Proposition 6.3. -/
theorem qilowB_bottom_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C₆ cwin cflat : ℝ, 10 ≤ C₆ ∧ 0 < cwin ∧ cwin ≤ 1 ∧ 0 < cflat ∧ cflat ≤ 1 ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γwin : ℝ, 0 < γwin ∧ γwin ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γwin → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ l : ℤ,
    let h := blockLength κ γ
    let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
    ∀ (_ : n + kin ≤ l) (hnl : n ≤ l) (zQ uJ : Fin d → ℤ),
      M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cwin l hnl zQ uJ} ≤
        ENNReal.ofReal (1 / 500) := by
  let : NeZero d := ⟨by omega⟩
  exact Window.qiwinlowB_restrict_order (qilowB_bottom_one_of_one_le d hd cstar hcstar κ hκ)

end QuenchedIntermittency
