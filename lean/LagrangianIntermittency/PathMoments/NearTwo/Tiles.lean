module

public import LagrangianIntermittency.PathMoments.Occupation.Energy
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Defs.Box
import LagrangianIntermittency.Peclet.Upper.Cover
import LagrangianIntermittency.Similarity.Share.Cells
import SpontaneousStochasticity.Viscous.Killed.Cube

/-!
# The quenched bounds behind the constant two (`sections/08-two.tex:56–68`)

Let `s = 3^i` and `3^{m−2} = (2h+1)s`. The tiles are the cubes `s y + □_i`, `y ∈ cellIndex d i m`.
If the exit probability from every cube `z + □_i`, `z ∈ 3^{i−2}ℤ^d ∩ □_m`, is at most `δ`, then the
occupation weight of `□_{m−2}` is at least `1 − δ` on the tiles with `|y|_∞ ≤ h − 1` and at most `δ`
on the tiles with `|y|_∞ ≥ h + 2`, which gives two-sided bounds for `D^L_2(m,n;ξ,ω)/(τ_n σ̄_m)`
(`ljnear_quenched`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- **Steps 1 and 2** (08:56–64): if every exit probability from the cubes `z + □_i` of the grid
`𝒵` is at most `δ`, then the occupation weight `w` of `□_{m−2}` is at least `1 − δ` on the tiles
well inside `□_{m−2}` and at most `δ` on the tiles well outside it. -/
private theorem ljnear_weight (L : Vec d → PathLaw d) {i m : ℤ} {h : ℕ}
    (hh : (3 : ℝ) ^ (m - 2) = (2 * h + 1) * 3 ^ i) (him : i - 2 ≤ m) {t : ℝ≥0} (ht : t ≠ 0)
    {δ : ℝ≥0∞}
    (hexit : ∀ z ∈ cellIndex d (i - 2) m, ∀ x ∈ closure (cube (latticePt (i - 2) z) (i - 1)),
      (L x).toMeasure {p | ContinuousPath.exitTime (cube (latticePt (i - 2) z) i) p ≤ t} ≤ δ) :
    ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), ∀ y : Fin d → ℤ, x ∈ cube (latticePt i y) i →
      ((∀ j, |y j| + 1 ≤ h) → 1 - δ ≤ ljtwo_weight L (cube 0 m) (cube 0 (m - 2)) t x) ∧
      ((∃ j, (h : ℤ) + 2 ≤ |y j|) → ljtwo_weight L (cube 0 m) (cube 0 (m - 2)) t x ≤ δ) := by
  refine (ae_restrict_iff' (measurableSet_cube _ _)).2 ?_
  filter_upwards [(cube_cellPartition him (0 : Vec d)).2.2.mem_iff] with x hx hxm y hxy
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hx.1 hxm)
  rw [zero_add] at hxz
  change x ∈ cube (latticePt (i - 2) z) (i - 2) at hxz
  have hP := hexit z hz x (subset_closure (compare_cube_mono _ (by omega) hxz))
  set W := cube (latticePt (i - 2) z) i with hWdef
  have hW : IsOpen W := (cube_isDomain _ _).1
  have hs : (0 : ℝ) < 3 ^ i := zpow_pos three_pos _
  have h9 : (3 : ℝ) ^ (i - 2) = 3 ^ i / 9 := by
    rw [zpow_sub₀ three_ne_zero]
    norm_num
  rw [compare_mem_cube] at hxz hxy
  -- a point of `W` is within `s/2 + s/18` of `x`, and `x` is within `s/2` of the tile centre
  have hnear (p : Vec d) (hp : p ∈ W) (j : Fin d) :
      |p j - 3 ^ i * y j| < 3 ^ i / 2 + 3 ^ i / 18 + 3 ^ i / 2 := by
    rw [hWdef, compare_mem_cube] at hp
    have h1 := hp j
    have h2 : |x j - latticePt (i - 2) z j| < 3 ^ i / 18 := (hxz j).trans_eq (by rw [h9]; ring)
    have h3 : |x j - 3 ^ i * y j| < 3 ^ i / 2 := hxy j
    rw [abs_sub_comm] at h2
    have h4 := abs_sub_le (p j) (latticePt (i - 2) z j) (x j)
    have h5 := abs_sub_le (p j) (x j) (3 ^ i * y j)
    linarith
  constructor
  · intro hy
    have hWV : W ⊆ cube (0 : Vec d) (m - 2) := fun p hp ↦ by
      rw [compare_mem_cube, hh]
      intro j
      have h1 : |(y j : ℝ)| + 1 ≤ h := by exact_mod_cast hy j
      have h2 : |(3 : ℝ) ^ i * y j| ≤ 3 ^ i * (h - 1) := by
        rw [abs_mul, abs_of_pos hs]
        exact mul_le_mul_of_nonneg_left (by linarith) hs.le
      have h3 := hnear p hp j
      have h4 := abs_sub_abs_le_abs_sub (p j) (3 ^ i * y j)
      rw [Pi.zero_apply, sub_zero]
      linarith
    have : IsProbabilityMeasure (L x).toMeasure := (L x).2
    refine le_trans ?_ (ljtwo_exit_le_weight L hW
      (hWV.trans (compare_cube_mono 0 (by omega))) hWV le_rfl x)
    rw [ENNReal.div_self (by simpa) ENNReal.coe_ne_top, one_mul]
    have hc : {p : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime W p} =
        {p | ContinuousPath.exitTime W p ≤ t}ᶜ := by
      ext p
      simp
    rw [hc, prob_compl_eq_one_sub
      (measurableSet_le (ContinuousPath.measurable_exitTime W hW) measurable_const)]
    exact tsub_le_tsub_left hP 1
  · rintro ⟨j, hy⟩
    refine (ljtwo_weight_le_exit L _ (disjoint_left.2 fun p hp hpV ↦ ?_) t x).trans hP
    rw [compare_mem_cube, hh] at hpV
    have h1 : (h : ℝ) + 2 ≤ |(y j : ℝ)| := by exact_mod_cast hy
    have h2 : 3 ^ i * ((h : ℝ) + 2) ≤ |(3 : ℝ) ^ i * y j| := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left h1 hs.le
    have h3 := hnear p hp j
    have h4 := abs_sub_abs_le_abs_sub (3 ^ i * (y j : ℝ)) (p j)
    rw [abs_sub_comm] at h4
    have h5 := hpV j
    rw [Pi.zero_apply, sub_zero] at h5
    linarith

/-- The indices `y` with `|y|_∞ ≤ r`. -/
private def ljnear_box (d : ℕ) (r : ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-r) r

private theorem ljnear_mem_box {r : ℤ} {y : Fin d → ℤ} :
    y ∈ ljnear_box d r ↔ ∀ j, |y j| ≤ r := by
  simp [ljnear_box, abs_le]

private theorem ljnear_card_box (d r : ℕ) :
    ((ljnear_box d r).card : ℝ) = (2 * r + 1) ^ d := by
  have h : (Finset.Icc (-(r : ℤ)) r).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  rw [ljnear_box, Fintype.card_piFinset, Finset.prod_const, h, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- **Step 3** (08:66–68), the integral over the tiles: with `w ∈ [0,1]` as in `ljnear_weight`,
`(1−δ) Σ_{|y| ≤ h−1} ∫_P f ≤ ∫_{□_m} f w ≤ Σ_{|y| ≤ h+1} ∫_P f + δ ∫_{□_m} f`. -/
private theorem ljnear_integral {i m : ℤ} {h r : ℕ} (hr : r + 1 = h)
    (hh : (3 : ℝ) ^ (m - 2) = (2 * h + 1) * 3 ^ i) (him : i ≤ m) {δ : ℝ≥0∞}
    {f w : Vec d → ℝ≥0∞} (hf : Measurable f) (hw1 : ∀ x, w x ≤ 1)
    (hw : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), ∀ y : Fin d → ℤ,
      x ∈ cube (latticePt i y) i →
        ((∀ j, |y j| + 1 ≤ h) → 1 - δ ≤ w x) ∧ ((∃ j, (h : ℤ) + 2 ≤ |y j|) → w x ≤ δ)) :
    (∫⁻ x in cube 0 m, f x * w x ≤
      (∑ y ∈ ljnear_box d (h + 1 : ℕ), ∫⁻ x in cube (latticePt i y) i, f x) +
        δ * ∫⁻ x in cube 0 m, f x) ∧
    (1 - δ) * (∑ y ∈ ljnear_box d r, ∫⁻ x in cube (latticePt i y) i, f x) ≤
      ∫⁻ x in cube 0 m, f x * w x := by
  set Z := (finite_cellIndex d i m).toFinset with hZ
  have : Fintype (cellIndex d i m) := (finite_cellIndex d i m).fintype
  have hsum (g : Vec d → ℝ≥0∞) :
      ∫⁻ x in cube (0 : Vec d) m, g x = ∑ y ∈ Z, ∫⁻ x in cube (latticePt i y) i, g x := by
    rw [lipeu_lintegral_cube_eq_sum him 0 g]
    refine Finset.sum_bij (fun y _ ↦ y.1)
      (fun y _ ↦ (finite_cellIndex d i m).mem_toFinset.2 y.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (finite_cellIndex d i m).mem_toFinset.1 hy⟩, Finset.mem_univ _, rfl⟩)
      fun y _ ↦ by simp only [zero_add, latticePt]
  have hboxZ (q : ℕ) (hq : q ≤ h + 1) : ljnear_box d q ⊆ Z := fun y hy ↦ by
    rw [hZ, Set.Finite.mem_toFinset]
    change latticePt i y ∈ openCubeSet (originCube d m)
    rw [compare_mem_originCube]
    intro j
    have h1 : |(y j : ℝ)| ≤ q := by exact_mod_cast ljnear_mem_box.1 hy j
    have h2 : (q : ℝ) ≤ h + 1 := by exact_mod_cast hq
    have hs : (0 : ℝ) < 3 ^ i := zpow_pos three_pos _
    have h9 : (3 : ℝ) ^ m = 9 * ((2 * h + 1) * 3 ^ i) := by
      rw [← hh, zpow_sub₀ three_ne_zero]
      ring
    change |(3 : ℝ) ^ i * (y j : ℝ)| < 3 ^ m / 2
    rw [h9, abs_mul, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) hs.le).trans_lt ?_
    have := mul_nonneg (show (0 : ℝ) ≤ h from Nat.cast_nonneg _) hs.le
    linarith
  have hsub (y) (hy : y ∈ Z) : cube (latticePt i y) i ⊆ cube (0 : Vec d) m := by
    simpa only [zero_add, latticePt] using
      (cube_cellPartition him (0 : Vec d)).2.1 y ((finite_cellIndex d i m).mem_toFinset.1 hy)
  have htile (y) (hy : y ∈ Z) : ∀ᵐ x ∂volume.restrict (cube (latticePt i y) i),
      ((∀ j, |y j| + 1 ≤ h) → 1 - δ ≤ w x) ∧ ((∃ j, (h : ℤ) + 2 ≤ |y j|) → w x ≤ δ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub y hy) hw,
      ae_restrict_mem (measurableSet_cube (latticePt i y) i)] with x hx hxm
    exact hx y hxm
  constructor
  · have key (y) (hy : y ∈ Z) : ∫⁻ x in cube (latticePt i y) i, f x * w x ≤
        (if y ∈ ljnear_box d (h + 1 : ℕ) then ∫⁻ x in cube (latticePt i y) i, f x else 0) +
          δ * ∫⁻ x in cube (latticePt i y) i, f x := by
      split_ifs with hb
      · exact (lintegral_mono fun x ↦ mul_le_of_le_one_right' (hw1 x)).trans le_self_add
      · rw [zero_add, ← lintegral_const_mul _ hf]
        refine lintegral_mono_ae ((htile y hy).mono fun x hx ↦ ?_)
        have hbig : ∃ j, (h : ℤ) + 2 ≤ |y j| := by
          rw [ljnear_mem_box] at hb
          push Not at hb
          obtain ⟨j, hj⟩ := hb
          exact ⟨j, by omega⟩
        rw [mul_comm δ]
        exact mul_le_mul_right (hx.2 hbig) _
    rw [hsum, hsum]
    refine (Finset.sum_le_sum key).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 (hboxZ _ le_rfl),
      Finset.mul_sum]
  · rw [hsum, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun y hy ↦ ?_)
      (Finset.sum_le_sum_of_subset (hboxZ r (by omega)))
    refine (lintegral_const_mul _ hf).symm.trans_le (lintegral_mono_ae
      ((htile y (hboxZ r (by omega) hy)).mono fun x hx ↦ ?_))
    have hsmall : ∀ j, |y j| + 1 ≤ h := fun j ↦ by
      have := ljnear_mem_box.1 hy j
      omega
    rw [mul_comm]
    exact mul_le_mul_right (hx.1 hsmall) _

/-- **The quenched bounds** (08:62–70). For `ω ∈ Ω_♮`, with `3^{m−2} = (2h+1)3^i`, an exit
probability at most `δ` from every cube of the grid (for the reversed field, before `τ_n`) and
`|D_P/σ̄_m − 1| ≤ X` on the tiles, `I = D^L_2(m,n;ξ,ω)/(τ_n σ̄_m)` satisfies
`2(1−δ)α_−(1−X) ≤ I ≤ 2α_+(1+X) + 2·9^d δ D_{□_m}/σ̄_m` with `α_± = (1 ± 2/(2h+1))^d`. -/
theorem ljnear_quenched (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {i m n : ℤ} {h : ℕ} (h1 : 1 ≤ h) (hh : (3 : ℝ) ^ (m - 2) = (2 * h + 1) * 3 ^ i) (him : i ≤ m)
    (ξ : Vec d) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {δ X : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hX0 : 0 ≤ X)
    (hexit : ∀ z ∈ cellIndex d (i - 2) m, ∀ x ∈ closure (cube (latticePt (i - 2) z) (i - 1)),
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure
          {p | ContinuousPath.exitTime (cube (latticePt (i - 2) z) i) p ≤
            ENNReal.ofReal (diffusiveTime M n)} ≤ ENNReal.ofReal δ)
    (hX : ∀ y : cellIndex d i m,
      |dissipation M m (cube (latticePt i y) i) ξ ω / sigmaBar M m - 1| ≤ X) :
    (quenchedLagDissipationFn M hd hγ 2 m n ξ ω).toReal / (diffusiveTime M n * sigmaBar M m) ≤
        2 * (1 + 2 / (2 * h + 1)) ^ d * (1 + X) +
          2 * 9 ^ d * δ * (dissipation M m (cube 0 m) ξ ω / sigmaBar M m) ∧
    2 * (1 - δ) * (1 - 2 / (2 * h + 1)) ^ d * (1 - X) ≤
      (quenchedLagDissipationFn M hd hγ 2 m n ξ ω).toReal /
        (diffusiveTime M n * sigmaBar M m) := by
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = h := ⟨h - 1, by omega⟩
  set τ := diffusiveTime M n with hτdef
  set σ := sigmaBar M m with hσdef
  have hσ : 0 < σ := Share.sigmaBar_pos M m
  have hτ : 0 < τ := div_pos (zpow_pos three_pos _) (Share.sigmaBar_pos M n)
  set f := ljtwo_density M m ξ ω with hfdef
  set w := ljtwo_weight (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω))
    (cube 0 m) (cube 0 (m - 2)) τ.toNNReal with hwdef
  have hw := ljnear_weight (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m
    (ShellField.negateSequence ω)) hh (by omega) (Real.toNNReal_pos.2 hτ).ne' hexit
  have hint := ljnear_integral hr hh him (measurable_ljtwo_density M m ξ ω)
    (fun x ↦ ljtwo_weight_le_one _ _ _ _ x) hw
  rw [← hfdef, ← hwdef] at hint
  set J := ∫⁻ x in cube 0 m, f x * w x with hJ
  have hs : (0 : ℝ) < 3 ^ i := zpow_pos three_pos _
  have hvol (c : Vec d) (k : ℤ) : volume (cube c k) = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d) := by
    rw [← (compare_cube_domain c k).2.2.2, ENNReal.ofReal_toReal (compare_cube_domain c k).2.2.1]
  have hDnn (Q : Set (Vec d)) : 0 ≤ dissipation M m Q ξ ω :=
    ((div_nonneg_iff.1 (Share.dissipation_div_sigmaBar_nonneg M m Q ξ ω)).elim And.left
      fun h ↦ absurd h.2 (not_le.2 hσ))
  set A : ℝ := ((2 * h + 1) * 3 ^ i) ^ d with hA
  have hA0 : 0 < A := by positivity
  have h9 : (3 : ℝ) ^ m = 9 * ((2 * h + 1) * 3 ^ i) := by
    rw [← hh, zpow_sub₀ three_ne_zero]
    ring
  -- the quantity `I` is `J / (|□_{m−2}| σ̄_m)`
  have hI : (quenchedLagDissipationFn M hd hγ 2 m n ξ ω).toReal / (τ * σ) =
      J.toReal / (A * σ) := by
    rw [ljtwo_quenched_eq_occupation M hd hγ m n ξ hω, ← hfdef, ← hτdef, ← hwdef, ← hJ,
      hvol, hh, ← hA, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal hτ.le,
      ENNReal.toReal_ofReal hA0.le]
    field_simp
  have htile (y : Fin d → ℤ) (hy : cube (latticePt i y) i ⊆ cube (0 : Vec d) m) :
      ∫⁻ x in cube (latticePt i y) i, f x =
        ENNReal.ofReal (2 * dissipation M m (cube (latticePt i y) i) ξ ω * (3 ^ i) ^ d) := by
    rw [hfdef, ljtwo_lintegral_density M m ξ ω hy, hvol,
      ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (hDnn _))]
  have hmem (q : ℕ) (hq : q ≤ h + 1) (y : Fin d → ℤ) (hy : y ∈ ljnear_box d q) :
      y ∈ cellIndex d i m := by
    change latticePt i y ∈ openCubeSet (originCube d m)
    rw [compare_mem_originCube]
    intro j
    have h2 : |(y j : ℝ)| ≤ h + 1 := by
      exact_mod_cast (ljnear_mem_box.1 hy j).trans (by exact_mod_cast hq)
    change |(3 : ℝ) ^ i * (y j : ℝ)| < 3 ^ m / 2
    rw [h9, abs_mul, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left h2 hs.le).trans_lt ?_
    have := mul_nonneg (show (0 : ℝ) ≤ h from Nat.cast_nonneg _) hs.le
    linarith
  have hsub (y : Fin d → ℤ) (hy : y ∈ cellIndex d i m) :
      cube (latticePt i y) i ⊆ cube (0 : Vec d) m := by
    simpa only [zero_add, latticePt] using (cube_cellPartition him (0 : Vec d)).2.1 y hy
  have htot : ∫⁻ x in cube 0 m, f x =
      ENNReal.ofReal (2 * dissipation M m (cube 0 m) ξ ω * (3 ^ m) ^ d) := by
    rw [hfdef, ljtwo_lintegral_density M m ξ ω subset_rfl, hvol,
      ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (hDnn _))]
  have hbox (q : ℕ) (hq : q ≤ h + 1) :
      ∑ y ∈ ljnear_box d q, ∫⁻ x in cube (latticePt i y) i, f x =
        ENNReal.ofReal (∑ y ∈ ljnear_box d q,
          2 * dissipation M m (cube (latticePt i y) i) ξ ω * (3 ^ i) ^ d) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg zero_le_two (hDnn _)) (by positivity)]
    exact Finset.sum_congr rfl fun y hy ↦ htile y (hsub y (hmem q hq y hy))
  have hD (q : ℕ) (hq : q ≤ h + 1) (y : Fin d → ℤ) (hy : y ∈ ljnear_box d q) :
      σ * (1 - X) ≤ dissipation M m (cube (latticePt i y) i) ξ ω ∧
        dissipation M m (cube (latticePt i y) i) ξ ω ≤ σ * (1 + X) := by
    have := abs_le.1 (hX ⟨y, hmem q hq y hy⟩)
    constructor
    · exact (le_div_iff₀' hσ).1 (by linarith [this.1])
    · exact (div_le_iff₀' hσ).1 (by linarith [this.2])
  have hα (q : ℕ) (c : ℝ) (hc : (q : ℝ) * 2 + 1 = (2 * h + 1) * c) :
      ((ljnear_box d q).card : ℝ) * (3 ^ i) ^ d = c ^ d * A := by
    rw [ljnear_card_box, hA, ← mul_pow, ← mul_pow]
    congr 1
    linear_combination (3 : ℝ) ^ i * hc
  have hupper : J ≤ ENNReal.ofReal (2 * σ * (1 + X) * ((1 + 2 / (2 * h + 1)) ^ d * A) +
      δ * (2 * dissipation M m (cube 0 m) ξ ω * (3 ^ m) ^ d)) := by
    refine hint.1.trans ?_
    rw [hbox _ le_rfl, htot, ← ENNReal.ofReal_mul hδ0, ← ENNReal.ofReal_add
      (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (mul_nonneg zero_le_two (hDnn _)) (by positivity))
      (mul_nonneg hδ0 (mul_nonneg (mul_nonneg zero_le_two (hDnn _)) (by positivity)))]
    refine ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl)
    rw [← hα (h + 1) _ (by push_cast; field_simp; ring)]
    refine (Finset.sum_le_card_nsmul _ _ (2 * (σ * (1 + X)) * (3 ^ i) ^ d)
      fun y hy ↦ ?_).trans_eq ?_
    · have := (hD _ le_rfl y hy).2
      gcongr
    · rw [nsmul_eq_mul]
      ring
  have hlower : ENNReal.ofReal ((1 - δ) *
      (2 * σ * (1 - X) * ((1 - 2 / (2 * h + 1)) ^ d * A))) ≤ J := by
    refine le_trans ?_ hint.2
    rw [hbox r (by omega), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hδ0,
      ← ENNReal.ofReal_mul (sub_nonneg.2 hδ1)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hδ1))
    have hr' : (r : ℝ) + 1 = h := by exact_mod_cast hr
    rw [← hα r _ (by rw [← hr']; field_simp; ring)]
    refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _
      (2 * (σ * (1 - X)) * (3 ^ i) ^ d) fun y hy ↦ ?_)
    · rw [nsmul_eq_mul]
      ring
    · have := (hD r (by omega) y hy).1
      gcongr
  have hUnn : 0 ≤ 2 * σ * (1 + X) * ((1 + 2 / (2 * h + 1)) ^ d * A) +
      δ * (2 * dissipation M m (cube 0 m) ξ ω * (3 ^ m) ^ d) :=
    add_nonneg (by positivity)
      (mul_nonneg hδ0 (mul_nonneg (mul_nonneg zero_le_two (hDnn _)) (by positivity)))
  rw [hI]
  constructor
  · have hJr := ENNReal.toReal_le_of_le_ofReal hUnn hupper
    rw [div_le_iff₀ (mul_pos hA0 hσ)]
    refine hJr.trans_eq ?_
    have e : ((3 : ℝ) ^ m) ^ d = 9 ^ d * A := by rw [h9, mul_pow, hA]
    rw [e]
    field_simp
  · have hJtop : J ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
    have hJr := (ENNReal.ofReal_le_iff_le_toReal hJtop).1 hlower
    rw [le_div_iff₀ (mul_pos hA0 hσ)]
    refine le_trans (le_of_eq ?_) hJr
    ring

end LagrangianIntermittency.PathMoments
