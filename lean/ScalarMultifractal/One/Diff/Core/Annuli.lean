module

public import AnomalousScaling.Prelim.CountGeo.Family
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Root.Defs.Expansion
public import Mathlib.Probability.Independence.Basic
public import ScalarMultifractal.One.Diff.Moments.Constants
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Response
import IntermittentField.Exponents.Maximal.Geometry
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Weighted.Sigma.Independence
import ScalarMultifractal.One.Blocks.Independence

/-! # The annular variables of Claim B

Source: `sections/14b-one.tex:357-363`, `:395-405`. The variable `Z_ι(w)` collects the squared errors of
the Whitney cubes at distance about `3^ι` from the point `w`. Here the family of cubes is slightly wider
than in the source: the centres `y` of the cubes of scale `l'` satisfy `3^{ι-2} ≤ |y - w| < 3^{ι+1}`, and
the lattice `3^{l'-1} ℤ^d` is allowed besides that of the path of `w`. The family then contains those of
the points near `w`, so that one variable serves both centres `z_t` and `x_*` of the source. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- The annulus read by `Z_ι(w)`. -/
@[expose] def siteAnnulus (w : Vec d) (ι : ℤ) : Set (Vec d) :=
  {z | 9 / 10 * (3 : ℝ) ^ (ι - 2) < ‖z - w‖ ∧ ‖z - w‖ < 11 / 10 * (3 : ℝ) ^ (ι + 1)}

/-- The centres of the cubes of scale `l'` of `Z_ι(w)`. -/
@[expose] def wideCentres (T : Finset ℤ) (w : Vec d) (ι l' : ℤ) : Set (Vec d) :=
  {y | (y ∈ pathLattice T w l' ∨ ∃ n : Fin d → ℤ, y = (3 : ℝ) ^ (l' - 1) • fun i ↦ (n i : ℝ)) ∧
    (3 : ℝ) ^ (ι - 2) ≤ ‖y - w‖ ∧ ‖y - w‖ < (3 : ℝ) ^ (ι + 1) ∧
    ∀ z ∈ cube y l', (3 : ℝ) ^ separationDepth d * (3 : ℝ) ^ l' ≤ ‖z - w‖}

/-- `Z_ι(w) = ∑_{l' < ι} 3^{-s(ι-l')} max_Q E_Q²`, `s = 2^{-8}`, over the cubes `Q` of `wideCentres`. -/
@[expose] noncomputable def annularError [NeZero d] (M : ABKModel d) (T : Finset ℤ) (w : Vec d) (ι : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 256 * ((n : ℝ) + 1)))) *
    ⨆ y ∈ wideCentres T w ι (ι - 1 - n),
      ENNReal.ofReal (homogErrorS (1 / 256) 1 y (ι - 1 - n)
        (fun z ↦ coeffField M.nu (ι - 1 - n - 2) ω z) (sigmaBar M (ι - 1 - n - 2)) ^ 2)

private theorem hundred_le [NeZero d] : (100 : ℝ) ≤ (3 : ℝ) ^ separationDepth d := by
  have h1 : (1 : ℝ) ≤ Real.sqrt d :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  linarith [le_three_pow_separationDepth d]

/-- The cubes of `Z_ι(w)` are smaller than their distance to `w` by the factor `3^{d_0}`. -/
theorem add_separationDepth_le {T : Finset ℤ} {w y : Vec d} {ι l' : ℤ}
    (hy : y ∈ wideCentres T w ι l') : l' + separationDepth d ≤ ι := by
  have h := hy.2.2.2 y (mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity))
  have h1 : (3 : ℝ) ^ (l' + separationDepth d) < (3 : ℝ) ^ (ι + 1) := by
    rw [zpow_add₀ three_ne_zero, zpow_natCast, mul_comm]
    exact h.trans_lt hy.2.2.1
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h1
  lia

/-- The cubes of `Z_ι(w)` lie in the annulus. -/
theorem closure_cube_subset_siteAnnulus [NeZero d] {T : Finset ℤ} {w y : Vec d} {ι l' : ℤ}
    (hy : y ∈ wideCentres T w ι l') : closure (cube y l') ⊆ siteAnnulus w ι := by
  intro z hz
  have hzy : ‖z - y‖ ≤ (3 : ℝ) ^ l' / 2 :=
    closure_minimal (t := {v : Vec d | ‖v - y‖ ≤ (3 : ℝ) ^ l' / 2})
      (fun v hv ↦ (mem_cube_iff_norm_sub_lt.1 hv).le)
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const) hz
  have hself := hy.2.2.2 y (mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity))
  have hsmall : 100 * (3 : ℝ) ^ l' ≤ ‖y - w‖ :=
    (mul_le_mul_of_nonneg_right hundred_le (by positivity)).trans hself
  have h1 := norm_sub_le_norm_sub_add_norm_sub z y w
  have h2 := norm_sub_le_norm_sub_add_norm_sub y z w
  rw [norm_sub_rev y z] at h2
  have h3 := hy.2.1
  have h4 := hy.2.2.1
  have h5 : (0 : ℝ) < (3 : ℝ) ^ (ι - 2) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The number of cubes of `Z_ι(w)` of scale `l'`. -/
theorem ncard_wideCentres_le (T : Finset ℤ) (w : Vec d) (ι l' : ℤ) :
    (wideCentres T w ι l').Finite ∧
      ((wideCentres T w ι l').ncard : ℝ) ≤ 3 * 27 ^ d * (3 : ℝ) ^ ((d : ℤ) * (ι - l')) := by
  classical
  rcases (wideCentres T w ι l').eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · rw [he]
    exact ⟨Set.finite_empty, by rw [Set.ncard_empty, Nat.cast_zero]; positivity⟩
  obtain ⟨k, hk⟩ := Int.le.dest (show l' ≤ ι by have := add_separationDepth_le hy₀; lia)
  have hι : (3 : ℝ) ^ (ι + 1) = (3 : ℝ) ^ (l' - 1) * (3 ^ (k + 2) : ℕ) := by
    rw [← hk]
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ three_ne_zero]
    congr 1; push_cast; ring
  have hι' : (3 : ℝ) ^ (ι + 1) ≤ (3 : ℝ) ^ l' * (3 ^ (k + 2) : ℕ) := by
    rw [hι]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by lia)) (by positivity)
  obtain ⟨s, hs, hsm⟩ := exists_finset_lattice_near (pathCentre T l' w) w
    (zpow_pos three_pos l' : (0 : ℝ) < 3 ^ l') (3 ^ (k + 2))
  obtain ⟨t, ht, htm⟩ := exists_finset_lattice_near 0 w
    (zpow_pos three_pos l' : (0 : ℝ) < 3 ^ l') (3 ^ (k + 2))
  obtain ⟨v, hv, hvm⟩ := exists_finset_lattice_near 0 w
    (zpow_pos three_pos (l' - 1) : (0 : ℝ) < 3 ^ (l' - 1)) (3 ^ (k + 2))
  set U : Finset (Vec d) :=
    s.image (fun n ↦ pathCentre T l' w + (3 : ℝ) ^ l' • fun i ↦ (n i : ℝ)) ∪
      (t.image (fun n ↦ (3 : ℝ) ^ l' • fun i ↦ (n i : ℝ)) ∪
        v.image (fun n ↦ (3 : ℝ) ^ (l' - 1) • fun i ↦ (n i : ℝ))) with hU
  have hsub : wideCentres T w ι l' ⊆ ↑U := by
    rintro y ⟨h, -, hlt, -⟩
    simp only [hU, Finset.coe_union, Finset.coe_image]
    rcases h with ⟨n, rfl | rfl⟩ | ⟨n, rfl⟩
    · exact Or.inl ⟨n, hsm n (hlt.le.trans hι'), rfl⟩
    · exact Or.inr (Or.inl ⟨n, htm n (by rw [zero_add]; exact hlt.le.trans hι'), rfl⟩)
    · exact Or.inr (Or.inr ⟨n, hvm n (by rw [zero_add]; exact hlt.le.trans hι.le), rfl⟩)
  refine ⟨U.finite_toSet.subset hsub, ?_⟩
  have hc : (2 * 3 ^ (k + 2) + 1) ^ d ≤ (27 * 3 ^ k) ^ d := by
    refine Nat.pow_le_pow_left ?_ d
    have := Nat.one_le_pow k 3 (by norm_num)
    rw [pow_add]; lia
  have hcard : (wideCentres T w ι l').ncard ≤ 3 * (27 * 3 ^ k) ^ d := by
    refine (Set.ncard_le_ncard hsub U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    have h1 := Finset.card_union_le (s.image fun n ↦ pathCentre T l' w +
      (3 : ℝ) ^ l' • fun i ↦ (n i : ℝ)) (t.image (fun n ↦ (3 : ℝ) ^ l' • fun i ↦ (n i : ℝ)) ∪
        v.image (fun n ↦ (3 : ℝ) ^ (l' - 1) • fun i ↦ (n i : ℝ)))
    have h2 := Finset.card_union_le (t.image fun n ↦ (3 : ℝ) ^ l' • fun i ↦ (n i : ℝ))
      (v.image (fun n ↦ (3 : ℝ) ^ (l' - 1) • fun i ↦ (n i : ℝ)))
    have h3 := (Finset.card_image_le (s := s) (f := fun n ↦ pathCentre T l' w +
      (3 : ℝ) ^ l' • fun i ↦ (n i : ℝ))).trans_eq hs
    have h4 := (Finset.card_image_le (s := t) (f := fun n ↦
      (3 : ℝ) ^ l' • fun i ↦ (n i : ℝ))).trans_eq ht
    have h5 := (Finset.card_image_le (s := v) (f := fun n ↦
      (3 : ℝ) ^ (l' - 1) • fun i ↦ (n i : ℝ))).trans_eq hv
    lia
  refine (Nat.cast_le.2 hcard).trans_eq ?_
  rw [← hk, add_sub_cancel_left, mul_comm (d : ℤ), zpow_mul, zpow_natCast, zpow_natCast]
  push_cast
  rw [mul_pow, mul_assoc]

theorem isOpen_siteAnnulus (w : Vec d) (ι : ℤ) : IsOpen (siteAnnulus w ι) :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

/-- The error of a cube reads the shells of scale at most the cutoff on the closed cube. -/
theorem measurable_error_sigmaLE [NeZero d] (M : ABKModel d) {s : ℝ} (hs : 0 < s) {y : Vec d} {l m L : ℤ}
    (hm : m ≤ L) {U : Set (Vec d)} (hU : closure (cube y l) ⊆ U) :
    Measurable[sigmaLE M L U] fun ω ↦
      homogErrorS s 1 y l (coeffField M.nu m ω) (sigmaBar M m) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L U
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  refine measurable_homogErrorS_of M.nu_pos hR y l
    (fun ω i j ↦ (continuous_coeffField M.nu m ω).matrix_elem i j)
    (fun ω x i j ↦ coeffField_add_swap M.nu m ω x i j) ?_
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos _ ω (rotCube_isDomain hR y l).2.1)
    hs (Annealed.sigmaBar M m).2
  rintro n Q ⟨z, hz, rfl⟩ x hx i j
  have hsub := perturb_subcube_subset (1 : Mat d) y (show l - (n : ℤ) ≤ l by lia) hz
  rw [compare_rotCube_one y l] at hsub
  exact measurable_coeffField_sigmaLE M M.nu hm (hU (closure_mono hsub hx)) i j

/-- `Z_ι(w)` reads the shells of scale at most `ι - d_0` on the annulus. -/
theorem measurable_annularError [NeZero d] (M : ABKModel d) (T : Finset ℤ) (w : Vec d) (ι : ℤ) :
    Measurable[sigmaLE M (ι - separationDepth d) (siteAnnulus w ι)] (annularError M T w ι) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (ι - separationDepth d) (siteAnnulus w ι)
  unfold annularError
  refine Measurable.tsum fun n ↦ measurable_const.mul ?_
  have hf := (ncard_wideCentres_le T w ι (ι - 1 - n)).1
  refine Measurable.biSup _ hf.countable fun y hy ↦ ENNReal.measurable_ofReal.comp
    (Measurable.pow_const ?_ 2)
  have hl := add_separationDepth_le hy
  exact measurable_error_sigmaLE M (by norm_num) (by lia) (closure_cube_subset_siteAnnulus hy)

/-- **Independence of the sites.** The `σ`-algebras of the annuli of the scales of one residue class modulo
four are independent. -/
theorem iIndep_siteAnnulus {γ cstar : ℝ} [NeZero d] (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (w : Vec d) (c : ℤ) :
    @iIndep _ _ (fun n : ℤ ↦ sigmaLE M (n * (4 : ℕ) + c - separationDepth d)
      (siteAnnulus w (n * (4 : ℕ) + c))) (completedSigma M) (completedLaw M) := by
  have hlt (i j : ℤ) (hij : i + 4 ≤ j) (x : Vec d) (hx : x ∈ siteAnnulus w i) (y : Vec d)
      (hy : y ∈ siteAnnulus w j) :
      Real.sqrt d * (3 : ℝ) ^ (i - separationDepth d) ≤ vecNorm (x - y) := by
    refine le_trans ?_ (IntermittentField.exmax_norm_le_vecNorm _)
    have h1 := norm_sub_le_norm_sub_add_norm_sub y x w
    rw [norm_sub_rev y x] at h1
    have h2 : (3 : ℝ) ^ (i + 2) ≤ (3 : ℝ) ^ (j - 2) := zpow_le_zpow_right₀ (by norm_num) (by lia)
    have h3 : Real.sqrt d * (3 : ℝ) ^ (i - separationDepth d) ≤ (3 : ℝ) ^ i := by
      rw [zpow_sub₀ three_ne_zero, zpow_natCast, mul_div_assoc', div_le_iff₀ (by positivity)]
      have := le_three_pow_separationDepth d
      have h4 : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have h5 := hx.2
    have h6 := hy.1
    rw [zpow_add₀ three_ne_zero] at h2 h5
    norm_num at h2 h5
    have h4 : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
    linarith
  have h := One.Blocks.iIndep_sigmaLE M hM (fun n : ℤ ↦ n * (4 : ℕ) + c - separationDepth d)
    (fun n : ℤ ↦ siteAnnulus w (n * (4 : ℕ) + c)) (fun n ↦ (isOpen_siteAnnulus w _).measurableSet)
    fun i j hij x hx y hy ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · rw [min_eq_left (by lia)]
        exact hlt _ _ (by push_cast; lia) x hx y hy
      · rw [min_eq_right (by lia)]
        refine (hlt _ _ (by push_cast; lia) y hy x hx).trans_eq ?_
        exact norm_sub_rev (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  exact (iIndep_iff _ _).2 ((iIndep_iff _ _).1 h)

end ScalarMultifractal.One.Diff.Core
