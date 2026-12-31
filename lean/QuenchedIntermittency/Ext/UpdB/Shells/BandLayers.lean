module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Root.Defs.Shell
public import QuenchedIntermittency.Ext.UpdB.Shells.TopResponse
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Model.Basic.Elliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Shared.CubePerturb
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Root.Moments.Centre
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Weighted.TransferB.Fields
import QuenchedIntermittency.Ext.Upd.Annulus.Band
import QuenchedIntermittency.Ext.UpdB.Shells.Cancellation

/-! # The band of shells above the cells of one layer

The band above the cells, centred by its means on the cells, is decomposed into
the shells below the scale of the cube and a remainder, and the error of a cell
for the centred field is bounded by the matched error of the cell. This prepares
Steps A3 and A4 of `sections/13-bshells.tex` (lines 32–88).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open AnomalousScaling.LocalStability AnomalousScaling.Weighted
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem sum_inv_scales_le {l m : ℤ} (h : l ≤ m) :
    ∑ i ∈ Finset.Ioc l m, ((3 : ℝ) ^ i)⁻¹ ≤ ((3 : ℝ) ^ l)⁻¹ - ((3 : ℝ) ^ m)⁻¹ := by
  induction m, h using Int.leInduction with
  | base => simp
  | succ m hm ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hm, Finset.sum_insert (by simp)]
    have h₁ : (3 : ℝ) ^ (m + 1) = 3 ^ m * 3 := zpow_add_one₀ (by norm_num) m
    have h₂ : 0 < ((3 : ℝ) ^ m)⁻¹ := by positivity
    rw [h₁, mul_inv]
    linarith only [ih, h₂]

/-- The ratios of the scales of the shells below a cube are summable. -/
theorem sum_sqrt_scale_ratios_le (k l : ℤ) :
    ∑ i ∈ Finset.Ioc k l, Real.sqrt ((3 : ℝ) ^ i / (3 : ℝ) ^ l) ≤ 3 := by
  rcases le_or_gt k l with h | h
  · induction l, h using Int.leInduction with
    | base => simp
    | succ l hl ih =>
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hl, Finset.sum_insert (by simp),
        div_self (by positivity), Real.sqrt_one]
      have h₁ (i : ℤ) : Real.sqrt ((3 : ℝ) ^ i / (3 : ℝ) ^ (l + 1)) =
          (Real.sqrt 3)⁻¹ * Real.sqrt ((3 : ℝ) ^ i / (3 : ℝ) ^ l) := by
        rw [zpow_add_one₀ (by norm_num), ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num)]
        congr 1
        field_simp
      simp only [h₁, ← Finset.mul_sum]
      have h₂ : (Real.sqrt 3)⁻¹ ≤ 2 / 3 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      have h₃ := mul_le_mul h₂ ih (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by norm_num)
      linarith only [h₃]
  · rw [Finset.Ioc_eq_empty (by omega)]
    norm_num

/-- The entries of the band above the scale `l` vary at the scale `l`. -/
theorem shellBand_lipschitz {γ M₀ : ℝ} (hγ : 0 ≤ γ) (hM₀ : 0 ≤ M₀) {l m : ℤ} (hlm : l ≤ m)
    {ω : ℤ → ShellField d}
    (hω : ∀ i : ℤ, shellSize γ i Set.univ (ω i) ≤ ENNReal.ofReal M₀) (a c : Fin d) (x y : Vec d) :
    |shellBand ω l m x a c - shellBand ω l m y a c| ≤
      d * M₀ * (3 : ℝ) ^ (γ * (m : ℝ)) * ((3 : ℝ) ^ l)⁻¹ * ‖x - y‖ := by
  rcases shellBand_eq_sum ω hlm with ⟨-, h⟩ | h
  · rw [h, h, Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_sub_distrib]
    let G := (3 : ℝ) ^ (γ * (m : ℝ))
    have hG : 0 < G := by dsimp only [G]; positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun i ↦
      d * M₀ * G * ‖x - y‖ * ((3 : ℝ) ^ i)⁻¹) fun i hi ↦ ?_).trans ?_)
    · have hd : Differentiable ℝ fun y ↦ (ω i).val.1 y a c := by
        intro z
        have h' := (Matrix.entryLinearMap ℝ ℝ a c).toContinuousLinearMap.hasFDerivAt.comp z
          (ShellField.hasFDerivAt (ω i) z)
        exact h'.differentiableAt
      have him : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioc.1 hi).2
      refine (abs_sub_le_of_partials hd (C := M₀ * G * ((3 : ℝ) ^ i)⁻¹) (fun x e ↦
        ((shell_entry_bounds hM₀ (hω i) x a c e).2).trans ?_) x y).trans_eq (by ring)
      have : (3 : ℝ) ^ (γ * (i : ℝ)) ≤ G :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left him hγ)
      gcongr
    · rw [← Finset.mul_sum]
      have hs := (sum_inv_scales_le hlm).trans (sub_le_self _ (by positivity))
      refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  · rw [h, h, sub_self, abs_zero]
    positivity

/-- A mean over a cube of a function with a small oscillation. -/
theorem abs_sub_volumeAverage_le {P : TriadicCube d} {f : Vec d → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ x ∈ openCubeSet P, ∀ y ∈ openCubeSet P, |f x - f y| ≤ B) {x : Vec d}
    (hx : x ∈ openCubeSet P) : |f x - volumeAverage (openCubeSet P) f| ≤ B := by
  have hdom := compare_cube_domain (latticePt P.scale P.index) P.scale
  have hP : openCubeSet P = cube (latticePt P.scale P.index) P.scale := openCubeSet_eq_cube P
  have hfin : volume (openCubeSet P) < ⊤ := by rw [hP]; exact lt_top_iff_ne_top.2 hdom.2.2.1
  have hV : 0 < (volume (openCubeSet P)).toReal := by
    rw [volume_openCubeSet_toReal]; exact cubeVolume_pos P
  have hi : IntegrableOn f (openCubeSet P) := by
    refine (hf.continuousOn.integrableOn_compact (K := closure (openCubeSet P)) ?_).mono_set
      subset_closure
    rw [hP]
    exact hdom.1.isBoundedDomain.isBounded.isCompact_closure
  have hc : IntegrableOn (fun _ ↦ f x) (openCubeSet P) := integrableOn_const hfin.ne
  have h₁ : f x - volumeAverage (openCubeSet P) f = (volume (openCubeSet P)).toReal⁻¹ *
      ∫ y in openCubeSet P, (f x - f y) := by
    rw [integral_sub hc hi, setIntegral_const, smul_eq_mul, mul_sub, measureReal_def,
      inv_mul_cancel_left₀ hV.ne']
    rfl
  have h₂ := norm_setIntegral_le_of_norm_le_const hfin (f := fun y ↦ f x - f y) (C := B)
    fun y hy ↦ hB x hx y hy
  rw [Real.norm_eq_abs, measureReal_def] at h₂
  rw [h₁, abs_mul, abs_of_pos (inv_pos.2 hV), inv_mul_le_iff₀ hV, mul_comm _ B]
  exact h₂

/-- The sup norm of the difference of two points of a triadic cube. -/
theorem norm_sub_le_of_mem_openCubeSet {P : TriadicCube d} {x y : Vec d}
    (hx : x ∈ openCubeSet P) (hy : y ∈ openCubeSet P) : ‖x - y‖ ≤ (3 : ℝ) ^ P.scale := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have h₁ := hx i
  have h₂ := hy i
  rw [show cubeScaleFactor P = (3 : ℝ) ^ P.scale from rfl] at h₁ h₂
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

theorem HasHodgePair.mono {f : Vec d → Vec d} {B B' ρ : ℝ} (hf : HasHodgePair f B ρ) (hρ : 0 < ρ)
    (hB : B ≤ B') : HasHodgePair f B' ρ := by
  obtain ⟨φ, S, hφ, hS, hskew, hfe, hφs, hSs, hφ', hS'⟩ := hf
  have h₁ : B * ρ ≤ B' * ρ := mul_le_mul_of_nonneg_right hB hρ.le
  have h₂ : B / ρ ≤ B' / ρ := div_le_div_of_nonneg_right hB hρ.le
  exact ⟨φ, S, hφ, hS, hskew, hfe, hφs.mono h₁ hB, fun a b ↦ (hSs a b).mono h₁ hB,
    fun a ↦ (hφ' a).mono hB h₂, fun a b c ↦ (hS' a b c).mono hB h₂⟩

/-- The decomposition of the band above the cells of a layer. -/
theorem band_layerDecomposition [NeZero d] {γ M₀ : ℝ} (hγ : 0 ≤ γ) (hM₀ : 0 ≤ M₀)
    {ω : ℤ → ShellField d} (hgood : Cutoff.LowerTailGood ω)
    (hω : ∀ i : ℤ, shellSize γ i Set.univ (ω i) ≤ ENNReal.ofReal M₀)
    (hhodge : ∀ (i : ℤ) (c : Fin d), HasHodgePair (fun x b ↦ (ω i).val.1 x b c)
      (2 * (d + 1) ^ 2 * M₀ * (3 : ℝ) ^ (γ * (i : ℝ))) ((3 : ℝ) ^ i))
    (Q : TriadicCube d) (u : ℕ) {m : ℤ} (hm : Q.scale - u ≤ m) :
    LayerDecomposition Q u (fun P ↦ volumeAverageMat (openCubeSet P) (shellBand ω (Q.scale - u) m))
      (shellBand ω (Q.scale - u) m) (Finset.Ioc (Q.scale - u) (min Q.scale m)) (fun i ↦ (3 : ℝ) ^ i)
      (2 * (d + 1) ^ 2 * M₀ * (3 : ℝ) ^ (γ * (m : ℝ)))
      (matrixOperatorNorm (volumeAverageMat (openCubeSet Q) (shellBand ω (min Q.scale m) m)) +
        2 * (d + 1) ^ 2 * M₀ * (3 : ℝ) ^ (γ * (m : ℝ))) := by
  let k := Q.scale - u
  let l := min Q.scale m
  let G := (3 : ℝ) ^ (γ * (m : ℝ))
  let B := 2 * (d + 1) ^ 2 * M₀ * G
  have hG : 0 < G := by dsimp only [G]; positivity
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdB : d * M₀ * G ≤ B := by
    have : (d : ℝ) ≤ 2 * (d + 1) ^ 2 := by nlinarith only [hd₀]
    dsimp only [B]
    gcongr
  have hB : 0 ≤ B := le_trans (by positivity) hdB
  have hkl : k ≤ l := le_min (by dsimp only [k]; omega) hm
  have hlm : l ≤ m := min_le_right _ _
  have hcont (l : ℤ) (a c : Fin d) : Continuous fun x ↦ shellBand ω l m x a c :=
    (contDiff_shellBand ω l m a c).continuous
  have hlip {l : ℤ} (hl : l ≤ m) (a c : Fin d) (x y : Vec d) :
      |shellBand ω l m x a c - shellBand ω l m y a c| ≤ B * ((3 : ℝ) ^ l)⁻¹ * ‖x - y‖ :=
    (shellBand_lipschitz hγ hM₀ hl hω a c x y).trans (by gcongr)
  have hosc {P : TriadicCube d} (hP : P.scale ≤ m) (a c : Fin d) {x : Vec d}
      (hx : x ∈ openCubeSet P) :
      |shellBand ω P.scale m x a c -
        volumeAverageMat (openCubeSet P) (shellBand ω P.scale m) a c| ≤ B := by
    refine abs_sub_volumeAverage_le (hcont _ a c) (fun x hx y hy ↦ (hlip hP a c x y).trans ?_) hx
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_openCubeSet hx hy)
      (by positivity)).trans_eq ?_
    field_simp
  refine ⟨hcont _, fun P _ ↦ ?_, fun P hP a c x hx ↦ ?_, fun P hP a c x _ y _ ↦ ?_,
    fun i x ↦ ω i x, shellBand ω l m, fun x a c ↦ ?_, fun i hi c ↦ ?_, hcont _,
    fun P hP a c x hx ↦ ⟨?_, fun y _ ↦ ?_⟩⟩
  · exact matTranspose_volumeAverageMat_of_skew (isOpen_openCubeSet P).measurableSet
      (fun x _ ↦ matTranspose_shellBand ω _ _ x)
  · have hs : P.scale = k := scale_eq_sub_of_mem_descendantsAtDepth hP
    have h := hosc (hs.trans_le hm) a c hx
    rwa [hs] at h
  · rw [show P.scale = k from scale_eq_sub_of_mem_descendantsAtDepth hP]
    exact hlip hm a c x y
  · have hsplit : shellBand ω k m x = shellBand ω k l x + shellBand ω l m x := by
      simp only [shellBand]; abel
    change shellBand ω k m x a c = _
    rw [hsplit, Matrix.add_apply]
    congr 1
    simp only [shellBand, cutoffSum, dite_eq_left hgood]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hgood⟩ hkl,
      Cutoff.finiteShellIncrement_apply, Matrix.sum_apply]
    rfl
  · refine (hhodge i c).mono (by positivity) ?_
    have him : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioc.1 hi).2.trans hlm
    have : (3 : ℝ) ^ (γ * (i : ℝ)) ≤ G :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left him hγ)
    gcongr
  · have hxQ := openCubeSet_subset_of_mem_descendantsAtDepth hP hx
    have hR : |shellBand ω l m x a c -
        volumeAverageMat (openCubeSet Q) (shellBand ω l m) a c| ≤ B := by
      rcases le_total Q.scale m with h | h
      · rw [show l = Q.scale from min_eq_left h]
        exact hosc h a c hxQ
      · have h₀ : shellBand ω l m = fun _ ↦ 0 := by
          funext x
          rw [show l = m from min_eq_right h, shellBand, sub_self]
        rw [h₀]
        simpa [volumeAverageMat, volumeAverage] using hB
    have hmean := abs_entry_le_matrixOperatorNorm
      (volumeAverageMat (openCubeSet Q) (shellBand ω l m)) a c
    have h := abs_sub_abs_le_abs_sub (shellBand ω l m x a c)
      (volumeAverageMat (openCubeSet Q) (shellBand ω l m) a c)
    change |shellBand ω l m x a c| ≤ _ + B
    linarith only [h, hR, hmean]
  · refine (hlip hlm a c x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hA : B ≤ matrixOperatorNorm (volumeAverageMat (openCubeSet Q) (shellBand ω l m)) + B :=
      le_add_of_nonneg_left (matrixOperatorNorm_nonneg _)
    have hs : P.scale ≤ l := (scale_eq_sub_of_mem_descendantsAtDepth hP).trans_le hkl
    exact mul_le_mul hA (inv_anti₀ (by positivity) (zpow_le_zpow_right₀ (by norm_num) hs))
      (by positivity) (hB.trans hA)

/-- The error of a cell for the field at a larger cutoff, centred by the mean of the band. -/
theorem centredError_band_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C g : ℝ, 1 ≤ C ∧ 0 < g ∧ ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ g →
      M.gamma ≤ 1 / 4 → ∀ {M₀ : ℝ}, 0 ≤ M₀ → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      (∀ i : ℤ, shellSize M.gamma i Set.univ (ω i) ≤ ENNReal.ofReal M₀) →
      ∀ (P : TriadicCube d) (m : ℤ), P.scale ≤ m →
      let E := homogErrorS (1 / 32) 1 (latticePt P.scale P.index) P.scale
        (coeffField M.nu P.scale ω).toFun (sigmaBar M P.scale)
      centredError (coeffField M.nu m ω).toFun (sigmaBar M P.scale)
          (fun P' ↦ volumeAverageMat (openCubeSet P') (shellBand ω P.scale m)) P ≤
        C * (1 + E + C * M₀ * Real.sqrt M.gamma) ^ 2 * (E + C * M₀ * Real.sqrt M.gamma) := by
  obtain ⟨Cσ, g, -, hg, hcomp⟩ := sigmaBar_root_bounds d hc
  obtain ⟨C₀, hC₀, hpert⟩ := exists_homogErrorS_add_smooth_skew_le d hd
  let J := 2 * (Real.sqrt cstar)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let C := max 1 (max (32 * C₀) (2 * J))
  have hC : 1 ≤ C := le_max_left _ _
  have hC₁ : 32 * C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : 2 * J ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, g, hC, hg, ?_⟩
  intro M hM hMg hγ₁ M₀ hM₀ ω hgood hω P m hPm E
  have hγ : 0 < M.gamma := M.shellPrefix.gamma_pos
  let x := latticePt P.scale P.index
  let U := cube x P.scale
  let K := shellBand ω P.scale m
  let σ := sigmaBar M P.scale
  have hσ : 0 < σ := (Annealed.sigmaBar M P.scale).2
  have hU : openCubeSet P = U := openCubeSet_eq_cube P
  have hdom := (compare_cube_domain x P.scale).1
  have h₁ : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hK : IsSkewW2Infty U K := by
    have he : K = fun y ↦ coeffField M.nu m ω y - coeffField M.nu P.scale ω y := funext fun y ↦ by
      rw [coeffField_eq_add_shellBand M.nu ω P.scale m y]; abel
    rw [he]
    exact rootNear_isSkewW2Infty M.nu m P.scale ω hdom.convex hdom.isBoundedDomain.isBounded
  have hb : centredField (coeffField M.nu m ω).toFun (volumeAverageMat (openCubeSet P) K) =
      fun y ↦ (coeffField M.nu P.scale ω).toFun y + (K y - volumeAverageMat U K) := by
    funext y
    change coeffField M.nu m ω y - _ = coeffField M.nu P.scale ω y + _
    rw [coeffField_eq_add_shellBand M.nu ω P.scale m y, hU]
    abel
  have hell : IsUniformlyElliptic U
      (fun y ↦ (coeffField M.nu P.scale ω).toFun y + (K y - volumeAverageMat U K)) := by
    have hm := coeffField_isUniformlyElliptic M.nu_pos m ω hdom.isBoundedDomain.isBounded
    have hfin : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 (compare_cube_domain _ _).2.2.1
    have hskew := matTranspose_volumeAverageMat_of_skew hdom.isOpen.measurableSet hK.1
    have h := hm.add_constant_skew (H := -volumeAverageMat U K) (by
      change (-volumeAverageMat U K).transpose = -(-volumeAverageMat U K)
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg hskew)
    rw [← hb, hU]
    have he : centredField (coeffField M.nu m ω).toFun (volumeAverageMat U K) =
        fun x ↦ (coeffField M.nu m ω).toFun x + -volumeAverageMat U K :=
      funext fun x ↦ sub_eq_add_neg _ _
    rwa [he]
  let V : Window d := ⟨⟨1, h₁⟩, x, P.scale, fun i ↦ 9 * P.index i, by
    funext i
    have he : (3 : ℝ) ^ (P.scale - 2) * 9 = (3 : ℝ) ^ P.scale := by
      rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
    simp only [x, latticePt, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat,
      ← mul_assoc, he]⟩
  have hUV : U ⊆ V.nbhd (rhoC d + 1) := by
    intro y hy
    refine ⟨y, by change y ∈ rotCube 1 x P.scale; rwa [compare_rotCube_one], ?_⟩
    have hdim : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_neZero d
    change vecNorm (y - y) < _
    rw [sub_self]
    simp only [vecNorm, WithLp.toLp_zero, norm_zero]
    dsimp only [V]
    unfold rhoC rho2
    positivity
  have hsize : (skewSize σ P.scale U K).toReal ≤ C * M₀ * Real.sqrt M.gamma := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (band_skewSize_le V
      (show V.scale ≤ m from hPm) hσ hγ hγ₁ hM₀ hdom.isOpen.measurableSet hUV ω hgood hω)).trans ?_
    have hσk := (hcomp M hM hMg P.scale P.scale le_rfl).1
    calc
      _ = 2 * (σ⁻¹ * (3 : ℝ) ^ (M.gamma * (P.scale : ℝ))) * M₀ := by dsimp only [V]; ring
      _ ≤ 2 * (J * Real.sqrt M.gamma) * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσk (by norm_num)) hM₀
      _ = 2 * J * M₀ * Real.sqrt M.gamma := by ring
      _ ≤ _ := by gcongr
  have h := hpert x P.scale (1 / 32) σ (by norm_num) le_rfl hσ _ K
    (coeffField_isUniformlyElliptic M.nu_pos P.scale ω hdom.isBoundedDomain.isBounded) hK hell
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hv : 0 ≤ (skewSize σ P.scale U K).toReal := ENNReal.toReal_nonneg
  change homogErrorS (1 / 32) 1 x P.scale (centredField _ (volumeAverageMat (openCubeSet P) K)) σ ≤ _
  rw [hb]
  refine h.trans ?_
  change C₀ * (1 / 32 : ℝ)⁻¹ * (1 + E + (skewSize σ P.scale U K).toReal) ^ 2 *
    (E + (skewSize σ P.scale U K).toReal) ≤ _
  have hC' : C₀ * (1 / 32 : ℝ)⁻¹ ≤ C := by norm_num; linarith only [hC₁]
  gcongr

end QuenchedIntermittency
