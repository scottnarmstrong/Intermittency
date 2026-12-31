module

public import AnomalousScaling.Prelim.Shell.Zero
public import AnomalousScaling.Model.Core.Cubes
import AnomalousScaling.Prelim.Shell.Dilation
import AnomalousScaling.Prelim.Shell.ScaleLaw
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import Mathlib.MeasureTheory.Measure.OpenPos
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation

/-!
# One-shell gradient bounds

AZ Lemma 5.9(a), sections/05-preliminaries.tex:469–476. Dilation and
the shell marginal law reduce the three sub-Gaussian bounds to shell zero.
-/

public section

open Homogenization Book.Ch02 MeasureTheory ProbabilityTheory DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Real

namespace AnomalousScaling.Prelim.Shell

open AnomalousScaling.SubGaussian

private theorem shell_axisCube_eq_cube {d : ℕ} (b : Vec d) (l : ℤ) :
    cube b l = axisCube (b - fun _ ↦ (3 : ℝ) ^ l / 2) ((3 : ℝ) ^ l) := by
  ext x
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
  constructor
  · intro hx i _
    have hi := hx i
    change -(1 / 2 : ℝ) * (3 : ℝ) ^ l < -b i + x i ∧
      -b i + x i < 1 / 2 * (3 : ℝ) ^ l at hi
    change b i - (3 : ℝ) ^ l / 2 < x i ∧ x i < b i - (3 : ℝ) ^ l / 2 + (3 : ℝ) ^ l
    constructor <;> linarith only [hi.1, hi.2]
  · intro hx i
    have hi := hx i (Set.mem_univ i)
    change b i - (3 : ℝ) ^ l / 2 < x i ∧ x i < b i - (3 : ℝ) ^ l / 2 + (3 : ℝ) ^ l at hi
    change -(1 / 2 : ℝ) * (3 : ℝ) ^ l < -b i + x i ∧
      -b i + x i < 1 / 2 * (3 : ℝ) ^ l
    constructor <;> linarith only [hi.1, hi.2]

private theorem shell_cube_dilate {d : ℕ} (b : Vec d) (l k : ℤ) :
    cube b l = (3 : ℝ) ^ k • cube (((3 : ℝ) ^ k)⁻¹ • b) (l - k) := by
  let r := (3 : ℝ) ^ k
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hscale : r * (3 : ℝ) ^ (l - k) = (3 : ℝ) ^ l := by
    rw [show r = (3 : ℝ) ^ k from rfl, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  rw [shell_axisCube_eq_cube, shell_axisCube_eq_cube]
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have hh (i : Fin d) : r * (r⁻¹ * b i - (3 : ℝ) ^ (l - k) / 2) =
      b i - (3 : ℝ) ^ l / 2 := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, ← mul_div_assoc, hscale]
  constructor
  · intro hx i _
    have hi := hx i (Set.mem_univ i)
    change b i - (3 : ℝ) ^ l / 2 < x i ∧ x i < b i - (3 : ℝ) ^ l / 2 + (3 : ℝ) ^ l at hi
    change r⁻¹ * b i - (3 : ℝ) ^ (l - k) / 2 < r⁻¹ * x i ∧
      r⁻¹ * x i < r⁻¹ * b i - (3 : ℝ) ^ (l - k) / 2 + (3 : ℝ) ^ (l - k)
    rw [← mul_lt_mul_iff_right₀ hr, ← mul_lt_mul_iff_right₀ hr (b := r⁻¹ * x i),
      mul_add, hh, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, hscale]
    exact hi
  · intro hx i _
    have hi := hx i (Set.mem_univ i)
    change r⁻¹ * b i - (3 : ℝ) ^ (l - k) / 2 < r⁻¹ * x i ∧
      r⁻¹ * x i < r⁻¹ * b i - (3 : ℝ) ^ (l - k) / 2 + (3 : ℝ) ^ (l - k) at hi
    rw [← mul_lt_mul_iff_right₀ hr, ← mul_lt_mul_iff_right₀ hr (b := r⁻¹ * x i),
      mul_add, hh, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, hscale] at hi
    exact hi

private theorem memVectorL2_shellForcing {d : ℕ} {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) (j : ShellField d) (ξ : Vec d) :
    MemVectorL2 U (fun x ↦ matVecMul (j x) ξ) := by
  let _ : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hc : Continuous (fun x : Vec d ↦ matVecMul (j x) ξ) := by
    refine continuous_pi fun i ↦ ?_
    unfold matVecMul
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i).comp j.1.1.continuous)).mul continuous_const
  obtain ⟨B, hB⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable B
    (ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet hB))

private theorem shell_log_side_bound (n : ℤ) :
    √(1 + Real.log (1 + (3 : ℝ) ^ n)) ≤ 2 * √(1 + max (n : ℝ) 0) := by
  have h3 : 0 < (3 : ℝ) := by norm_num
  have hn := zpow_pos h3 n
  have hl3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos h3
    linarith only [h]
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hlog : Real.log (1 + (3 : ℝ) ^ n) ≤ 1 + 2 * max (n : ℝ) 0 := by
    by_cases h : 0 ≤ n
    · have hp : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_zpow₀ (by norm_num) h
      have hh := Real.log_le_log (by linarith only [hn] : (0 : ℝ) < 1 + (3 : ℝ) ^ n)
        (show 1 + (3 : ℝ) ^ n ≤ 2 * (3 : ℝ) ^ n by linarith)
      rw [Real.log_mul (by norm_num) hn.ne', Real.log_zpow] at hh
      have h' : (0 : ℝ) ≤ n := by exact_mod_cast h
      rw [max_eq_left h']
      linarith only [hh, hl2, mul_le_mul_of_nonneg_left hl3 h']
    · have hp : (3 : ℝ) ^ n ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (le_of_not_ge h)
      have hh := Real.log_le_log (by linarith only [hn] : (0 : ℝ) < 1 + (3 : ℝ) ^ n)
        (show 1 + (3 : ℝ) ^ n ≤ 2 by linarith)
      linarith only [hh, hl2, le_max_right (n : ℝ) 0]
  have he : 2 * √(1 + max (n : ℝ) 0) = √(4 * (1 + max (n : ℝ) 0)) := by
    rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [he]
  apply Real.sqrt_le_sqrt
  linarith only [hlog, le_max_right (n : ℝ) 0]

/-- Point, increment, and supremum bounds for the continuous gradient
representative of the Dirichlet solution forced by shell k. -/
theorem exists_shellGradient (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k l : ℤ) (b ξ : Vec d), vecNorm ξ = 1 →
      let U := cube b l
      let aId : IsUniformlyElliptic U (fun _ ↦ 1) :=
        by simpa only [one_smul] using (AnomalousScaling.const_isUniformlyElliptic (σ := 1) one_pos U)
      ∃ (f : (ℤ → ShellField d) → VectorL2 U) (G : (ℤ → ShellField d) → Vec d → Vec d),
        (∀ sample, f sample =ᵐ[volume.restrict U] fun x ↦ matVecMul (sample k x) ξ) ∧
        (∀ sample, ContinuousOn (G sample) U ∧ G sample =ᵐ[volume.restrict U]
          solutionGrad U (cube_isDomain b l) (fun _ ↦ 1) aId 0 (f sample)) ∧
        (∀ x ∈ U, Measurable (fun sample ↦ G sample x) ∧
          psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x)) M.P.toMeasure ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ))) ∧
          ∀ y ∈ U, let r := ((3 : ℝ) ^ k)⁻¹ * euclideanDist x y
            psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x - G sample y)) M.P.toMeasure ≤
              ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * r * (1 + log⁺ r⁻¹)) ∧
            ∀ L : ℤ, L ≤ k → r ≤ √(d : ℝ) * (3 : ℝ) ^ (L - k) →
              psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x - G sample y)) M.P.toMeasure ≤
                ENNReal.ofReal (2 * √(d : ℝ) * C * (3 : ℝ) ^ (γ * (k : ℝ)) *
                  (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L)))) ∧
        (∀ sample, BddAbove (Set.range fun x : U ↦ ‖HilbertVec.ofVec (G sample x.val)‖)) ∧
        Measurable (fun sample ↦ ⨆ x : U, ‖HilbertVec.ofVec (G sample x.val)‖) ∧
        psi2Norm (fun sample ↦ ⨆ x : U, ‖HilbertVec.ofVec (G sample x.val)‖) M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * √(1 + max ((l - k : ℤ) : ℝ) 0)) := by
  classical
  obtain ⟨C₀, hC₀, hzero⟩ := exists_shellZero_gradient d
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro M γ cstar hM k l b ξ hξ U aId
  have hγ := hM.1
  let r := (3 : ℝ) ^ k
  let a := (3 : ℝ) ^ (γ * (k : ℝ))
  have hr : 0 < r := zpow_pos (by norm_num) _
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  let b₀ := r⁻¹ • b
  let S := (3 : ℝ) ^ (l - k)
  let W := cube b₀ (l - k)
  have hWd := cube_isDomain b₀ (l - k)
  have hUd := cube_isDomain b l
  have hWa : W = axisCube (b₀ - fun _ ↦ S / 2) S := shell_axisCube_eq_cube b₀ (l - k)
  have hV : U = r • W := shell_cube_dilate b l k
  have hWc : IsOpenBoundedConvexDomain W :=
    hWa.symm ▸ isOpenBoundedConvexDomain_axisCube _ _
  have hUc : IsOpenBoundedConvexDomain U := by
    change IsOpenBoundedConvexDomain (cube b l)
    rw [shell_axisCube_eq_cube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  have aW : IsUniformlyElliptic W (fun _ ↦ 1) := by
    simpa only [one_smul] using (AnomalousScaling.const_isUniformlyElliptic (σ := 1) one_pos W)
  let f₀ (sample : ℤ → ShellField d) : HilbertVectorL2 W :=
    toHilbertVectorL2OfVecField (memVectorL2_shellForcing hWd.2.1 (sample 0) ξ)
  have hf₀ (sample : ℤ → ShellField d) : f₀ sample =ᵐ[volume.restrict W]
      fun x ↦ HilbertVec.ofVec (matVecMul (sample 0 x) ξ) := coeFn_toHilbertVectorL2OfVecField _
  have hbase := hzero M γ cstar hM (b₀ - fun _ ↦ S / 2) ξ S (zpow_pos (by norm_num) _) hξ
  rw [← hWa] at hbase
  obtain ⟨G₀, hG₀, hpoint, hbd₀, hSupM, hSup⟩ := hbase hWd aW f₀ hf₀
  let D (j : ShellField d) : ℤ → ShellField d := fun _ ↦ j
  let N (sample : ℤ → ShellField d) := ShellField.rescale a⁻¹ r (sample k)
  have hD : Measurable D := Measurable.of_eval fun _ ↦ measurable_id
  have hN : Measurable N := (ShellField.continuous_rescale _ _).measurable.comp
    (ShellField.measurable_shellCoordinate k)
  have hNlaw : Measure.map N M.P.toMeasure =
      Measure.map (fun sample : ℤ → ShellField d ↦ sample 0) M.P.toMeasure := by
    dsimp only [N, a, r]
    rw [← hγ]
    exact map_normalizedShell_eq_zero M k
  have hdepend (sample : ℤ → ShellField d) (x : Vec d) (hx : x ∈ W) :
      G₀ (D (sample 0)) x = G₀ sample x := by
    have hf' : f₀ (D (sample 0)) = f₀ sample :=
      Lp.ext ((hf₀ (D (sample 0))).trans (hf₀ sample).symm)
    have he := (hG₀ (D (sample 0))).2
    rw [hf'] at he
    exact Measure.eqOn_open_of_ae_eq (he.trans (hG₀ sample).2.symm) hWd.1
      (hG₀ (D (sample 0))).1 (hG₀ sample).1 hx
  let e (x : Vec d) := r⁻¹ • x
  have he (x : Vec d) : x ∈ U ↔ e x ∈ W := by
    rw [hV, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have he' (y : Vec d) : r • y ∈ U ↔ y ∈ W := by
    rw [he]
    change r⁻¹ • r • y ∈ W ↔ _
    rw [inv_smul_smul₀ hr.ne']
  let G (sample : ℤ → ShellField d) (x : Vec d) := a • G₀ (D (N sample)) (e x)
  let f (sample : ℤ → ShellField d) : VectorL2 U :=
    toVectorL2 (memVectorL2_shellForcing hUd.2.1 (sample k) ξ)
  have hf (sample : ℤ → ShellField d) : f sample =ᵐ[volume.restrict U]
      fun x ↦ matVecMul (sample k x) ξ := coeFn_toVectorL2 _
  have hq : Measure.QuasiMeasurePreserving e (volume.restrict U) (volume.restrict W) := by
    refine ⟨measurable_const_smul _, ?_⟩
    change Measure.map (fun x : Vec d ↦ r⁻¹ • x) (volume.restrict U) ≪ volume.restrict W
    rw [map_smul_volume_restrict (inv_pos.2 hr), hV, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact Measure.smul_absolutelyContinuous
  have hGrep (sample : ℤ → ShellField d) :
      G sample =ᵐ[volume.restrict U] solutionGrad U hUd (fun _ ↦ 1) aId 0 (f sample) := by
    let j := D (N sample)
    let v := hilbertVectorL2ToVectorL2 (f₀ j)
    have hv : v =ᵐ[volume.restrict W] fun y ↦ matVecMul (N sample y) ξ := by
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (f₀ j), hf₀ j] with y h1 h2
      rw [h1, h2, HilbertVec.toVec_ofVec]
    have hforcing : ∀ᵐ x ∂volume.restrict U, f sample x = a • v (r⁻¹ • x) := by
      filter_upwards [hf sample, hq.ae hv] with x h1 h2
      change v (r⁻¹ • x) = matVecMul (N sample (r⁻¹ • x)) ξ at h2
      rw [h1, h2]
      change matVecMul (sample k x) ξ =
        a • matVecMul (a⁻¹ • sample k (r • (r⁻¹ • x))) ξ
      rw [smul_inv_smul₀ hr.ne', smul_matVecMul, smul_inv_smul₀ ha.ne']
    have hW' : W = r⁻¹ • U := by
      rw [hV, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hdil := solutionGrad_id_dilation (inv_pos.2 hr) a hW'
      hUc hWc hUd hWd aId aW (f sample) v hforcing
    have hh : G sample =ᵐ[volume.restrict U]
        fun x ↦ a • solutionGrad W hWd (fun _ ↦ 1) aW 0 v (r⁻¹ • x) :=
      (hq.ae (hG₀ j).2).mono fun _ hx ↦ congrArg (a • ·) hx
    exact hh.trans (Filter.EventuallyEq.symm hdil)
  have hec : Continuous e := by
    dsimp only [e]
    fun_prop
  have hGc (sample : ℤ → ShellField d) : ContinuousOn (G sample) U := by
    change ContinuousOn (fun x ↦ a • G₀ (D (N sample)) (e x)) U
    exact (continuousOn_const (c := a)).smul
      ((hG₀ (D (N sample))).1.comp hec.continuousOn (fun x hx ↦ (he x).1 hx))
  have hGm (x : Vec d) (hx : x ∈ U) : Measurable (fun sample ↦ G sample x) :=
    (((hpoint (e x) ((he x).1 hx)).1.comp hD).comp hN).const_smul a
  have hlaw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      (Y : (ℤ → ShellField d) → E) (hm : Measurable Y)
      (hY : ∀ sample, Y (D (sample 0)) = Y sample) :
      psi2Norm (fun sample ↦ a • Y (D (N sample))) M.P.toMeasure =
        ENNReal.ofReal a * psi2Norm Y M.P.toMeasure := by
    rw [psi2Norm_const_smul, abs_of_pos ha]
    have h := psi2Norm_comp_eq_of_map_eq hN ShellField.measurable_zeroShellMap hNlaw (hm.comp hD)
    change psi2Norm (fun sample ↦ Y (D (N sample))) M.P.toMeasure =
      psi2Norm (fun sample ↦ Y (D (sample 0))) M.P.toMeasure at h
    simp only [hY] at h
    rw [h]
  have hDist (x y : Vec d) : euclideanDist (e x) (e y) = r⁻¹ * euclideanDist x y := by
    change euclideanNorm (r⁻¹ • x - r⁻¹ • y) = _
    rw [← smul_sub, euclideanNorm_smul, abs_of_pos (inv_pos.2 hr)]
    rfl
  have hP (x : Vec d) (hx : x ∈ U) :
      psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x)) M.P.toMeasure ≤
        ENNReal.ofReal (2 * C₀ * a) := by
    let Y (sample : ℤ → ShellField d) := HilbertVec.ofVec (G₀ sample (e x))
    have hm : Measurable Y := (HilbertVec.ofVecL d).continuous.measurable.comp
      (hpoint _ ((he x).1 hx)).1
    change psi2Norm (fun sample ↦ a • Y (D (N sample))) M.P.toMeasure ≤ _
    rw [hlaw Y hm (fun sample ↦ congrArg HilbertVec.ofVec (hdepend sample _ ((he x).1 hx)))]
    refine (mul_le_mul_right (hpoint _ ((he x).1 hx)).2.1 _).trans ?_
    rw [← ENNReal.ofReal_mul ha.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg ha.le hC₀.le])
  have hI (x y : Vec d) (hx : x ∈ U) (hy : y ∈ U) :
      psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x - G sample y)) M.P.toMeasure ≤
        ENNReal.ofReal (2 * C₀ * a * (r⁻¹ * euclideanDist x y) *
          (1 + log⁺ (r⁻¹ * euclideanDist x y)⁻¹)) := by
    let Y (sample : ℤ → ShellField d) := HilbertVec.ofVec (G₀ sample (e x) - G₀ sample (e y))
    have hm : Measurable Y := (HilbertVec.ofVecL d).continuous.measurable.comp
      ((hpoint _ ((he x).1 hx)).1.sub (hpoint _ ((he y).1 hy)).1)
    have heq : (fun sample ↦ HilbertVec.ofVec (G sample x - G sample y)) =
        fun sample ↦ a • Y (D (N sample)) := by
      funext sample
      change (HilbertVec.ofVecL d)
        (a • G₀ (D (N sample)) (e x) - a • G₀ (D (N sample)) (e y)) = _
      rw [← smul_sub, map_smul]
      rfl
    rw [heq, hlaw Y hm (fun sample ↦ by
      dsimp only [Y]
      rw [hdepend sample _ ((he x).1 hx), hdepend sample _ ((he y).1 hy)])]
    have h := (hpoint _ ((he x).1 hx)).2.2 _ ((he y).1 hy)
    dsimp only at h
    rw [hDist] at h
    refine (mul_le_mul_right h _).trans ?_
    rw [← ENNReal.ofReal_mul ha.le]
    exact ENNReal.ofReal_le_ofReal (by
      have hpos : 0 ≤ a * C₀ * (r⁻¹ * euclideanDist x y) *
          (1 + log⁺ (r⁻¹ * euclideanDist x y)⁻¹) :=
        mul_nonneg (mul_nonneg (mul_nonneg ha.le hC₀.le)
          (mul_nonneg (inv_nonneg.2 hr.le) (euclideanDist_nonneg _ _)))
          (add_nonneg zero_le_one Real.posLog_nonneg)
      linarith only [hpos])
  let Y (sample : ℤ → ShellField d) := ⨆ y : W, ‖HilbertVec.ofVec (G₀ sample y.val)‖
  have hH (sample : ℤ → ShellField d) (x : U) :
      ‖HilbertVec.ofVec (G sample x.val)‖ = a * ‖HilbertVec.ofVec (G₀ (D (N sample)) (e x.val))‖ := by
    change ‖(HilbertVec.ofVecL d) (a • G₀ (D (N sample)) (e x.val))‖ = _
    rw [map_smul, norm_smul, Real.norm_of_nonneg ha.le]
    rfl
  have hbd (sample : ℤ → ShellField d) :
      BddAbove (Set.range fun x : U ↦ ‖HilbertVec.ofVec (G sample x.val)‖) := by
    refine ⟨a * Y (D (N sample)), Set.forall_mem_range.2 fun x ↦ ?_⟩
    rw [hH]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (hbd₀ (D (N sample))) ⟨e x.val, (he x.val).1 x.property⟩) ha.le
  let _ : Nonempty U := hUd.2.2.to_subtype
  let _ : Nonempty W := hWd.2.2.to_subtype
  have hsupEq (sample : ℤ → ShellField d) :
      (⨆ x : U, ‖HilbertVec.ofVec (G sample x.val)‖) = a * Y (D (N sample)) := by
    refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
    · rw [hH]
      exact mul_le_mul_of_nonneg_left
        (le_ciSup (hbd₀ (D (N sample))) ⟨e x.val, (he x.val).1 x.property⟩) ha.le
    · rw [← le_div_iff₀' ha]
      apply ciSup_le
      intro y
      apply (le_div_iff₀' ha).2
      have h := le_ciSup (hbd sample) (⟨r • y.val, (he' y.val).2 y.property⟩ : U)
      rw [hH] at h
      change a * ‖HilbertVec.ofVec (G₀ (D (N sample)) (r⁻¹ • r • y.val))‖ ≤ _ at h
      rwa [inv_smul_smul₀ hr.ne'] at h
  refine ⟨f, G, hf, fun sample ↦ ⟨hGc sample, hGrep sample⟩,
    fun x hx ↦ ⟨hGm x hx, hP x hx, fun y hy ↦ ⟨hI x y hx hy, ?_⟩⟩, hbd, ?_, ?_⟩
  · intro L hL hdist
    refine (hI x y hx hy).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnon := mul_nonneg (inv_nonneg.2 hr.le) (euclideanDist_nonneg x y)
    have h := mul_le_mul_of_nonneg_left (shellModulus_le_scaleGap d hL hnon hdist)
      (show 0 ≤ 2 * C₀ * a by positivity)
    convert h using 1 <;> dsimp only [r, a] <;> ring
  · rw [funext hsupEq]
    exact (hSupM.comp (hD.comp hN)).const_mul a
  · rw [funext hsupEq]
    change psi2Norm (fun sample ↦ a • Y (D (N sample))) M.P.toMeasure ≤ _
    rw [hlaw Y hSupM (fun sample ↦ by
      dsimp only [Y]
      congr 1
      funext y
      rw [hdepend sample _ y.property])]
    refine (mul_le_mul_right hSup _).trans ?_
    rw [← ENNReal.ofReal_mul ha.le]
    exact ENNReal.ofReal_le_ofReal (by
      have h := mul_le_mul_of_nonneg_left (shell_log_side_bound (l - k)) (mul_nonneg ha.le hC₀.le)
      change a * (C₀ * √(1 + Real.log (1 + S))) ≤ _
      convert h using 1 <;> ring)

end AnomalousScaling.Prelim.Shell
