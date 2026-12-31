module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Model.Meas.Pullback
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Frozen.neZero_of_model
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section5.Support.CoefficientLocalMeasurable
import Algsuperdiff.Section5.Support.ZeroTraceBoundary
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import AZCondensed.Maximal.FunctionB2.CoefficientTransport
import AZCondensed.Maximal.FunctionA.PairScaling
import AZCondensed.Maximal.Recursion2.Readout
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Topology.Semicontinuity.Basic

/-! Local measurability of the normalized supremum in (6.18). -/

public section

open MeasureTheory Homogenization Filter Set DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Book.Ch02 (vecNorm)
open scoped ENNReal Topology Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem maximal_forcing_memLp_top (M : ABKModel d) (y : Vec d) (j : ℤ)
    (g : VectorL2 (cube y j)) (hg : sizeDelta M j (cube y j) g ≠ ⊤) :
    MemLp (fun x ↦ g x) ⊤ (volume.restrict (cube y j)) := by
  let U := cube y j
  have hσ := (Annealed.sigmaBar M j).2
  have hH : holderHalfSeminorm U g < ⊤ := by
    by_contra! h
    apply hg
    unfold sizeDelta
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
  obtain ⟨f, hf⟩ := iInf_lt_iff.mp hH
  obtain ⟨hfg, hf⟩ := iInf_lt_iff.mp hf
  let S : ℝ≥0∞ := ⨆ x ∈ U, ⨆ z ∈ U, ⨆ _ : x ≠ z,
    ENNReal.ofReal (vecNorm (f x - f z) / vecNorm (x - z) ^ (1 / 2 : ℝ))
  have hS : S < ⊤ := hf
  have hy : y ∈ U := Prelim.mem_cube_iff_coord.2 fun i ↦ by
    rw [sub_self, abs_zero]; positivity
  let R : ℝ := Real.sqrt d * ((3 : ℝ) ^ j / 2)
  refine memLp_top_of_bound (Lp.aestronglyMeasurable g)
    (‖f y‖ + S.toReal * R ^ (1 / 2 : ℝ)) ?_
  filter_upwards [hfg, ae_restrict_mem (Model.cube_isDomain y j).1.measurableSet] with x hx hxU
  change f x = g x at hx
  rw [← hx]
  by_cases hxy : x = y
  · rw [hxy]
    exact le_add_of_nonneg_right (by positivity)
  have hdist : ‖x - y‖ ≤ (3 : ℝ) ^ j / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    simpa only [Pi.sub_apply, Real.norm_eq_abs, div_eq_mul_inv, one_mul, mul_one, mul_comm _ (2 : ℝ)⁻¹] using
      (Prelim.mem_cube_iff_coord.1 hxU i).le
  have hdist' : vecNorm (x - y) ≤ R :=
    (vecNorm_le_sqrt_dim_mul_norm _).trans
      (mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg _))
  have hb : ENNReal.ofReal (vecNorm (f x - f y) / vecNorm (x - y) ^ (1 / 2 : ℝ)) ≤ S :=
    le_iSup_of_le x (le_iSup_of_le hxU (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  have hb' := ENNReal.toReal_mono hS.ne hb
  have ht : 0 < vecNorm (x - y) ^ (1 / 2 : ℝ) := by
    refine Real.rpow_pos_of_pos (norm_pos_iff.mpr ?_) _
    intro hz
    exact hxy (sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp hz))
  rw [ENNReal.toReal_ofReal (div_nonneg (Book.Ch02.vecNorm_nonneg _) ht.le)] at hb'
  calc
    ‖f x‖ ≤ ‖f y‖ + ‖f x - f y‖ := by
      simpa only [sub_add_cancel, add_comm ‖f y‖] using norm_add_le (f x - f y) (f y)
    _ ≤ _ := add_le_add le_rfl
      ((Algsuperdiff.Section3.Provider.Diffusivity.Corrector.norm_le_vecNorm _).trans (((div_le_iff₀ ht).mp hb').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Book.Ch02.vecNorm_nonneg _)
          hdist' (by norm_num)) ENNReal.toReal_nonneg)))

private theorem maximal_scaled_point (U : Set (Vec d)) (hU : IsOpen U)
    (w : H1Function U) (t : ℝ) {f : Vec d → ℝ} (hc : ContinuousOn f U)
    (hf : f =ᵐ[volume.restrict U] w.toFun) :
    EqOn (shrinkingAverageLimit (t • w).toFun) (fun x ↦ t * f x) U := by
  intro x hx
  obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.1 hU x hx
  have hsub := (euclideanBall_subset_metricBall hs).trans hb
  exact shrinkingAverageLimit_eq_of_local hs ((continuousOn_const.mul hc).mono hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub (hf.fun_comp (t * ·)))

/-- The supremum over normalized pairs is measurable in the shells
restricted to the observation cube through the cutoff. -/
theorem measurable_maximalAverage_local (M : ABKModel d)
    (n j : ℤ) (hj : n + 2 ≤ j) (p : ℝ) (hp : 0 < p)
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n) (z : Fin d → ℤ) :
    let y := triadicLatticePoint (j - 2) z
    Measurable[Model.localShellSigma M j (cube y j)] (maximalAverage M n e' obs p j z) := by
  let : NeZero d := neZero_of_model M
  have hd := M.shellPrefix.dimension
  intro y
  let U := cube y j
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain y j).2.1.measure_lt_top.ne
  let E := ↥(ellipticCube M.nu y j)
  let A (b : E) := extendCoeff y j b.1
  let T (u : H1Function U) := (ENNReal.ofReal (observationAverage n e' obs p y j
    (shrinkingAverageLimit u.toFun) u.grad)) ^ (1 / p)
  let F (b : E) :=
    ⨆ (u : H1Function U) (g : VectorL2 U) (_ : IsNormalizedPair M j U (A b) u g), T u
  have hF : LowerSemicontinuous F := by
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ IsSeqClosed.isClosed ?_
    intro b a hb hba
    change F a ≤ c
    refine iSup_le fun u ↦ iSup_le fun g ↦ iSup_le fun hu ↦ ?_
    let f : Option ℕ → E := fun i ↦ i.elim a b
    have hg : sizeDelta M j U g < ⊤ :=
      ((le_add_self : sizeDelta M j U g ≤ normalizedSize M j U u g).trans hu.2).trans_lt
        ENNReal.one_lt_top
    obtain ⟨v, hweak, hval, hgrad, _, _, hrep, hpoint⟩ :=
      exists_transported_pair_interior_limits hd y j M.nu_pos f hba u g
        (maximal_forcing_memLp_top M y j g hg.ne) hu.1
    let N (w : H1Function U) := oscillationScaled j U w.toFun + (sizeDelta M j U g).toReal
    have hN (w : H1Function U) : normalizedSize M j U w g = ENNReal.ofReal (N w) := by
      rw [normalizedSize, ENNReal.ofReal_add (by unfold oscillationScaled normalizedL2On; positivity)
        ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hg.ne]
    have hNu : N u ≤ 1 := by
      apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
      simpa only [← hN, ENNReal.ofReal_one] using hu.2
    let K (k : ℕ) := max 1 (N (v k))
    have hK (k : ℕ) : 0 < K k := zero_lt_one.trans_le (le_max_left _ _)
    have hKt : Tendsto K atTop (𝓝 1) := by
      have H : Tendsto K atTop (𝓝 (max 1 (N u))) :=
        (tendsto_const_nhds (x := (1 : ℝ))).max
          ((tendsto_oscillationScaled_of_toScalarL2 j hval).add_const (sizeDelta M j U g).toReal)
      rwa [max_eq_left hNu] at H
    let w (k : ℕ) := (K k)⁻¹ • v k
    have hw (k : ℕ) : IsNormalizedPair M j U (A (b k)) (w k) ((K k)⁻¹ • g) :=
      child_normalizedPair_inv_smul M j _ (v k) g (hweak k) (hK k)
        ((hN _).trans_le (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    have hinv : Tendsto (fun k ↦ (K k)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [inv_one] using hKt.inv₀ one_ne_zero
    have hwval (x : Vec d) (hx : x ∈ U) :
        Tendsto (fun k ↦ shrinkingAverageLimit (w k).toFun x) atTop
          (𝓝 (shrinkingAverageLimit u.toFun x)) := by
      have he (k : ℕ) := maximal_scaled_point U (Model.cube_isDomain y j).1 (v k) (K k)⁻¹
        (hrep k).1 (hrep k).2 hx
      simp only [w] at he ⊢
      simpa only [he, one_mul] using hinv.mul (hpoint x hx)
    have hwgrad : Tendsto (fun k ↦ (w k).gradToHilbertVectorL2) atTop (𝓝 u.gradToHilbertVectorL2) := by
      simpa only [w, H1Function.gradToHilbertVectorL2_smul, one_smul] using hinv.smul hgrad
    have hobs := tendsto_observationAverage hj he' obs hp.le hwval hwgrad
    have hT : Tendsto (fun k ↦ T (w k)) atTop (𝓝 (T u)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp hobs)
    refine le_of_tendsto' hT fun k ↦ le_trans ?_ (hb k)
    apply le_iSup_of_le (w k)
    apply le_iSup_of_le ((K k)⁻¹ • g)
    exact le_iSup (fun _ : IsNormalizedPair M j U (A (b k)) (w k) ((K k)⁻¹ • g) ↦ T (w k)) (hw k)
  let s := Model.localShellSigma M j U
  let b₀ (ω : ℤ → ShellField d) : C(closedCubeAt y j, Mat d) :=
    ⟨fun x ↦ coeffField M.nu j ω x, ((Model.shell_series_ae M).2 ω j).1.comp continuous_subtype_val⟩
  let b (ω : ℤ → ShellField d) : E := ⟨b₀ ω, fun x ↦ ((Model.shell_series_ae M).2 ω j).2 x⟩
  have hcube : cubeSetAt y j = U := by
    ext x
    rw [mem_cubeSetAt_iff_abs_coord, Prelim.mem_cube_iff_coord]
  have hb₀ : Measurable[s] b₀ := by
    refine ContinuousMap.measurable_iff_eval.2 fun x ↦ ?_
    have hxc : (x : Vec d) ∈ closure U := by
      rw [← hcube]
      exact closedCubeAt_subset_closure_cubeSetAt y j x.property
    obtain ⟨xs, hxs, ht⟩ := mem_closure_iff_seq_limit.1 hxc
    refine measurable_of_tendsto_metrizable
      (f := fun k ω ↦ coeffField M.nu j ω (xs k)) (fun k ↦ ?_)
      (tendsto_pi_nhds.2 fun ω ↦ (((Model.shell_series_ae M).2 ω j).1.continuousAt.tendsto.comp ht))
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun l ↦ ?_
    have h := Model.measurable_localCoefficient_eval_restrict M y j j false (xs k) (hxs k)
    simpa only [Model.localCoefficient, Bool.false_eq_true, ite_false, sub_zero] using
      (h.eval (a := i)).eval (a := l)
  have hm : Measurable[s] (fun ω ↦ F (b ω)) := hF.measurable.comp hb₀.subtype_mk
  convert hm using 1
  funext ω
  have he (x : Vec d) (hx : x ∈ U) : A (b ω) x = coeffField M.nu j ω x := by
    have hx' : x ∈ closedCubeAt y j := cubeSetAt_subset_closedCubeAt y j (hcube.symm ▸ hx)
    exact extendCoeff_apply_of_mem (b₀ ω) hx'
  change (⨆ (u : H1Function U) (g : VectorL2 U)
      (_ : IsNormalizedPair M j U (coeffField M.nu j ω) u g), T u) =
    ⨆ (u : H1Function U) (g : VectorL2 U) (_ : IsNormalizedPair M j U (A (b ω)) u g), T u
  refine iSup_congr fun u ↦ iSup_congr fun g ↦ iSup_congr_Prop ?_ (fun _ ↦ rfl)
  constructor
  · intro hu
    exact ⟨isDivFormWeakSolutionOn_congr_coeff (Model.cube_isDomain y j).1.measurableSet
      (fun x hx ↦ (he x hx).symm) hu.1, hu.2⟩
  · intro hu
    exact ⟨isDivFormWeakSolutionOn_congr_coeff (Model.cube_isDomain y j).1.measurableSet he hu.1, hu.2⟩

end AZCondensed.Maximal
