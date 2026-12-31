module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Process.Dirichlet.Martingale
import LagrangianIntermittency.Process.Duality.Occupation
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral

/-!
# The path dissipation `A_t` (Proposition 4.4(d), 07:57)

`A_t = ∫_0^{t∧T(U)} 2ν |g(X_s)|² ds` is adapted, nondecreasing, continuous in `t` on the paths on
which it is finite, additive at a time before the exit, and it does not depend (clause (iv) of the
proposition) on the Borel representative `g` of `∇u`, for almost every starting point.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling DivergenceFormProcess.Form Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.Process

variable {d : ℕ}

private theorem ljmartB_measurable_density (ν : ℝ) {g : Vec d → Vec d} (hg : Measurable g) :
    Measurable fun x ↦ ENNReal.ofReal (2 * ν * vecNormSq (g x)) := by
  have h : Measurable fun x ↦ vecNormSq (g x) := by
    unfold vecNormSq vecDot
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hg).mul ((measurable_pi_apply i).comp hg)
  exact (measurable_const.mul h).ennreal_ofReal

/-- `A` is adapted to the canonical filtration, nondecreasing in `t`, and continuous in `t` on
every path on which it is finite at all times. -/
theorem ljmartB_adapted_A {U : Set (Vec d)} (hU : IsOpen U) (ν : ℝ) {g : Vec d → Vec d}
    (hg : Measurable g) :
    (∀ t : ℝ≥0, Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t]
      (pathDissipation U ν g t)) ∧
    (∀ p : ContinuousPath (Vec d), Monotone fun t ↦ pathDissipation U ν g t p) ∧
    ∀ p : ContinuousPath (Vec d), (∀ t, pathDissipation U ν g t p < ⊤) →
      Continuous fun t ↦ pathDissipation U ν g t p := by
  set h : Vec d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 * ν * vecNormSq (g x)) with hh
  have hhm : Measurable h := ljmartB_measurable_density ν hg
  have hA (t : ℝ≥0) (p : ContinuousPath (Vec d)) : pathDissipation U ν g t p =
      ∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), h (p s.toNNReal) := rfl
  have hpm (p : ContinuousPath (Vec d)) : Measurable fun s : ℝ ↦ h (p s.toNNReal) :=
    hhm.comp ((map_continuous p).measurable.comp measurable_real_toNNReal)
  have hmono (p : ContinuousPath (Vec d)) : Monotone fun t ↦ stoppedTime U t p :=
    fun s t hst ↦ ENNReal.toNNReal_mono
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
      (min_le_min_right _ (ENNReal.coe_le_coe.2 hst))
  have hsub (p : ContinuousPath (Vec d)) {s t : ℝ≥0} (hst : s ≤ t) :
      Ico (0 : ℝ) (stoppedTime U s p) ⊆ Ico (0 : ℝ) (stoppedTime U t p) :=
    Ico_subset_Ico_right (NNReal.coe_le_coe.2 (hmono p hst))
  refine ⟨fun t ↦ ?_, fun p s t hst ↦ lintegral_mono_set (hsub p hst), fun p hfin ↦ ?_⟩
  · -- truncate the density and use the adaptedness of bounded occupation integrals
    set F : ℕ → Vec d → ℝ := fun n x ↦ (min (h x) n).toReal with hF
    have hFm (n : ℕ) : Measurable (F n) := (hhm.min measurable_const).ennreal_toReal
    have hmin (n : ℕ) (x : Vec d) : ENNReal.ofReal (F n x) = min (h x) n :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
    have hn (n : ℕ) : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t]
        fun p ↦ ∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), min (h (p s.toNNReal)) n := by
      have hI := (ljdir_stronglyAdapted hU (V := fun _ ↦ 0) (F := F n) measurable_const (hFm n)
        t).measurable.ennreal_ofReal
      refine @Eq.subst _ (fun G ↦ Measurable[ContinuousPath.canonicalFiltration
        (alpha := Vec d) t] G) _ _ (funext fun p ↦ ?_) hI
      have hi : Integrable (fun s : ℝ ↦ F n (p s.toNNReal))
          (volume.restrict (Ico (0 : ℝ) (stoppedTime U t p))) := by
        have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) (stoppedTime U t p))) :=
          isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
        refine Integrable.of_bound ((hFm n).comp ((map_continuous p).measurable.comp
          measurable_real_toNNReal)).aestronglyMeasurable n (ae_of_all _ fun s ↦ ?_)
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right _ _)).trans_eq
          (ENNReal.toReal_natCast n)
      dsimp only
      rw [zero_add, ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      simp only [hmin]
    have hsup : pathDissipation U ν g t = fun p ↦ ⨆ n : ℕ,
        ∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), min (h (p s.toNNReal)) n := by
      funext p
      rw [hA, ← lintegral_iSup]
      · refine lintegral_congr fun s ↦ ?_
        rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
      · exact fun n ↦ (hpm p).min measurable_const
      · exact fun a b hab s ↦ min_le_min_left _ (Nat.cast_le.2 hab)
    rw [hsup]
    exact Measurable.iSup hn
  · have hT : Continuous fun s : ℝ≥0 ↦ stoppedTime U s p :=
      ENNReal.continuousOn_toNNReal.comp_continuous
        (ENNReal.continuous_coe.min continuous_const)
        fun s ↦ ((min_le_left _ _).trans_lt ENNReal.coe_lt_top).ne
    refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
    simp only [ContinuousAt, hA, ← lintegral_indicator measurableSet_Ico]
    refine tendsto_lintegral_filter_of_dominated_convergence
      ((Ico (0 : ℝ) (stoppedTime U (t₀ + 1) p)).indicator fun s ↦ h (p s.toNNReal))
      (Eventually.of_forall fun t ↦ (hpm p).indicator measurableSet_Ico) ?_ ?_ ?_
    · filter_upwards [Iic_mem_nhds (lt_add_one t₀)] with t ht
      exact ae_of_all _ fun s ↦ indicator_le_indicator_of_subset (hsub p ht) (fun _ ↦ zero_le) s
    · rw [lintegral_indicator measurableSet_Ico]
      exact (hfin _).ne
    · filter_upwards [Measure.ae_ne volume (stoppedTime U t₀ p : ℝ)] with s hs
      have hlim : Tendsto (fun t ↦ (stoppedTime U t p : ℝ)) (𝓝 t₀) (𝓝 (stoppedTime U t₀ p)) :=
        (NNReal.continuous_coe.comp hT).continuousAt
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · filter_upwards [hlim.eventually_const_lt hlt] with t ht
        simp only [indicator, mem_Ico, ht, hlt]
      · filter_upwards [hlim.eventually_lt_const hgt] with t ht
        simp only [indicator, mem_Ico, ht.not_gt, hgt.not_gt]

/-- Before the exit from `U`, `A_{s+h}` is `A_s` plus the dissipation `A_h` of the path after the
time `s`. -/
theorem ljmartB_pathDissipation_add {U : Set (Vec d)} (ν : ℝ) {g : Vec d → Vec d}
    (hg : Measurable g) (s h : ℝ≥0) (p : ContinuousPath (Vec d))
    (hs : (s : ℝ≥0∞) < ContinuousPath.exitTime U p) :
    stoppedTime U (s + h) p = s + stoppedTime U h (ContinuousPath.shift s p) ∧
      pathDissipation U ν g (s + h) p =
        pathDissipation U ν g s p + pathDissipation U ν g h (ContinuousPath.shift s p) := by
  set q := ContinuousPath.shift s p with hq
  have hco (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
      (stoppedTime U t w : ℝ≥0∞) = min (t : ℝ≥0∞) (ContinuousPath.exitTime U w) :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
  have hτ : stoppedTime U (s + h) p = s + stoppedTime U h q := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, hco, hco,
      ← ContinuousPath.exitTime_shift_add U p s hs, ENNReal.coe_add, add_comm (s : ℝ≥0∞),
      min_add_add_right]
    exact add_comm _ _
  have hτs : stoppedTime U s p = s := by
    rw [← ENNReal.coe_inj, hco, min_eq_left hs.le]
  refine ⟨hτ, ?_⟩
  set H : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (2 * ν * vecNormSq (g (p r.toNNReal))) with hH
  have hHm : Measurable H := (ljmartB_measurable_density ν hg).comp
    ((map_continuous p).measurable.comp measurable_real_toNNReal)
  set b : ℝ := (stoppedTime U h q : ℝ) with hb
  have hsplit : Ico (0 : ℝ) ((s : ℝ) + b) = Ico (0 : ℝ) s ∪ Ico (s : ℝ) (s + b) :=
    (Ico_union_Ico_eq_Ico s.coe_nonneg (le_add_of_nonneg_right (NNReal.coe_nonneg _))).symm
  have hshift : ∫⁻ r in Ico (s : ℝ) (s + b), H r = ∫⁻ r in Ico (0 : ℝ) b, H (s + r) := by
    have hmp := (measurePreserving_add_left (volume : Measure ℝ) (s : ℝ)).setLIntegral_comp_preimage
      (s := Ico (s : ℝ) (s + b)) measurableSet_Ico hHm
    rw [← hmp, preimage_const_add_Ico, sub_self, add_sub_cancel_left]
  have hq' : ∫⁻ r in Ico (0 : ℝ) b, H (s + r) =
      ∫⁻ r in Ico (0 : ℝ) b, ENNReal.ofReal (2 * ν * vecNormSq (g (q r.toNNReal))) := by
    refine setLIntegral_congr_fun measurableSet_Ico fun r hr ↦ ?_
    simp only [hH, hq, ContinuousPath.shift_apply]
    rw [Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]
  unfold pathDissipation
  rw [hτ, hτs, NNReal.coe_add, ← hb, hsplit, lintegral_union measurableSet_Ico
    (Ico_disjoint_Ico_same), hshift, hq']

/-- **Proposition 4.4(d), clause (iv)**: `A` does not depend on the Borel representative of `∇u`:
for every Borel `g'` equal to `solutionGrad` a.e. on `□_m`, for almost every `x ∈ □_m`,
`𝖯^x_ω`-almost surely the two processes agree at all times. -/
theorem ljmartB_dissipation_congr (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d) :
    haveI : NeZero d := ⟨by omega⟩
    let L : Vec d → PathLaw d := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    let U : Set (Vec d) := cube 0 m
    let g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    ∀ g' : Vec d → Vec d, Measurable g' → (∀ᵐ x ∂volume.restrict U, g' x = g x) →
      ∀ᵐ x ∂volume.restrict U, ∀ᵐ p ∂(L x).toMeasure, ∀ t : ℝ≥0,
        pathDissipation U M.nu g' t p = pathDissipation U M.nu g t p := by
  have : NeZero d := ⟨by omega⟩
  intro L U g g' hg' hae
  have hgm : Measurable g := measurable_const.add (Lp.stronglyMeasurable _).measurable
  set N : Set (Vec d) := {x | g' x ≠ g x} with hN
  have hNm : MeasurableSet N := (measurableSet_eq_fun hg' hgm).compl
  have h0 : ∀ᵐ x ∂volume.restrict U, N.indicator (1 : Vec d → ℝ≥0∞) x = 0 :=
    hae.mono fun x hx ↦ indicator_of_notMem (fun h : g' x ≠ g x ↦ h hx) _
  have hQ : U = openCube 0 ((3 : ℝ) ^ m) := IntermittentField.ivcell_cube_eq_openCube 0 m
  rw [hQ] at h0 ⊢
  filter_upwards [ljdual_null hd hγ M m hω 0 (show (0 : ℝ) < 3 ^ m by positivity)
    (N.indicator 1) (measurable_const.indicator hNm) h0 0] with x hx
  filter_upwards [hx] with p hp t
  set V : Set (Vec d) := openCube 0 ((3 : ℝ) ^ m)
  have hm : Measurable fun τ : ℝ ↦ N.indicator (1 : Vec d → ℝ≥0∞) (p τ.toNNReal) :=
    (measurable_const.indicator hNm).comp
      ((map_continuous p).measurable.comp measurable_real_toNNReal)
  have hsub : Ico (0 : ℝ) (stoppedTime V t p) ⊆
      {τ : ℝ | 0 ≤ τ ∧ (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V p} := fun τ hτ ↦
    ⟨hτ.1, (ENNReal.coe_lt_coe.2 (Real.toNNReal_lt_iff_lt_coe hτ.1 |>.2 hτ.2)).trans_le
      (ENNReal.coe_toNNReal_le_self.trans (min_le_right _ _))⟩
  have hz := (lintegral_eq_zero_iff hm).1
    (nonpos_iff_eq_zero.1 ((lintegral_mono_set hsub).trans_eq hp.2))
  refine setLIntegral_congr_fun_ae measurableSet_Ico ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ico).1 hz] with τ hτ hmem
  have h : p τ.toNNReal ∉ N := fun h ↦ by simpa [indicator_of_mem h] using hτ hmem
  rw [not_not.1 h]

end LagrangianIntermittency.Process
