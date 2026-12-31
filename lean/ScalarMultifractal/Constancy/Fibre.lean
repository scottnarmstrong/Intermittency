module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Ext.Flat.Quotient
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_clamp
public import QuenchedIntermittency.Frozen.Defs.topShellSum
public import Mathlib.Topology.ContinuousMap.Compact
import AnomalousScaling.Exports.CutoffP3
import AnomalousScaling.Root.Threshold.Copies
import IntermittentField.Inviscid.Balance.Rigid.Unif
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Measure.Total
import IntermittentField.Inviscid.MeasureProps.Props.Approx
import IntermittentField.Inviscid.MeasureProps.Props.Basic
import IntermittentField.Inviscid.Uniqueness.Approximation
import IntermittentField.Inviscid.Uniqueness.Viscous
import QuenchedIntermittency.Flat.Analytic.Main.Proposition
import QuenchedIntermittency.Flat.Analytic.Step1.Data
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import QuenchedIntermittency.Flat.NoFlat.Fibre
import ScalarMultifractal.Constancy.Bound
import ScalarMultifractal.Constancy.Limit
import ScalarMultifractal.Constancy.Subsequence
import Mathlib.Analysis.Analytic.Linear

/-! # The energy measure as an analytic function of the top shells (Lemma 10.4)

Source: `sections/10-typical.tex:71-94`. Fix the shells below the scale `3^{-L}` and resample the
others. Along a subsequence of viscosities the reference sample has bounded coarse ellipticity, the
solutions for the resampled shells converge to an analytic function of the top shells, and the energy
forms converge. Hence the integrals of the continuous functions against the energy measure are the
values of a real-analytic function of the sum of the resampled shells, which depends only on its
divergence class. -/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency QuenchedIntermittency.Flat
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

/-- The shells of `y` above the scale `3^{-L}`, and those of `x` below it. -/
@[expose] def resample (L : ℕ) (x y : ℤ → ShellField d) : ℤ → ShellField d :=
  fun k ↦ if -(L : ℤ) < k then y k else x k

theorem measurePreserving_resample (M : ABKModel d) (L : ℕ) :
    MeasurePreserving (fun p : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ resample L p.1 p.2)
      (M.P.toMeasure.prod M.P.toMeasure) M.P.toMeasure :=
  Root.measurePreserving_replaceShells M {k | -(L : ℤ) < k}

theorem topShellSum_resample (L : ℕ) (x y : ℤ → ShellField d) :
    topShellSum L (resample L x y) = topShellSum L y :=
  Finset.sum_congr rfl fun n hn ↦ by
    rw [resample, ite_eq_left (by have := Finset.mem_range.1 hn; omega)]

/-- An almost sure property holds for almost every resampling of almost every sample. -/
theorem ae_ae_resample (M : ABKModel d) (L : ℕ) {p : (ℤ → ShellField d) → Prop}
    (h : ∀ᵐ ω ∂M.P.toMeasure, p ω) : ∀ᵐ x ∂M.P.toMeasure, ∀ᵐ y ∂M.P.toMeasure, p (resample L x y) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_resample M L).quasiMeasurePreserving.ae h)

/-- The data `(e_i, (z_i(h)) ∇·h)` of the response in the direction `e_i`. -/
private noncomputable def respData (i : Fin d) (z : SkewC2 d → qiLittleHolder d) (h : SkewC2 d) : Data d :=
  (basisVec i, qiflatA_mulDiv d h (z h))

private theorem analytic_respData (i : Fin d) {z : SkewC2 d → qiLittleHolder d}
    (hz : AnalyticOnNhd ℝ z Set.univ) : AnalyticOnNhd ℝ (respData i z) Set.univ := fun h _ ↦
  analyticAt_const.prod (((qiflatA_mulDiv d).analyticAt_bilinear (h, z h)).comp₂ analyticAt_id (hz h trivial))

private theorem respData_congr (i : Fin d) {z : SkewC2 d → qiLittleHolder d} {a b : SkewC2 d}
    (hab : (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b) (hz : z a = z b) :
    respData i z a = respData i z b := by
  have h : qiflatA_div d a = qiflatA_div d b := by
    have h₁ : a - b ∈ divergenceKernel d := (Submodule.Quotient.eq _).1 hab
    have h₂ : qiflatA_div d (a - b) = 0 := h₁
    rwa [ContinuousLinearMap.map_sub, sub_eq_zero] at h₂
  refine Prod.ext rfl (funext fun j ↦ ?_)
  change qiholder_littleMul (z a) (qiflatA_div d a j) = qiholder_littleMul (z b) (qiflatA_div d b j)
  rw [h, hz]

variable [NeZero d]

/-- **A common subsequence for the viscous energies.** Along a subsequence of the viscosities, almost
surely the viscous energies of countably many continuous functions converge. -/
private theorem exists_energy_subseq (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) (g : ℕ → C(qiholder_Dbar d, ℝ)) {ν : ℕ → {v : ℝ // 0 < v}}
    (hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ)))) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ ω ∂M.P.toMeasure, ∀ m i j,
      Tendsto (fun k ↦ ivmeasC_A M (ν (n k)) ω (fun x ↦ g m (qiflatS1_clamp x)) i j) atTop
        (𝓝 ((∫ᵛ x : Vec d, g m (qiflatS1_clamp x) ∂•μ ω) i j)) := by
  have hg (m : ℕ) : Continuous fun x : Vec d ↦ g m (qiflatS1_clamp x) :=
    (g m).continuous.comp qiflatS1_continuous_clamp
  have hent {G : (ℤ → ShellField d) → Mat d} (hG : Measurable G) (i j : Fin d) : Measurable fun ω ↦ G ω i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hG)
  have hA (m k : ℕ) (i j : Fin d) :
      Measurable fun ω ↦ ivmeasC_A M (ν k) ω (fun x ↦ g m (qiflatS1_clamp x)) i j := by
    simp only [ivmeasC_A_apply]
    exact (ivuniq_measurable_energyIntegral (ν k).2 0 (hg m) i j).const_mul _
  obtain ⟨n, hn, h⟩ := exists_common_subseq (P := M.P.toMeasure)
    (f := fun m k ω ↦ ENNReal.ofReal (ivprop_S (ivmeasC_A M (ν k) ω (fun x ↦ g m (qiflatS1_clamp x)) -
      ∫ᵛ x : Vec d, g m (qiflatS1_clamp x) ∂•μ ω)))
    (fun m k ↦ Measurable.ennreal_ofReal (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((hA m k i j).sub (hent (ivprop_measurable_Z M hμ (hg m)) i j)).abs))
    (fun m ↦ by simpa only [ENNReal.rpow_one] using! (ivprop_conv M hμ (hg m) one_pos).comp hν)
  refine ⟨n, hn, h.mono fun ω hω m i j ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hω m)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
  have hS (X : Mat d) : 0 ≤ ivprop_S X := ivprop_S_nonneg X
  rw [Function.comp_apply, ENNReal.toReal_ofReal (hS _)]
  exact ivprop_abs_le_S (ivmeasC_A M (ν (n k)) ω (fun x ↦ g m (qiflatS1_clamp x)) -
    ∫ᵛ x : Vec d, g m (qiflatS1_clamp x) ∂•μ ω) i j

/-- **The limit of the energy forms at the reference sample.** If the coarse ellipticity stays bounded
and the solutions for the perturbed drifts converge to analytic functions of the perturbation, then the
limits of the viscous energies are the values of one analytic function, with nonnegative values. -/
private theorem exists_limit_form (M : ABKModel d) (ω : ℤ → ShellField d) {ν : ℕ → {v : ℝ // 0 < v}} {lam : ℝ}
    (hR : ∀ k, ivpre_R M (ν k) ω ≤ lam) {s : ℝ} (hs : 0 < s)
    (hσ : Tendsto (fun k ↦ sigmaBar { M with nu := (ν k).1, nu_pos := (ν k).2 } 0) atTop (𝓝 s))
    {Φ : Fin d → SkewC2 d → qiLittleHolder d} (hΦ : ∀ i, AnalyticOnNhd ℝ (Φ i) Set.univ)
    (hinv : ∀ i a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → Φ i a = Φ i b)
    {w : ℕ → SkewC2 d → Fin d → qiLittleHolder d}
    (hw : ∀ k h, ∃ hb : IsUniformlyElliptic (cube (0 : Vec d) 0)
        (fun x ↦ coeffField (ν k).1 0 ω x + (extendCube h.1.1 x : Mat d)), ∀ i,
      (fun x ↦ w k h i (qiflatS1_clamp x)) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) _ hb (basisVec i) 0)
    (hlim : ∀ h i, Tendsto (fun k ↦ w k h i) atTop (𝓝 (Φ i h))) :
    ∃ F : Fin d → Fin d → SkewC2 d → C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ,
      (∀ i j, AnalyticOnNhd ℝ (F i j) Set.univ) ∧
      (∀ i j a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → F i j a = F i j b) ∧
      (∀ (e : Fin d → ℝ) (b : SkewC2 d) (t : C(qiholder_Dbar d, ℝ)), (∀ v, 0 ≤ t v) →
        0 ≤ ∑ i, ∑ j, e i * e j * F i j b t) ∧
      ∀ (ω' : ℤ → ShellField d) (h : SkewC2 d), (∀ x : qiholder_Dbar d,
          h.1.1 x = (coeffField 0 0 ω' x - coeffField 0 0 ω x : Mat d)) →
        ∀ i j t l, Tendsto (fun k ↦ ivmeasC_A M (ν k) ω' (fun x ↦ t (qiflatS1_clamp x)) i j) atTop (𝓝 l) →
          F i j h t = l := by
  obtain ⟨C, hC, H⟩ := exists_energyForm_bound d
  have hU : (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hb : ∀ᶠ k in Ultrafilter.of (atTop : Filter ℕ), ∀ y y' t, |energyForm M (ν k) ω y y' t| ≤
      C * (lam ^ 2 * (1 + (s⁻¹ ^ 2 + 1))) * (‖y‖ ^ 2 + ‖y'‖ ^ 2) * ‖t‖ := by
    refine hU ((((hσ.inv₀ hs.ne').pow 2).eventually_le_const (lt_add_one _)).mono fun k hk y y' t ↦ ?_)
    refine (H M (ν k) ω y y' t).trans ?_
    have h₁ : 0 ≤ ivpre_R M (ν k) ω := zero_le_one.trans (ivpre_one_le_R _ _ _)
    gcongr
    exact hR k
  obtain ⟨G, hG⟩ := exists_trilinear_limit _ _ hb
  have hr (h : SkewC2 d) (i : Fin d) : Tendsto (fun k ↦ respData i (fun h ↦ w k h i) h)
      (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (respData i (Φ i) h)) :=
    tendsto_const_nhds.prodMk_nhds (((qiflatA_mulDiv d h).continuous.tendsto _).comp ((hlim h i).mono_left hU))
  refine ⟨fun i j h ↦ G (respData i (Φ i) h) (respData j (Φ j) h), fun i j h _ ↦
    (G.analyticAt_bilinear (respData i (Φ i) h, respData j (Φ j) h)).comp₂
      (analytic_respData i (hΦ i) h trivial) (analytic_respData j (hΦ j) h trivial), fun i j a b hab ↦ ?_,
    fun e h t ht ↦ ?_, fun ω' h hh i j t l hl ↦ ?_⟩
  · dsimp only
    rw [respData_congr i hab (hinv i a b hab), respData_congr j hab (hinv j a b hab)]
  · exact ge_of_tendsto' (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      (hG (hr h i) (hr h j) t).const_mul (e i * e j)) fun k ↦
        energyForm_combination_nonneg M (ν k) ω e (fun i ↦ respData i (fun h ↦ w k h i) h) ht
  · refine tendsto_nhds_unique (hG (hr h i) (hr h j) t) ((hl.mono_left hU).congr fun k ↦ ?_)
    obtain ⟨hb, hwk⟩ := hw k h
    refine ivmeasC_A_eq_energyForm M (ν k) ω ω' h hb (fun _ _ ↦ rfl) (fun x hx ↦ ?_) hwk t i j
    have hx' : x ∈ qiholder_Dbar d := Metric.ball_subset_closedBall (ivmeasA_cube_zero ▸ hx)
    have he : (extendCube h.1.1 x : Mat d) = coeffField 0 0 ω' x - coeffField 0 0 ω x :=
      (dite_eq_left hx').trans (hh ⟨x, hx'⟩)
    rw [he, ivbridge_coeffField_split (ν k).1 0 ω, ivbridge_coeffField_split (ν k).1 0 ω']
    abel

/-- The limit form at the reference sample, as a function of the sum of the resampled shells. -/
private theorem exists_resampled_form (L : ℕ) (M : ABKModel d) {x : ℤ → ShellField d} (hx : Cutoff.LowerTailGood x) {ν : ℕ → {v : ℝ // 0 < v}} {lam : ℝ}
    (hR : ∀ k, ivpre_R M (ν k) x ≤ lam) {s : ℝ} (hs : 0 < s)
    (hσ : Tendsto (fun k ↦ sigmaBar { M with nu := (ν k).1, nu_pos := (ν k).2 } 0) atTop (𝓝 s))
    {Φ : Fin d → SkewC2 d → qiLittleHolder d} (hΦ : ∀ i, AnalyticOnNhd ℝ (Φ i) Set.univ)
    (hinv : ∀ i a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → Φ i a = Φ i b)
    {w : ℕ → SkewC2 d → Fin d → qiLittleHolder d}
    (hw : ∀ k h, ∃ hb : IsUniformlyElliptic (cube (0 : Vec d) 0)
        (fun v ↦ coeffField (ν k).1 0 x v + (extendCube h.1.1 v : Mat d)), ∀ i,
      (fun v ↦ w k h i (qiflatS1_clamp v)) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) _ hb (basisVec i) 0)
    (hlim : ∀ h i, Tendsto (fun k ↦ w k h i) atTop (𝓝 (Φ i h))) :
    ∃ F : Fin d → Fin d → SkewC2 d → C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ,
      (∀ i j, AnalyticOnNhd ℝ (F i j) Set.univ) ∧
      (∀ i j a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → F i j a = F i j b) ∧
      (∀ (e : Fin d → ℝ) (b : SkewC2 d) (t : C(qiholder_Dbar d, ℝ)), (∀ v, 0 ≤ t v) →
        0 ≤ ∑ i, ∑ j, e i * e j * F i j b t) ∧
      ∀ y : ℤ → ShellField d, Cutoff.LowerTailGood (resample L x y) → ∀ i j t l,
        Tendsto (fun k ↦ ivmeasC_A M (ν k) (resample L x y) (fun v ↦ t (qiflatS1_clamp v)) i j) atTop (𝓝 l) →
          F i j (topShellSum L y) t = l := by
  obtain ⟨F, hF, hFi, hF0, hFl⟩ := exists_limit_form M x hR hs hσ hΦ hinv hw hlim
  refine ⟨fun i j b ↦ F i j (b - topShellSum L x), fun i j b _ ↦
    (hF i j _ trivial).comp (analyticAt_id.sub analyticAt_const), fun i j a b hab ↦ hFi i j _ _ ?_,
    fun e b t ht ↦ hF0 e _ t ht, fun y hy i j t l hl ↦ hFl (resample L x y) _ (fun z ↦ ?_) i j t l hl⟩
  · rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub, hab]
  · rw [← topShellSum_resample L x y]
    exact qinoflat_coeffField_sub_of_prefix L hx hy (fun k hk ↦ ite_eq_right (by omega)) z

omit [NeZero d] in
/-- The profiles of the response are analytic in the perturbation. -/
private theorem analytic_profile (R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d)
    (u₀ : Fin d → qiLittleHolder d) (h : AnalyticOnNhd ℝ (fun β : DivergenceQuotient d ↦
      WithLp.toLp 1 (fun i ↦ Ring.inverse (1 - qiflatQuotientT R₀ β) (u₀ i))) Set.univ) (i : Fin d) :
    AnalyticOnNhd ℝ (fun h : SkewC2 d ↦
      Ring.inverse (1 - qiflatQuotientT R₀ ((divergenceKernel d).mkQL h)) (u₀ i)) Set.univ := by
  have h₁ : AnalyticOnNhd ℝ (fun β : DivergenceQuotient d ↦ Ring.inverse (1 - qiflatQuotientT R₀ β) (u₀ i))
      Set.univ := fun β _ ↦
    ((PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin d ↦ qiLittleHolder d) i).analyticAt _).comp (h β trivial)
  exact fun b _ ↦ (h₁ _ trivial).comp (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := SkewC2 d)
    (F := DivergenceQuotient d) (divergenceKernel d).mkQL b)

omit [NeZero d] in
/-- By Fatou's lemma, almost surely a sequence bounded in `L¹` is bounded along a further subsequence of
a given one. -/
private theorem ae_exists_extraction {M : ABKModel d} {Z : ℕ → (ℤ → ShellField d) → ℝ≥0∞}
    (hZ : ∀ n, Measurable (Z n)) {B : ℝ≥0∞} (h : ∀ n, ∫⁻ ω, Z n ω ∂M.P.toMeasure ≤ B) (hB : B < ∞)
    {n : ℕ → ℕ} (hn : StrictMono n) : ∀ᵐ ω ∂M.P.toMeasure, ∃ (lam : ℝ) (j : ℕ → ℕ), StrictMono j ∧
      liminf (fun n ↦ Z n ω) atTop < ENNReal.ofReal lam ∧ ∀ k, Z (n (j k)) ω ≤ ENNReal.ofReal lam := by
  have hfin : ∀ᵐ ω ∂M.P.toMeasure, liminf (fun k ↦ Z (n k) ω) atTop < ∞ := by
    refine ae_lt_top (Measurable.liminf fun k ↦ hZ (n k)) (ne_top_of_le_ne_top hB.ne ?_)
    refine (lintegral_liminf_le fun k ↦ hZ (n k)).trans (liminf_le_of_le (h := fun b hb ↦ ?_))
    obtain ⟨k, hk⟩ := hb.exists
    exact hk.trans (h (n k))
  filter_upwards [hfin] with ω hω
  obtain ⟨lam, -, hlam, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 hω
  obtain ⟨j, hj, hjZ⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hlam))
  exact ⟨lam, j, hj, (liminf_le_liminf_of_le (u := fun n ↦ Z n ω) hn.tendsto_atTop).trans_lt hlam,
    fun k ↦ (hjZ k).le⟩

/-- **The energy measure as an analytic function of the top shells.** This is the part of Lemma 10.4
which Theorem 3.16 uses: the entries are tested on a sequence of functions; `exists_energy_functional` is
the lemma itself. For almost every
sample `x`, the integrals of the given functions against the energy measure of the resampled shells are
the values at the sum of the resampled shells of a real-analytic function, which depends only on the
divergence class and is positive semidefinite in the entries. -/
theorem exists_fibre (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (g : ℕ → C(qiholder_Dbar d, ℝ)) (L : ℕ), ∀ᵐ x ∂M.P.toMeasure,
        ∃ F : Fin d → Fin d → SkewC2 d → C(qiholder_Dbar d, ℝ) →L[ℝ] ℝ,
          (∀ i j, AnalyticOnNhd ℝ (F i j) Set.univ) ∧
          (∀ i j a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → F i j a = F i j b) ∧
          (∀ (e : Fin d → ℝ) (b : SkewC2 d) (t : C(qiholder_Dbar d, ℝ)), (∀ v, 0 ≤ t v) →
            0 ≤ ∑ i, ∑ j, e i * e j * F i j b t) ∧
          ∀ᵐ y ∂M.P.toMeasure, ∀ m i j, F i j (topShellSum L y) (g m) =
            (∫ᵛ v : Vec d, g m (qiflatS1_clamp v) ∂•μ (resample L x y)) i j := by
  obtain ⟨C1, Creg, varsigma, γA, kC, -, -, -, -, hγA, H⟩ := qiflatE_proposition_quotient d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ g L ↦ ?_⟩
  obtain ⟨B, hB, H⟩ := H γ hγ hle
  obtain ⟨S, hS, hSc, hSd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (qiflatS1_ball d)).exists_countable_dense_subset
  obtain ⟨σ₀, hσ, hMom, hResp⟩ := H M hM hrot S hSc hS hSd
  have hν := ivbal_nu_tendsto σ₀
  obtain ⟨n, hn, hE⟩ := exists_energy_subseq M hμ g hν
  have hZ := ae_exists_extraction (hMom L).2.1 (hMom L).2.2.1 hB hn
  have hG := Cutoff.ae_lowerTailGood M
  filter_upwards [hZ, hResp, hG, ae_ae_resample M L hG, ae_ae_resample M L hE] with x hx hr hxG hyG hyE
  obtain ⟨lam, j, hj, hlam, hjZ⟩ := hx
  obtain ⟨φ, hφ, R₀, u₀, w, hΨ, -, hw, hlim, -, -⟩ := hr.2 L lam (n ∘ j) hlam (hn.comp hj) hjZ
  have hN := (hn.comp hj).comp hφ
  obtain ⟨F, hF, hFi, hF0, hFl⟩ := exists_resampled_form L M hxG (ν := fun k ↦ ivbalNu σ₀ (n (j (φ k)))) (lam := lam)
    (fun k ↦ (qiflatD_Z_controls M (ivbridge_shellLaw M hM hc.1) _ C1 _ varsigma kC L S x (hjZ (φ k))).1)
    σ₀.2 ((hσ.comp hν).comp hN.tendsto_atTop) (analytic_profile R₀ u₀ hΨ) (fun i a b hab ↦ by rw [hab]) hw hlim
  refine ⟨F, hF, hFi, hF0, ?_⟩
  filter_upwards [hyG, hyE] with y hy hyl m i j'
  exact hFl y hy i j' (g m) _ ((hyl m i j').comp (hj.comp hφ).tendsto_atTop)

end ScalarMultifractal.Constancy
