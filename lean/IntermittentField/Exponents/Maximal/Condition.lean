module

public import IntermittentField.Exponents.Maximal.Moment
import IntermittentField.Exponents.Maximal.Band
import IntermittentField.Exponents.Maximal.CondAbstract
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Exponents.Maximal.Sigma
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Weighted.Tree.ShellWeight
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.TransferB.Measurability

/-!
# Lemma 8.4: a conditional moment of the maximal observable

`sections/08-exponents.tex:156–171`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace IntermittentField

private theorem exmax_const_bound {A : ℝ} (hA : 0 ≤ A) :
    (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (6 * A ^ 2)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (7 * A) := by
  rw [← ENNReal.ofReal_ofNat 8,
    ENNReal.ofReal_rpow_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ 6 * A ^ 2 by positivity)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith only [sq_nonneg A]

/-- `4 ≤ ⌈2 log₃ (N₁ + N₂ + 2)⌉` for `N₁, N₂ ≥ 2`: the distance `g` of (11.17) is at least `h + 4`. -/
theorem exmax_four_le_ceil {N₁ N₂ : ℤ} (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) :
    4 ≤ ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ := by
  have h6 : (6 : ℝ) ≤ (N₁ : ℝ) + N₂ + 2 := by
    have : (4 : ℤ) ≤ N₁ + N₂ := by omega
    have : (4 : ℝ) ≤ (N₁ : ℝ) + N₂ := by exact_mod_cast this
    linarith only [this]
  have h32 : (3 : ℝ) ^ (3 / 2 : ℝ) < (N₁ : ℝ) + N₂ + 2 := by
    have : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have h2 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [this]
    linarith only [h2, h6]
  have := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 3) (by linarith only [h6])).2 h32
  have h3 : 3 < ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ :=
    Int.lt_ceil.2 (by push_cast; linarith only [this])
  omega

/-- `U_* ⊆ ½D = (-1/4,1/4)^d` for a window whose inner cube lies in `A_* = □_{-2}`. -/
theorem exmax_starCube_subset_half {d : ℕ} {x : Vec d} {N₁ g : ℤ} {jd : ℕ} (hgc : g + (jd + 6 : ℕ) ≤ N₁)
    (hI : cube x (-N₁ - 2) ⊆ cube 0 (-2)) {zs : Fin d → ℤ}
    (hzs : ∀ i, |x i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) :
    cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4) ⊆
      Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) := by
  have hcz : ‖x - (3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)‖ ≤ (3 : ℝ) ^ (-N₁ + g) / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hzs i
  have hwc : ‖x‖ < 1 / 18 := by
    have hmem : x ∈ cube x (-N₁ - 2) := by
      rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]; positivity
    have := mem_cube_iff_norm_sub_lt.1 (hI hmem)
    rw [sub_zero] at this
    refine this.trans_eq ?_
    rw [zpow_neg, zpow_ofNat]; norm_num
  exact exmax_geom_half (jd := jd) hwc hcz (by
    have h1 : (3 : ℝ) ^ (-N₁ + g) * 3 ^ (jd + 4) = (3 : ℝ) ^ (-N₁ + g + ((jd : ℤ) + 4)) := by
      rw [← zpow_natCast (3 : ℝ) (jd + 4), ← zpow_add₀ (by norm_num)]; push_cast; rfl
    rw [h1]
    calc (3 : ℝ) ^ (-N₁ + g + ((jd : ℤ) + 4)) ≤ (3 : ℝ) ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 9 := by norm_num)

/-- **(11.17) from the conditional maximal-observable estimate at a parent window**, for one law, one window `w`
of rotation `1` and scale `ℓ`, every distance `g ≥ h + 4` with `l_* = ℓ + g ≤ 0`, and an arbitrary majorant `S` of
the conditional expectation given the outside of `w`. -/
theorem exmax_cond_window_of_majorant (d : ℕ) [NeZero d]
    {csg cstar κ γ p Cδ C CΦ cT : ℝ} (hcsg : csg ∈ Set.Ioc (0 : ℝ) 1)
    (hGauss : ∀ (M : ABKModel d) (w : Window d) (α : {k : ℤ // w.scale < k} → ℝ),
      (∀ k, 0 ≤ α k) → Summable α → (∑' k, α k) ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (csg *
        (∑' k, α k * windowShellSize M.gamma k w (ω k)) ^ 2)) ∂M.P.toMeasure) ≤ 2)
    {jd : ℕ} (hjd : 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd)
    (hγ4 : γ ≤ 1 / 4) (hC : 1 ≤ C) (hCΦ0 : 0 ≤ CΦ)
    (hφ : ∀ x, phiWeight csg (thetaOne cT cstar γ (blockLength κ γ).toNat) CΦ p x ≤
      (1 + CΦ ^ p) * Real.exp (csg / 128 * x ^ 2))
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (n ℓ g : ℤ)
    (hg4 : ((blockLength κ γ).toNat : ℤ) + 4 ≤ g) (hl0 : ℓ + g ≤ 0) (e' : Vec d) (w : Window d) (hw : w.rot = 1)
    (hws : w.scale = ℓ) (S : ℝ≥0∞)
    (H : ∀ (V : Window d), V.scale = w.scale + (blockLength κ γ).toNat →
      (∃ z ∈ cellIndex d 0 (blockLength κ γ).toNat, w = childWindow (blockLength κ γ).toNat V z) →
      outsideSigma M V ≤ outsideSigma M w ∧
      ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
        (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M)
            (flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w) ω ≤
          ENNReal.ofReal (C ^ p) * S * Ξ ω *
            ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ (blockLength κ γ).toNat) CΦ p
              (windowShellSum γ 0 w ω))) ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M V) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8)
    (zs : Fin d → ℤ) (hzs : ∀ i, |w.centre i - (3 : ℝ) ^ (ℓ + g) * zs i| ≤ (3 : ℝ) ^ (ℓ + g) / 2) :
    let Qs := cube ((3 : ℝ) ^ (ℓ + g) • fun i ↦ (zs i : ℝ)) (ℓ + g + jd)
    let 𝒢 := sigmaGT M (ℓ + g) ⊔ sigmaLE M (ℓ + g) Qsᶜ
    w.carrier ⊆ Qs ∧
    ∃ G : Set (ℤ → ShellField d), MeasurableSet[𝒢] G ∧
      completedLaw M Gᶜ ≤
        ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G →
        condLExp 𝒢 (completedLaw M) (flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w) ω ≤
          ENNReal.ofReal (C ^ p * (7 * (1 + CΦ ^ p))) * S := by
  intro Qs
  obtain rfl : γ = M.gamma := hM.1.symm
  have hrange : PointRangeDependence M := hM.2.2
  set h' := (blockLength κ M.gamma).toNat with hh'
  -- the window and its parent
  obtain ⟨V, hVs, hVz⟩ := exmax_exists_parent h' w
  obtain ⟨hUV, Ξ, hΞ, hcond, hsize⟩ := H V hVs hVz
  -- geometry
  have hcz : ‖w.centre - (3 : ℝ) ^ (ℓ + g) • fun i ↦ (zs i : ℝ)‖ ≤ (3 : ℝ) ^ (ℓ + g) / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hzs i
  obtain ⟨hWQ, hclQ, hdist⟩ := exmax_geom_child hjd hw hVs hVz (ls := ℓ + g) (by omega) hcz
  -- the splitting `x_w = x' + x''`
  let x' : (ℤ → ShellField d) → ℝ := fun ω ↦ windowShellSum M.gamma (ℓ + g) w ω
  let x'' : (ℤ → ShellField d) → ℝ := fun ω ↦ ∑ k ∈ Finset.Ioc (ℓ + g) 0,
    (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - w.scale))) * windowShellSize M.gamma k w (ω k)
  let Y : (ℤ → ShellField d) → ℝ := fun ω ↦ ∑ k ∈ Finset.Ioc (ℓ + g) 0,
    (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - ((ℓ + g : ℤ) : ℝ)))) *
      windowShellSize M.gamma k w (ω k)
  have hsplit (ω : ℤ → ShellField d) : windowShellSum M.gamma 0 w ω = x' ω + x'' ω := by
    have hdisj : Disjoint (Finset.Ioc w.scale (ℓ + g)) (Finset.Ioc (ℓ + g) 0) :=
      Finset.disjoint_left.2 fun k hk hk' ↦ by
        simp only [Finset.mem_Ioc] at hk hk'
        omega
    have hU := Finset.Ioc_union_Ioc_eq_Ioc (a := w.scale) (b := ℓ + g) (c := 0)
      (by omega) (by omega)
    change ∑ k ∈ Finset.Ioc w.scale 0, _ = ∑ k ∈ Finset.Ioc w.scale (ℓ + g), _ +
      ∑ k ∈ Finset.Ioc (ℓ + g) 0, _
    rw [← Finset.sum_union hdisj, hU]
  have hxY (ω : ℤ → ShellField d) : x'' ω = (3 : ℝ) ^ (-((1 - M.gamma) * (g : ℝ))) * Y ω := by
    simp only [x'', Y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2
    push_cast
    have : (w.scale : ℝ) = ℓ := by exact_mod_cast hws
    rw [this]
    ring
  have hx'0 (ω : ℤ → ShellField d) : 0 ≤ x' ω := windowShellSum_nonneg _ _ _ _
  have hY0 (ω : ℤ → ShellField d) : 0 ≤ Y ω :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (windowShellSize_nonneg _ _ _ _)
  have hx''0 (ω : ℤ → ShellField d) : 0 ≤ x'' ω := by
    rw [hxY]; exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hY0 ω)
  have hζ (k : ℤ) : Measurable[MeasurableSpace.pi] fun ω : ℤ → ShellField d ↦ windowShellSize M.gamma k w (ω k) :=
    (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
  have hYm : Measurable[MeasurableSpace.pi] Y := Finset.measurable_fun_sum (m := MeasurableSpace.pi) _ fun k _ ↦ (hζ k).const_mul _
  have hx'm : Measurable[MeasurableSpace.pi] x' :=
    @measurable_windowShellSum d _ MeasurableSpace.pi M.gamma _ w id fun k _ ↦ hζ k
  have hx''m : Measurable[MeasurableSpace.pi] x'' :=
    Finset.measurable_fun_sum (m := MeasurableSpace.pi) _ fun k _ ↦ (hζ k).const_mul _
  have ht0 : 0 < (3 : ℝ) ^ ((1 - M.gamma) * (g : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ht2 : ((3 : ℝ) ^ ((1 - M.gamma) * (g : ℝ))) ^ 2 =
      (3 : ℝ) ^ (2 * (1 - M.gamma) * (g : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hmeas := measure_lt_of_lintegral_shell_exp hcsg.1.le hYm (exmax_gauss_band M w
    (hGauss M w) (a := ℓ + g) (b := 0) (by omega)) ht0.le
  rw [ht2] at hmeas
  intro 𝒢
  refine ⟨hWQ, ?_⟩
  have hVl : V.scale ≤ ℓ + g := by omega
  have hGV : 𝒢 ≤ outsideSigma M V :=
    exmax_sigma_le M (c := V.scale) hVl (Set.compl_subset_compl.2 hclQ)
  have hGw : 𝒢 ≤ outsideSigma M w := hGV.trans hUV
  have hGc : 𝒢 ≤ completedSigma M := hGw.trans (outsideSigma_le_completedSigma M w)
  have hwcs := outsideSigma_le_completedSigma M w
  have hx''𝒢 : Measurable[𝒢] x'' := by
    refine Finset.measurable_fun_sum (m := 𝒢) _ fun k hk ↦ Measurable.const_mul ?_ _
    have hk𝒢 : Measurable[𝒢] fun ω : ℤ → ShellField d ↦ ω k := by
      refine measurable_iff_comap_le.2 (le_trans ?_ (le_sup_left (b := sigmaLE M (ℓ + g) Qsᶜ)))
      unfold sigmaGT completion
      exact (le_iSup₂ (f := fun k (_ : ℓ + g < k) ↦
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
          k (Finset.mem_Ioc.1 hk).1).trans le_sup_left
    exact (measurable_windowShellSize M.gamma k w).comp hk𝒢
  -- independence of `x'` and `𝒢`
  have hQopen : IsOpen Qs := by
    have : Qs = Metric.ball ((3 : ℝ) ^ (ℓ + g) • fun i ↦ (zs i : ℝ))
        ((3 : ℝ) ^ ((ℓ + g) + (jd : ℤ)) / 2) := by
      ext y
      rw [Metric.mem_ball, dist_eq_norm]
      exact mem_cube_iff_norm_sub_lt
    rw [this]
    exact Metric.isOpen_ball
  have hx'loc : Measurable[sigmaLE M (ℓ + g) (w.nbhd (rhoC d + 3))] x' :=
    measurable_windowShellSum_localSigma M M.gamma w (le_refl (ℓ + g))
  have hind0 : @Indep _ (MeasurableSpace.comap x' inferInstance) 𝒢 MeasurableSpace.pi
      (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) :=
    indep_of_indep_of_le_left (exmax_indep_sigma M hrange (ℓ + g) (wtIsOpen_nbhd w _).measurableSet
      hQopen.measurableSet.compl fun x hx x' hx' ↦ hdist x hx x' hx') hx'loc.comap_le
  have hind : @Indep _ 𝒢 (MeasurableSpace.comap x' inferInstance) (completedSigma M)
      (completedLaw M) :=
    (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 hind0.symm)
  have hGset : {ω : ℤ → ShellField d | ¬ x'' ω ≤ 1} =
      {ω | (3 : ℝ) ^ ((1 - M.gamma) * (g : ℝ)) < Y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_le, hxY, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    rw [← div_eq_inv_mul, one_lt_div ht0]
  -- the event `G = {x'' ≤ 1}`
  let G : Set (ℤ → ShellField d) := {ω | x'' ω ≤ 1}
  have hG𝒢 : MeasurableSet[𝒢] G := hx''𝒢 measurableSet_Iic
  refine ⟨G, hG𝒢, ?_, ?_⟩
  · have hGc' : Gᶜ = {ω | (3 : ℝ) ^ ((1 - M.gamma) * (g : ℝ)) < Y ω} := hGset
    rw [hGc']
    exact hmeas
  · obtain ⟨Φ, hΦdef⟩ : ∃ Φ : (ℤ → ShellField d) → ℝ≥0∞, ∀ ω, Φ ω = ENNReal.ofReal
        (phiWeight csg (thetaOne cT cstar M.gamma h') CΦ p (windowShellSum M.gamma 0 w ω)) :=
      ⟨_, fun _ ↦ rfl⟩
    have hΦ𝒰 : Measurable[outsideSigma M w] Φ := by
      rw [show Φ = fun ω ↦ ENNReal.ofReal
        (phiWeight csg (thetaOne cT cstar M.gamma h') CΦ p (windowShellSum M.gamma 0 w ω)) from
        funext hΦdef]
      exact measurable_tree_phiWeight M w M.gamma csg _ _ p 0
    have hcond' : ∀ᵐ ω ∂completedLaw M,
        (completedLaw M)⁻[flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w |
          outsideSigma M w] ω ≤ (ENNReal.ofReal (C ^ p) * S) * Ξ ω * Φ ω :=
      hcond.mono fun ω hω ↦ by rw [hΦdef]; exact hω
    have hA : 0 ≤ 1 + CΦ ^ p := by have := Real.rpow_nonneg hCΦ0 p; linarith only [this]
    have hgauss : ∫⁻ ω, ENNReal.ofReal (Real.exp (csg * x' ω ^ 2)) ∂completedLaw M ≤ 2 := by
      have hmf : Measurable[MeasurableSpace.pi] fun ω ↦
          ENNReal.ofReal (Real.exp (csg * x' ω ^ 2)) :=
        ((hx'm.pow_const 2).const_mul csg).exp.ennreal_ofReal
      rw [wtChildren_lintegral_completedLaw M hmf]
      exact exmax_gauss_band M w (hGauss M w) (a := w.scale) (b := ℓ + g) le_rfl
    have hΞ𝒰 : Measurable[outsideSigma M w] Ξ := hΞ
    have hphi := exmax_condLExp_phi_sq (μ := completedLaw M) (m₀ := completedSigma M) (𝒢 := 𝒢)
      hGc (x' := x') (x'' := x'') (s := csg) (A := 1 + CΦ ^ p)
      (hx'm.mono (pi_le_completedSigma M) le_rfl) hx''𝒢 hx''0 hind hcsg.1.le hcsg.2 hA
      (Φ := Φ) ((hΦ𝒰.mono hwcs le_rfl).aemeasurable) (fun ω _ ↦ by
        rw [hΦdef]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hsplit ω]
        exact hφ _) hgauss
    have hcauchy := exmax_condLExp_cauchy (μ := completedLaw M) (𝒢 := 𝒢)
      (𝒰V := outsideSigma M V) (𝒰w := outsideSigma M w) (m₀ := completedSigma M) hGV hUV hwcs
      (F := flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w) (Ξ := Ξ) (Φ := Φ)
      (K := ENNReal.ofReal (C ^ p) * S)
      (B := ENNReal.ofReal (6 * (1 + CΦ ^ p) ^ 2)) hΞ𝒰 hΦ𝒰 hcond' hsize (G := G)
      (hphi.mono fun ω h hω ↦ h hω)
    filter_upwards [hcauchy] with ω hω hωG
    refine (hω hωG).trans ?_
    calc _ ≤ ENNReal.ofReal (C ^ p) * S *
          ENNReal.ofReal (7 * (1 + CΦ ^ p)) := mul_le_mul' le_rfl (exmax_const_bound hA)
      _ = ENNReal.ofReal (C ^ p * (7 * (1 + CΦ ^ p))) *
          S := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hC) p)]
        ring

/-- **(11.17) from the conditional maximal-observable estimate at a parent window**, for every distance `g ≥ h + 4`
and every window `w` of rotation `1` and scale `ℓ` with `l_* = ℓ + g ≤ 0`. The coefficient of the shell weight and
the order are fixed. -/
theorem exmax_cond_window_from_parent (d : ℕ) [NeZero d]
    {csg cstar κ γ p Cδ C CΦ cT : ℝ} (hcsg : csg ∈ Set.Ioc (0 : ℝ) 1)
    (hGauss : ∀ (M : ABKModel d) (w : Window d) (α : {k : ℤ // w.scale < k} → ℝ),
      (∀ k, 0 ≤ α k) → Summable α → (∑' k, α k) ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (csg *
        (∑' k, α k * windowShellSize M.gamma k w (ω k)) ^ 2)) ∂M.P.toMeasure) ≤ 2)
    {jd : ℕ} (hjd : 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd)
    (hγ4 : γ ≤ 1 / 4) (hC : 1 ≤ C) (hCΦ0 : 0 ≤ CΦ)
    (hφ : ∀ x, phiWeight csg (thetaOne cT cstar γ (blockLength κ γ).toNat) CΦ p x ≤
      (1 + CΦ ^ p) * Real.exp (csg / 128 * x ^ 2))
    (H : ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ (e' : Vec d), vecNorm e' = 1 →
      let h := (blockLength κ γ).toNat
      ∀ (w : Window d) (hn : n + 2 + (h : ℤ) ≤ w.scale) (top : ℤ), w.scale + h ≤ top →
      ∀ (V : Window d), V.scale = w.scale + h →
      (∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
      let flat := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      let S := structureFn M e' p w.scale n (by omega)
      outsideSigma M V ≤ outsideSigma M w ∧
      ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
        (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) flat ω ≤
          ENNReal.ofReal (C ^ p) * S * Ξ ω *
            ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h) CΦ p (windowShellSum γ top w ω))) ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M V) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) :
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n ℓ g : ℤ) (hn : n + 2 + ((blockLength κ γ).toNat : ℤ) ≤ ℓ),
    ((blockLength κ γ).toNat : ℤ) + 4 ≤ g → ℓ + g ≤ 0 →
    molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (w : Window d), w.rot = 1 → w.scale = ℓ →
    ∀ zs : Fin d → ℤ, (∀ i, |w.centre i - (3 : ℝ) ^ (ℓ + g) * zs i| ≤ (3 : ℝ) ^ (ℓ + g) / 2) →
    let Qs := cube ((3 : ℝ) ^ (ℓ + g) • fun i ↦ (zs i : ℝ)) (ℓ + g + jd)
    let 𝒢 := sigmaGT M (ℓ + g) ⊔ sigmaLE M (ℓ + g) Qsᶜ
    w.carrier ⊆ Qs ∧
    ∃ G : Set (ℤ → ShellField d), MeasurableSet[𝒢] G ∧
      completedLaw M Gᶜ ≤
        ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G →
        condLExp 𝒢 (completedLaw M) (flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w) ω ≤
          ENNReal.ofReal (C ^ p * (7 * (1 + CΦ ^ p))) * structureFn M e' p ℓ n (by omega) := by
  intro M hM hrot n ℓ g hn hg4 hl0 hmol e' he' w hw hws zs hzs
  subst hws
  exact exmax_cond_window_of_majorant d hcsg hGauss hjd hγ4 hC hCΦ0 hφ M hM n w.scale g hg4 hl0 e' w hw rfl
    (structureFn M e' p w.scale n (by omega))
    (fun V hVs hVz ↦ H M hM hrot n hmol e' he' w hn 0 (by omega) V hVs hVz) zs hzs

/-- `exmax_cond_window_from_parent` with `g = h + ⌈2 log₃(N₁ + N₂ + 2)⌉`, for the windows in `A_*`.
The coefficient of the shell weight and the order are fixed. -/
theorem exmax_cond_from_parent (d : ℕ) [NeZero d]
    {csg cstar κ γ p Cδ C CΦ cT : ℝ} (hcsg : csg ∈ Set.Ioc (0 : ℝ) 1)
    (hGauss : ∀ (M : ABKModel d) (w : Window d) (α : {k : ℤ // w.scale < k} → ℝ),
      (∀ k, 0 ≤ α k) → Summable α → (∑' k, α k) ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (csg *
        (∑' k, α k * windowShellSize M.gamma k w (ω k)) ^ 2)) ∂M.P.toMeasure) ≤ 2)
    {jd : ℕ} (hjd : 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd)
    (hγ4 : γ ≤ 1 / 4) (hC : 1 ≤ C) (hCΦ0 : 0 ≤ CΦ)
    (hφ : ∀ x, phiWeight csg (thetaOne cT cstar γ (blockLength κ γ).toNat) CΦ p x ≤
      (1 + CΦ ^ p) * Real.exp (csg / 128 * x ^ 2))
    (H : ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ (e' : Vec d), vecNorm e' = 1 →
      let h := (blockLength κ γ).toNat
      ∀ (w : Window d) (hn : n + 2 + (h : ℤ) ≤ w.scale) (top : ℤ), w.scale + h ≤ top →
      ∀ (V : Window d), V.scale = w.scale + h →
      (∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
      let flat := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      let S := structureFn M e' p w.scale n (by omega)
      outsideSigma M V ≤ outsideSigma M w ∧
      ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
        (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) flat ω ≤
          ENNReal.ofReal (C ^ p) * S * Ξ ω *
            ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h) CΦ p (windowShellSum γ top w ω))) ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M V) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) :
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (N₁ N₂ : ℤ) (_ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂),
    let h := (blockLength κ γ).toNat
    let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
    (h : ℤ) + 2 ≤ N₂ → g + (jd + 6 : ℕ) ≤ N₁ →
    molecularRatio M.nu γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ →
      cube w.centre (-N₁ - 2) ⊆ cube 0 (-2) →
    ∀ zs : Fin d → ℤ, (∀ i, |w.centre i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) →
    let Qs := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd)
    let Us := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)
    let 𝒢 := sigmaGT M (-N₁ + g) ⊔ sigmaLE M (-N₁ + g) Qsᶜ
    w.carrier ⊆ Qs ∧ Us ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) ∧
    ∃ G : Set (ℤ → ShellField d), MeasurableSet[𝒢] G ∧
      completedLaw M Gᶜ ≤
        ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G →
        condLExp 𝒢 (completedLaw M)
          (flatObservable (sigmaBar M) Cδ M.nu (-(N₁ + N₂)) e' p 0 w) ω ≤
          ENNReal.ofReal (C ^ p * (7 * (1 + CΦ ^ p))) * structureFn M e' p (-N₁) (-(N₁ + N₂)) (by omega) := by
  intro M hM hrot N₁ N₂ hN₁ hN₂ h g hh hgc hmol e' he' w hw hws hI zs hzs Qs Us 𝒢
  have hceil := exmax_four_le_ceil hN₁ hN₂
  obtain ⟨hWQ, hG⟩ := exmax_cond_window_from_parent d hcsg hGauss hjd hγ4 hC hCΦ0 hφ H M hM hrot (-(N₁ + N₂)) (-N₁) g
    (by omega) (by omega) (by omega) hmol e' he' w hw hws zs hzs
  exact ⟨hWQ, exmax_starCube_subset_half hgc hI hzs, hG⟩

/-- **Lemma 8.4** (`l.ex.cond`, `08-exponents.tex:156–171`), for the top `l̄ = 0`.

The constants `c_sg ∈ (0,1]` (with the Gaussian moment of AZ Lemma 8.6(c), as in `exmax_M3`), `j_d`
and `c_d = j_d + 6` depend only on `d`; `C_{p,γ}` is `Cpg`. The data: `N₁, N₂ ≥ 2`, `L = -N₁`,
`n = -(N₁+N₂)`, `h = ⌈κ …⌉` the block length, `g = h + ⌈2 log₃(N+2)⌉`, `l_* = L + g`, and a window
`w = (Id, z, L)` (`w.rot = 1`, `w.scale = L`) with `I_w = z + □_{L-2} ⊆ A_* = □_{-2}`. The lattice
point `z_* = 3^{l_*} zs` is only required to satisfy `|z - z_*|_∞ ≤ R₀/2` (which the nearest point
in `R₀ℤ^d` does), `Q_* = z_* + □_{l_*+j_d}`, `U_* = z_* + □_{l_*+j_d+4}`, and `𝒢` is the completed
σ-algebra of the shells above `l_*` and of the other shells restricted to `ℝ^d ∖ Q_*`. Then
`W_w ⊆ Q_*`, `U_* ⊆ ½D = (-1/4,1/4)^d`, and there is `G ∈ 𝒢` with
`ℙ[Gᶜ] ≤ 2 exp(-c_sg 3^{2(1-γ)g})` and `1_G 𝔼[S^♭_w | 𝒢] ≤ C_{p,γ} 𝒮^ν_p(L;n)` almost surely. -/
theorem exmax_cond (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ csg ∈ Set.Ioc (0 : ℝ) 1,
    (∀ (M : ABKModel d) (w : Window d) (α : {k : ℤ // w.scale < k} → ℝ),
      (∀ k, 0 ≤ α k) → Summable α → (∑' k, α k) ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (csg *
        (∑' k, α k * windowShellSize M.gamma k w (ω k)) ^ 2)) ∂M.P.toMeasure) ≤ 2) ∧
    ∃ jd cd : ℕ, 1 ≤ jd ∧ 2 ≤ cd ∧
    ∀ {cstar κ : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) → κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ ≥ Cδ₀,
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∃ Cpg : ℝ, 0 < Cpg ∧
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (N₁ N₂ : ℤ) (_ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂),
    let h := (blockLength κ γ).toNat
    let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
    (h : ℤ) + 2 ≤ N₂ → g + cd ≤ N₁ →
    molecularRatio M.nu γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ →
      cube w.centre (-N₁ - 2) ⊆ cube 0 (-2) →
    ∀ zs : Fin d → ℤ, (∀ i, |w.centre i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) →
    let Qs := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd)
    let Us := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)
    let 𝒢 := sigmaGT M (-N₁ + g) ⊔ sigmaLE M (-N₁ + g) Qsᶜ
    w.carrier ⊆ Qs ∧ Us ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) ∧
    ∃ G : Set (ℤ → ShellField d), MeasurableSet[𝒢] G ∧
      completedLaw M Gᶜ ≤
        ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G →
        condLExp 𝒢 (completedLaw M)
          (flatObservable (sigmaBar M) Cδ M.nu (-(N₁ + N₂)) e' p 0 w) ω ≤
          ENNReal.ofReal Cpg * structureFn M e' p (-N₁) (-(N₁ + N₂)) (by omega) := by
  obtain ⟨csg, hcsg, hGauss, H3⟩ := exmax_M3 d hd
  obtain ⟨jd, hjd1, hjd⟩ := exmax_exists_jd d
  refine ⟨csg, hcsg, hGauss, jd, jd + 6, hjd1, by omega, fun {cstar κ} hcstar hκ ↦ ?_⟩
  obtain ⟨C, hC, Cδ₀, hCδ₀, Csl, hCsl, cT, hcT, H⟩ := H3 hcstar hκ
  refine ⟨Cδ₀, hCδ₀, fun Cδ hCδ ↦ ?_⟩
  obtain ⟨c, hc, γ₀, hγ₀, H⟩ := H Cδ hCδ
  refine ⟨c, hc, γ₀, hγ₀, fun {γ p} hr ↦ ?_⟩
  obtain ⟨-, hφ, H⟩ := H hr
  let CΦ := phiCoefficient Csl (chiConstant d) (badConstant d (blockLength κ γ).toNat)
  have hCΦ0 : 0 ≤ CΦ := by dsimp [CΦ, phiCoefficient, chiConstant, badConstant]; positivity
  refine ⟨C ^ p * (7 * (1 + CΦ ^ p)), by positivity, ?_⟩
  exact exmax_cond_from_parent d hcsg hGauss hjd
    (hr.2.1.trans (hγ₀.2.trans (by norm_num))) hC hCΦ0 hφ H

end IntermittentField
