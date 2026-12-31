module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Sigma.Independence
import Algsuperdiff.Section3.Provider.BadEvents.SupMeasurability
public import Mathlib.Probability.ConditionalExpectation

/-!
# Measurability of shell sums for the inside and outside σ-algebras

AZ `sections/08-weighted.tex:162,177`. Local derivatives are limits of difference quotients
formed within the open observation region.
-/

public section

open MeasureTheory ProbabilityTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise Topology

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

private theorem shellMeasurable_deriv {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (Vec d →L[ℝ] F)] [BorelSpace (Vec d →L[ℝ] F)]
    [SecondCountableTopology F]
    {S : Set (Vec d)} (hS : IsOpen S) {f : Ω → Vec d → F}
    {D : Ω → Vec d → Vec d →L[ℝ] F}
    (hd : ∀ ω x, HasFDerivAt (f ω) (D ω x) x)
    (hm : ∀ x ∈ S, Measurable fun ω ↦ f ω x) {x : Vec d} (hx : x ∈ S) :
    Measurable fun ω ↦ D ω x := by
  classical
  have heval (v : Vec d) : Measurable fun ω ↦ D ω x v := by
    let y (n : ℕ) : Vec d := x + (n : ℝ)⁻¹ • v
    let g (n : ℕ) (ω : Ω) : F := if y n ∈ S then (n : ℝ) • (f ω (y n) - f ω x) else 0
    have hy : Tendsto y atTop (𝓝 x) := by
      have hi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
      simpa only [zero_smul, add_zero] using (hi.smul_const v).const_add x
    refine measurable_of_tendsto_metrizable (f := g) (fun n ↦ ?_) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    · by_cases hn : y n ∈ S
      · have he : g n = (n : ℝ) • ((fun ω ↦ f ω (y n)) - fun ω ↦ f ω x) :=
          funext fun ω ↦ ite_eq_left hn
        rw [he]
        exact ((hm (y n) hn).sub (hm x hx)).const_smul (n : ℝ)
      · simp only [g, ite_eq_right hn, measurable_const]
    have hlim := (hd ω x).lim v (c := fun n : ℕ ↦ (n : ℝ)) (by
      simpa only [Real.norm_natCast] using tendsto_natCast_atTop_atTop (R := ℝ))
    refine hlim.congr' ?_
    filter_upwards [hy.eventually (hS.mem_nhds hx)] with n hn
    simp only [g, ite_eq_left (show y n ∈ S from hn), y]
  let e := ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := F) (Fin d)
  have he : Measurable fun ω ↦ e (D ω x) := Measurable.of_eval fun i ↦ heval (Pi.single i 1)
  have hm' := e.symm.continuous.measurable.comp he
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hm'

theorem shellMeasurable_sSup {Ω : Type*} [MeasurableSpace Ω]
    {S : Set (Vec d)} {f : Ω → Vec d → ℝ}
    (hc : ∀ ω, Continuous (f ω)) (hn : ∀ ω x, 0 ≤ f ω x)
    (hb : ∀ ω, BddAbove (f ω '' S))
    (hm : ∀ x ∈ S, Measurable fun ω ↦ f ω x) :
    Measurable fun ω ↦ sSup (f ω '' S) := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense S
  let : Countable s := hs.to_subtype
  let g (ω : Ω) (x : s) : ℝ≥0∞ := ENNReal.ofReal (f ω (x : S))
  have hg (ω) : ENNReal.ofReal (sSup (f ω '' S)) = ⨆ x, g ω x := by
    have hle : (⨆ x, g ω x) ≤ ENNReal.ofReal (sSup (f ω '' S)) :=
      iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (le_csSup (hb ω) (Set.mem_image_of_mem _ x.1.2))
    refine le_antisymm ?_ hle
    have htop : (⨆ x, g ω x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    refine (ENNReal.ofReal_le_iff_le_toReal htop).2 (Real.sSup_le ?_ ENNReal.toReal_nonneg)
    rintro _ ⟨x, hx, rfl⟩
    exact le_on_closure (f := fun x : S ↦ f ω x) (g := fun _ ↦ (⨆ x, g ω x).toReal)
      (fun z hz ↦ (ENNReal.ofReal_le_iff_le_toReal htop).1 (le_iSup (g ω) ⟨z, hz⟩))
      ((hc ω).comp continuous_subtype_val).continuousOn continuousOn_const (hd ⟨x, hx⟩)
  have he : (fun ω ↦ sSup (f ω '' S)) = fun ω ↦ (⨆ x, g ω x).toReal := funext fun ω ↦ by
    rw [← hg, ENNReal.toReal_ofReal]
    exact Real.sSup_nonneg fun _ ⟨x, _, he⟩ ↦ he ▸ hn ω x
  rw [he]
  have hgM (x : s) : Measurable (g · x) := (hm x.1 x.1.2).ennreal_ofReal
  exact (Measurable.iSup hgM).ennreal_toReal

private theorem windowShellSize_measurable_of {Ω : Type*} [MeasurableSpace Ω]
    (γ : ℝ) (k : ℤ) (w : Window d) {j : Ω → ShellField d}
    (hj : ∀ x ∈ w.nbhd (rhoC d + 3), Measurable fun ω ↦ j ω x) :
    Measurable fun ω ↦ windowShellSize γ k w (j ω) := by
  let S := w.nbhd (rhoC d + 3)
  have hS : IsOpen S := AnomalousScaling.Weighted.wtIsOpen_nbhd w _
  let D := fun ω x ↦ ShellField.deriv (j ω) x
  let H := fun ω x ↦ ShellField.secondDeriv (j ω) x
  let : BorelSpace (Mat d) := Provider.BadEvents.instBorelSpaceMatElementwise d
  let : SecondCountableTopology (MatrixDerivative d) := Provider.BadEvents.instSecondCountableDerivCarrier d
  have hD (x : Vec d) (hx : x ∈ S) : Measurable (D · x) :=
    shellMeasurable_deriv hS (fun ω ↦ ShellField.hasFDerivAt (j ω)) hj hx
  have hH (x : Vec d) (hx : x ∈ S) : Measurable (H · x) :=
    shellMeasurable_deriv hS (fun ω ↦ (j ω).deriv_hasFDerivAt) hD hx
  have h₁ (ω) : Continuous fun x ↦ matrixDerivativeNorm (D ω x) :=
    matrixDerivativeNorm_continuous.comp (j ω).deriv.continuous
  have h₂ (ω) : Continuous fun x ↦ matrixSecondDerivativeNorm (H ω x) :=
    matrixSecondDerivativeNorm_continuous.comp (j ω).secondDeriv.continuous
  exact measurable_const.mul ((shellMeasurable_sSup h₁
    (fun _ _ ↦ matrixDerivativeNorm_nonneg _) (fun ω ↦ bddAbove_image_nbhd (h₁ ω) w _)
      (fun x hx ↦ matrixDerivativeNorm_continuous.measurable.comp (hD x hx))).const_mul _ |>.add
    ((shellMeasurable_sSup h₂ (fun _ _ ↦ matrixSecondDerivativeNorm_nonneg _)
      (fun ω ↦ bddAbove_image_nbhd (h₂ ω) w _)
      (fun x hx ↦ matrixSecondDerivativeNorm_continuous.measurable.comp (hH x hx))).const_mul _))

private theorem measurable_windowShellSum_localSigma (M : ABKModel d) (γ : ℝ) (top : ℤ)
    (w : Window d) :
    Measurable[localSigma M w top] (fun ω ↦ windowShellSum γ top w ω) := by
  refine @measurable_windowShellSum d _ (localSigma M w top) γ top w id fun k hk ↦ ?_
  refine @windowShellSize_measurable_of d _ (localSigma M w top) γ k w (· k) fun x hx ↦ ?_
  apply Measurable.of_comap_le
  unfold localSigma sigmaLE completion
  exact (le_iSup₂_of_le k (Finset.mem_Ioc.1 hk).2
    (le_iSup₂ (f := fun x (_ : x ∈ w.nbhd (rhoC d + 3)) ↦
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) x hx)).trans le_sup_left

/-- The upper shell sum only depends on the shells above the window's scale. -/
theorem measurable_windowShellSum_outsideSigma (M : ABKModel d) (γ : ℝ) (top : ℤ) (w : Window d) :
    Measurable[outsideSigma M w] (fun ω ↦ windowShellSum γ top w ω) := by
  refine @measurable_windowShellSum d _ (outsideSigma M w) γ top w id fun k hk ↦ ?_
  refine (measurable_windowShellSize γ k w).comp ?_
  refine measurable_iff_comap_le.2 (le_trans ?_ le_sup_left)
  unfold sigmaGT completion
  exact (le_iSup₂ (f := fun k (_ : w.scale < k) ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
      k (Finset.mem_Ioc.1 hk).1).trans le_sup_left

/-- **Lemma `l.wt.shells`(d)**: the child band is measurable for both the child's outside
and the parent's inside σ-algebras. The latter is independent of the parent's outside. -/
theorem childBand_measurable_indep (M : ABKModel d) (hrange : PointRangeDependence M)
    {n : ℤ} {h r : ℕ} {V w : Window d} {cV : ℤ} (hcV : V.scale ≤ cV)
    (hw : IsTreeWindow n h r V w) (hh : rhoC d + 3 ≤ (3 : ℝ) ^ h)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d 0 h) :
    let v := childWindow h w z
    let Z := fun ω ↦ windowShellSum M.gamma (v.scale + h) v ω
    Measurable[outsideSigma M v ⊓ insideSigma M w] Z ∧
      Indep (MeasurableSpace.comap Z inferInstance) (outsideSigma M w) M.P.toMeasure := by
  let v := childWindow h w z
  let Z := fun ω ↦ windowShellSum M.gamma (v.scale + h) v ω
  obtain ⟨hc, _, _, _, hLI, _, _⟩ := treeWindow_child_sigma M hrange hcV hw hh hz
  have he : treeCutoff h V cV v = v.scale + h := by
    rw [hc]
    exact (sub_add_cancel w.scale (h : ℤ)).symm
  have hI : Measurable[insideSigma M w] Z :=
    (measurable_windowShellSum_localSigma M M.gamma (v.scale + h) v).mono (he ▸ hLI) le_rfl
  exact ⟨Measurable.of_comap_le (le_inf (measurable_windowShellSum_outsideSigma M M.gamma _ v).comap_le
    hI.comap_le), indep_of_indep_of_le_left (indep_insideSigma_outsideSigma M hrange w) hI.comap_le⟩

end AnomalousScaling.Weighted
