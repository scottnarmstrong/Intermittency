module

public import AZCondensed.Frozen.Defs.IsShellModel
import AZCondensed.Fresh.Covariance.PointTranslation
import AZCondensed.Fresh.StationaryGradient.Translation
import Algsuperdiff.Section3.Cutoff.Symmetry
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-! A stationary realization of a continuous zero-shell limit. -/

public section

open MeasureTheory Homogenization Filter Set TopologicalSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed.Fresh.Covariance

private theorem covariance_joint_continuous_version {X Ω E : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace Ω] [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E]
    {μ : Measure Ω} {W : Ω → X → E}
    (hc : ∀ᵐ ω ∂μ, Continuous (W ω))
    (hm : ∀ x, AEMeasurable (fun ω ↦ W ω x) μ) :
    ∃ V : Ω → X → E, Measurable (Function.uncurry V) ∧ ∀ᵐ ω ∂μ, V ω = W ω := by
  classical
  have hid : StronglyMeasurable (id : X → X) := stronglyMeasurable_id
  let D := ⋃ n : ℕ, Set.range (hid.approx n)
  have hD : D.Countable := Set.countable_iUnion fun n ↦ (hid.approx n).finite_range.countable
  let : Countable D := hD.to_subtype
  have hmem (x : X) (n : ℕ) : hid.approx n x ∈ D := mem_iUnion.2 ⟨n, mem_range_self x⟩
  let good (ω : Ω) : Prop := Continuous (W ω) ∧
    ∀ x : D, W ω x.1 = (hm x.1).mk (fun u ↦ W u x.1) ω
  have hgood : ∀ᵐ ω ∂μ, good ω := by
    filter_upwards [hc, ae_all_iff.2 fun x : D ↦ (hm x.1).ae_eq_mk] with ω hw he
    exact ⟨hw, he⟩
  obtain ⟨N, hN, hNm, hN₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  let V (ω : Ω) (x : X) := Nᶜ.indicator (fun u ↦ W u x) ω
  have hNae : ∀ᵐ ω ∂μ, ω ∉ N := by
    rw [ae_iff]
    simp only [not_not]
    exact hN₀
  have hgood' (ω : Ω) (hω : ω ∉ N) : good ω := by
    by_contra hn
    exact hω (hN hn)
  have hVc (ω : Ω) : Continuous (V ω) := by
    by_cases h : ω ∈ N
    · have he : V ω = fun _ ↦ 0 := funext fun _ ↦ indicator_of_notMem (by simpa using h) _
      rw [he]
      exact continuous_const
    · have he : V ω = W ω := funext fun _ ↦ indicator_of_mem h _
      rw [he]
      exact (hgood' ω h).1
  have hVm (x : X) : Measurable (fun ω ↦ V ω x) := by
    let A (n : ℕ) := Nᶜ.indicator ((hm (hid.approx n x)).mk (fun ω ↦ W ω (hid.approx n x)))
    have hA (n : ℕ) : Measurable (A n) := (hm (hid.approx n x)).measurable_mk.indicator hNm.compl
    refine measurable_of_tendsto_metrizable hA (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases h : ω ∈ N
    · have he (n : ℕ) : A n ω = 0 := indicator_of_notMem (by simpa using h) _
      have hv : V ω x = 0 := indicator_of_notMem (by simpa using h) _
      rw [hv]
      exact tendsto_const_nhds.congr (fun n ↦ (he n).symm)
    · have he (n : ℕ) : A n ω = V ω (hid.approx n x) := by
        dsimp only [A, V]
        rw [indicator_of_mem h, indicator_of_mem h]
        exact ((hgood' ω h).2 ⟨_, hmem x n⟩).symm
      exact ((hVc ω).continuousAt.tendsto.comp (hid.tendsto_approx x)).congr (fun n ↦ (he n).symm)
  exact ⟨V, (measurable_uncurry_of_continuous_of_measurable hVc hVm).comp measurable_swap,
    hNae.mono fun _ h ↦ funext fun _ ↦ indicator_of_mem h _⟩

private theorem covariance_shrinking_translate {d : ℕ} (u : Vec d → ℝ) (x : Vec d) :
    shrinkingAverageLimit (fun y ↦ u (y + x)) 0 = shrinkingAverageLimit u x := by
  have hu : translateSet (-x) (univ : Set (Vec d)) = univ := by
    ext y
    simp only [mem_translateSet_iff_sub_mem, mem_univ]
  have h := shrinkingAverageLimit_translate (-x)
    (U := univ) (x := 0) (u := u) (v := fun y ↦ u (y + x))
    (Eventually.of_forall fun y ↦ by rw [sub_neg_eq_add]) (by rw [hu]; exact isOpen_univ)
    (by rw [hu]; exact mem_univ _)
  simpa only [zero_sub, neg_neg] using h

/-- A continuous process with pointwise stationary shell readouts admits a
measurable zero-shell readout realizing its full paths almost surely. -/
theorem exists_shell_readout_realizing_continuous_paths {d : ℕ} (M : ABKModel d)
    {W : (ℤ → ShellField d) → Vec d → Mat d} {F : ShellField d → Mat d}
    (hF : Measurable F) (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω))
    (hpt : ∀ x : Vec d, (fun ω ↦ W ω x) =ᵐ[M.P.toMeasure]
      (fun ω ↦ F (ShellField.translate x (ω 0)))) :
    ∃ H : ShellField d → Mat d, Measurable H ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ x, H (ShellField.translate x (ω 0)) = W ω x := by
  let μ := M.P.toMeasure
  let G (j : ShellField d) (x : Vec d) := F (ShellField.translate x j)
  have hG : Measurable (Function.uncurry G) :=
    hF.comp (measurable_shell_translate_joint.comp measurable_swap)
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ)
    infer_instance
  obtain ⟨V, hV, hVeq⟩ := covariance_joint_continuous_version hW fun x ↦
    (hF.comp ((ShellField.measurable_translate x).comp
      (ShellField.measurable_shellCoordinate 0))).aemeasurable.congr (hpt x).symm
  have hjoint : Measurable (fun p : (ℤ → ShellField d) × Vec d ↦ G (p.1 0) p.2) :=
    hG.comp (((ShellField.measurable_shellCoordinate 0).comp measurable_fst).prodMk measurable_snd)
  have hp (i l : Fin d) : ∀ᵐ p ∂(volume : Measure (Vec d)).prod μ,
      V p.2 p.1 i l = G (p.2 0) p.1 i l := by
    have hV' := (measurable_pi_apply l).comp
      ((measurable_pi_apply i).comp (hV.comp measurable_swap))
    have hG' := (measurable_pi_apply l).comp
      ((measurable_pi_apply i).comp (hjoint.comp measurable_swap))
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hV' hG')).2
    filter_upwards with x
    filter_upwards [hpt x, hVeq] with ω h₁ h₂
    exact congrFun (congrFun ((congrFun h₂ x).trans h₁) i) l
  have hpair : ∀ᵐ p ∂(volume : Measure (Vec d)).prod μ, V p.2 p.1 = G (p.2 0) p.1 :=
    (ae_all_iff.2 fun i ↦ ae_all_iff.2 (hp i)).mono fun _ h ↦
      funext fun i ↦ funext (h i)
  have hsp := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := volume)).quasiMeasurePreserving.ae hpair)
  let H (j : ShellField d) : Mat d := fun i l ↦
    shrinkingAverageLimit (fun x ↦ G j x i l) 0
  have hH : Measurable H := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro l
    have hg : Measurable (fun p : ShellField d × Vec d ↦ G p.1 p.2 i l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hG)
    have hA (n : ℕ) :
        Measurable (fun j : ShellField d ↦ shrinkingBallAverage (fun x ↦ G j x i l) 0 n) := by
      simp only [shrinkingBallAverage, average_eq, smul_eq_mul]
      exact ((hg.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (euclideanBall 0 ((n : ℝ) + 1)⁻¹))).measurable).const_mul _
    exact (StronglyMeasurable.limUnder (l := atTop) fun n ↦ (hA n).stronglyMeasurable).measurable
  refine ⟨H, hH, ?_⟩
  filter_upwards [hsp, hVeq, hW] with ω hω hVW hCW
  intro x
  ext i l
  let u (y : Vec d) := G (ω 0) y i l
  have hshift (y : Vec d) :
      G (ShellField.translate x (ω 0)) y i l = u (y + x) := by
    have h : ShellField.translate y (ShellField.translate x (ω 0)) =
        ShellField.translate (y + x) (ω 0) := by
      apply ShellField.ext
      intro z
      simp only [ShellField.translate_apply, add_assoc]
    exact congrArg (fun j ↦ F j i l) h
  change shrinkingAverageLimit (fun y ↦ G (ShellField.translate x (ω 0)) y i l) 0 = _
  rw [funext hshift, covariance_shrinking_translate]
  apply shrinkingAverageLimit_eq_of_local (r := 1) zero_lt_one
    ((continuous_apply l).comp ((continuous_apply i).comp hCW)).continuousOn
  filter_upwards [ae_restrict_of_ae hω] with y hy
  exact congrFun (congrFun ((congrFun hVW y).symm.trans hy) i) l

end AZCondensed.Fresh.Covariance
