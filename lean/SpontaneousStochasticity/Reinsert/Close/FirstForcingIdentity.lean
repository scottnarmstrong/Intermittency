module

public import SpontaneousStochasticity.Reinsert.Close.FirstFluxIdentity
public import SpontaneousStochasticity.Radial.Mollifier
public import SpontaneousStochasticity.Reinsert.Close.KernelForcing
import SpontaneousStochasticity.Reinsert.Close.KernelAverage
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Blocks.ValueMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # On-carrier identification of the first-order forcing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks Radial Algsuperdiff.Section3.Cutoff
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise

/-- At the origin, the sample-space load seen by the inverse agrees almost
everywhere with the five physical flux terms in sections/05-contraction.tex:325–327.
The cutoff term is taken on the enlarged radial test cube. -/
theorem reinsertion_first_forcing_identity {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hg : 0 < γ) (m h h₀ : ℤ) (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h)
    (ν σ : ℝ) (hσ : 0 < σ) (e : Vec d) (s : Bool)
    (ζ : Vec d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζn : ∀ x, 0 ≤ ζ x) (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)})
    (F F₀ : ShellGradientL2 P) (Btr : ShellSequence d → Mat d) :
    let ρ := fun y => radialMollifier ζ m (-y)
    let η := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
    IsProbabilityMeasure η →
    let κ := reinsertionBlockSkew (d := d) m h h₀ (some s)
    let κ₀ := reinsertionBlockSkew (d := d) m h h₀ none
    let Φ := shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)
    let Φ₀ := shellSkewFlux ν κ₀ (fun ω => HilbertVec.ofVec e + F₀ ω)
    ∀ (hΦ : MemLp Φ 2 P.toMeasure) (hΦ₀ : MemLp Φ₀ 2 P.toMeasure),
    let V := F - F₀
    let J := σ⁻¹ • (hΦ.toLp Φ - hΦ₀.toLp Φ₀)
    let Vavg (ω : ShellSequence d) := ∫ y, shellRealization V ω y ∂η
    let Javg (ω : ShellSequence d) := ∫ y, shellRealization J ω y ∂η
    let g (G : ShellGradientL2 P) := Interfaces.Energy.blockGradientRealization e G
    let v (G : ShellGradientL2 P) ω := ∫ y, ρ y • HilbertVec.ofVec (g G ω y)
    let a (ω : ShellSequence d) x := ν • (1 : Mat d) + retainedShellSum m ∅ ∅ ω x
    let b (ω : ShellSequence d) x := finiteShellIncrement ω (m + h₀) (m + h) x
    let k (ω : ShellSequence d) x := finiteShellIncrement ω m (m + h₀) x
    let R (H : ShellSequence d → CoeffField d) (G : ShellGradientL2 P) ω := σ⁻¹ •
      ∫ y in openCube (0 : Vec d) ((3 : ℝ) ^ m), ρ y •
        HilbertVec.ofVec (matVecMul (H ω y - H ω 0) (g G ω y))
    let R₂ (ω : ShellSequence d) := σ⁻¹ •
      ∫ y in openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1)), ρ y •
        HilbertVec.ofVec (matVecMul (a ω y - scalarMatrix σ)
          ((shellRealization F ω y).toVec - (shellRealization F₀ ω y).toVec))
    let t := if s then -(1 : ℝ) else 1
    let L := matToHilbertOperator d
    (∀ᵐ ω ∂P.toMeasure, Vavg ω = v F ω - v F₀ ω) ∧
    ∀ᵐ ω ∂P.toMeasure,
      Javg ω - L (1 + Btr ω) (Vavg ω) =
        t • L (σ⁻¹ • k ω 0) (v F ω) +
        t • R k F ω +
        R₂ ω +
        (R b F ω - R b F₀ ω) +
        L (σ⁻¹ • b ω 0 - Btr ω) (v F ω - v F₀ ω) := by
  intro ρ η hη κ κ₀ Φ Φ₀ hΦ hΦ₀ V J Vavg Javg g v a b k R R₂ t L
  let : IsProbabilityMeasure η := hη
  let u (G : ShellGradientL2 P) (ω : ShellSequence d) x :=
    HilbertVec.ofVec e + shellRealization G ω x
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  let Q' := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
  have hr : 0 < (3 : ℝ) ^ m := by positivity
  have hr' : 0 < (3 : ℝ) ^ (m + 1) := by positivity
  have hQ : MeasurableSet Q := by
    change MeasurableSet (openCube (0 : Vec d) ((3 : ℝ) ^ m))
    rw [Classical.openCube_eq_supBall 0 hr]
    exact Metric.isOpen_ball.measurableSet
  have hQ' : MeasurableSet Q' := by
    change MeasurableSet (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1)))
    rw [Classical.openCube_eq_supBall 0 hr']
    exact Metric.isOpen_ball.measurableSet
  have hQQ : Q ⊆ Q' := by
    dsimp only [Q, Q']
    rw [Classical.openCube_eq_supBall 0 hr, Classical.openCube_eq_supBall 0 hr']
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  obtain ⟨hρ, hρc, hρs⟩ := Energy.block_mollifier_origin_support m hζ hζc hζs
  have hρn (x : Vec d) : 0 ≤ ρ x := mul_nonneg (by positivity) (hζn _)
  obtain ⟨hS, hQavg⟩ := reinsertion_weighted_kernel_on ρ hρ.continuous hρn hQ hρs
  have hQ'avg := (reinsertion_weighted_kernel_on ρ hρ.continuous hρn hQ' (hρs.trans hQQ)).2
  have hAllavg := (reinsertion_weighted_kernel_on ρ hρ.continuous hρn MeasurableSet.univ
    (Set.subset_univ _)).2
  have hu (G : ShellGradientL2 P) :
      ∀ᵐ ω ∂P.toMeasure, Integrable (u G ω) η := by
    let f : ShellSequence d → HilbertVec d := fun ω => HilbertVec.ofVec e + G ω
    have hf : MemLp f 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp G)
    have hfm : Measurable f := measurable_const.add (Lp.stronglyMeasurable G).measurable
    exact (ae_memLp_two_shellRealization hP hfm hf η).mono fun _ h => h.integrable (by norm_num)
  have he (G : ShellGradientL2 P) (ω : ShellSequence d) (x : Vec d) :
      u G ω x = HilbertVec.ofVec (g G ω x) := by
    change _ = (HilbertVec.ofVecL d) (e + (shellRealization G ω x).toVec)
    rw [map_add]
    change _ = HilbertVec.ofVec e + HilbertVec.ofVec (shellRealization G ω x).toVec
    rw [HilbertVec.ofVec_toVec]
  have hdiff (ω : ShellSequence d) : u F ω - u F₀ ω =
      fun x => shellRealization F ω x - shellRealization F₀ ω x := by
    funext x
    simp only [Pi.sub_apply, u]
    abel
  have hVv (G : ShellGradientL2 P) (ω : ShellSequence d) :
      (∫ y, u G ω y ∂η) = v G ω := by
    rw [hAllavg, setIntegral_univ]
    simp only [he, v]
  have hcomm (H : ShellSequence d → CoeffField d) (G : ShellGradientL2 P) (ω : ShellSequence d) :
      σ⁻¹ • (∫ x, L (H ω x - H ω 0) (u G ω x) ∂η) = R H G ω := by
    rw [hQavg]
    simp only [he, R]
    rfl
  have hcut (ω : ShellSequence d) :
      σ⁻¹ • (∫ x, L (a ω x - scalarMatrix σ) ((u F ω - u F₀ ω) x) ∂η) = R₂ ω := by
    rw [hQ'avg, hdiff]
    apply congrArg (σ⁻¹ • ·)
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => congrArg (ρ x • ·) ?_
    let X := shellRealization F ω x
    let Y := shellRealization F₀ ω x
    have hT : HilbertVec.ofVec (X.toVec - Y.toVec) = X - Y := by
      change (HilbertVec.ofVecL d) (X.toVec - Y.toVec) = X - Y
      rw [map_sub]
      exact congrArg₂ (· - ·) (HilbertVec.ofVec_toVec X) (HilbertVec.ofVec_toVec Y)
    change L (a ω x - scalarMatrix σ) (X - Y) =
      HilbertVec.ofVec (matVecMul (a ω x - scalarMatrix σ) (X.toVec - Y.toVec))
    rw [← hT]
    rfl
  obtain ⟨hV, hJ⟩ := reinsertion_correction_average_eq hP hg m h h₀ h₀n h₀h ν σ e s η F F₀ hΦ hΦ₀
  have hVa : ∀ᵐ ω ∂P.toMeasure, Vavg ω = v F ω - v F₀ ω := by
    filter_upwards [hV, hu F, hu F₀] with ω hVω huω hu₀ω
    change Vavg ω = _ at hVω
    rw [hVω, ← hdiff, Pi.sub_def, integral_sub huω hu₀ω, hVv, hVv]
  refine ⟨hVa, ?_⟩
  filter_upwards [hV, hJ, hu F, hu F₀] with ω hVω hJω huω hu₀ω
  have ha : Continuous (a ω) := continuous_const.add (retainedShellSum m ∅ ∅ ω).continuous
  have hb : Continuous (b ω) := continuous_finite_increment ω _ _
  have hk : Continuous (k ω) := continuous_finite_increment ω _ _
  have hFrc := reinsertion_kernel_forcing η hρc.isCompact hS σ hσ t (a ω) (b ω) (k ω)
    ha hb hk (Btr ω) (u F ω) (u F₀ ω) huω hu₀ω
  dsimp only at hFrc
  simp only [hVv] at hFrc
  change Vavg ω = _ at hVω
  change Javg ω = _ at hJω
  rw [← hcomm k F ω, ← hcomm b F ω, ← hcomm b F₀ ω, ← hcut, hVω, hJω]
  simpa only [hdiff] using hFrc

end SpontaneousStochasticity.Reinsert
