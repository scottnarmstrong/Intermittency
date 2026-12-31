module

public import SpontaneousStochasticity.Reinsert.Close.EvenCarriers
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Reinsert.Pair.EvenAverage
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Reinsert.Close.KernelAverage
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # On-carrier identification of the even forcing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks Radial Algsuperdiff.Section3.Cutoff
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise

private theorem reinsertion_kernel_half_map {d : ℕ} {η : Measure (Vec d)}
    {S : Set (Vec d)} (hS : IsCompact S) (hη : ∀ᵐ x ∂η, x ∈ S)
    (A : CoeffField d) (hA : Continuous A) (u v : Vec d → HilbertVec d)
    (hu : Integrable u η) (hv : Integrable v η) (t : ℝ) :
    (∫ x, matToHilbertOperator d (A x) ((1 / 2 : ℝ) • (u x + t • v x)) ∂η) =
      (1 / 2 : ℝ) • ((∫ x, matToHilbertOperator d (A x) (u x) ∂η) +
        t • ∫ x, matToHilbertOperator d (A x) (v x) ∂η) := by
  have hi := reinsertion_kernel_flux_integrable hS hη hA hu
  have hj := reinsertion_kernel_flux_integrable hS hη hA hv
  simp only [map_smul, map_add]
  rw [integral_smul]
  congr 1
  calc
    _ = (∫ x, matToHilbertOperator d (A x) (u x) ∂η) +
        ∫ x, t • matToHilbertOperator d (A x) (v x) ∂η := by
      simpa only [Pi.smul_apply] using integral_add hi (hj.smul t)
    _ = _ := by rw [integral_smul]

private theorem reinsertion_even_kernel_split {d : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (ρ : Vec d → ℝ) {η : Measure (Vec d)} {S Q Q' : Set (Vec d)}
    (hS : IsCompact S) (hη : ∀ᵐ x ∂η, x ∈ S)
    (hQavg : ∀ f : Vec d → HilbertVec d, (∫ x, f x ∂η) = ∫ x in Q, ρ x • f x)
    (hQ'avg : ∀ f : Vec d → HilbertVec d, (∫ x, f x ∂η) = ∫ x in Q', ρ x • f x)
    (a b k : CoeffField d) (ha : Continuous a) (hb : Continuous b) (hk : Continuous k)
    (we wo : Vec d → HilbertVec d) (hwe : Integrable we η) (hwo : Integrable wo η)
    (Btr : Mat d) :
    let L := matToHilbertOperator d
    let A (y : Vec d) := σ⁻¹ • a y + σ⁻¹ • b y
    let K (y : Vec d) := σ⁻¹ • k y
    let We := ∫ y, we y ∂η
    let Wo := ∫ y, wo y ∂η
    let R (H : CoeffField d) (w : Vec d → HilbertVec d) := σ⁻¹ •
      ∫ y in Q, ρ y • L (H y - H 0) (w y)
    let R₂ := σ⁻¹ • ∫ y in Q', ρ y • L (a y - scalarMatrix σ) (we y)
    ((∫ y, L (A y) (we y) ∂η) + (∫ y, L (K y) (wo y) ∂η)) - L (1 + Btr) We =
      L (σ⁻¹ • k 0) Wo + R k wo + R₂ + R b we + L (σ⁻¹ • b 0 - Btr) We := by
  intro L A K We Wo R R₂
  have hsplit (y : Vec d) : A y = 1 + σ⁻¹ • b 0 +
      σ⁻¹ • (a y - scalarMatrix σ) + σ⁻¹ • (b y - b 0) := by
    have hs : σ⁻¹ • scalarMatrix (d := d) σ = 1 := by
      change σ⁻¹ • (σ • (1 : Mat d)) = _
      rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    simp only [A, smul_sub, hs]
    abel
  have hAs : (∫ y, L (A y) (we y) ∂η) =
      L (1 + σ⁻¹ • b 0) (We) + R₂ + R b we := by
    let A₀ := 1 + σ⁻¹ • b 0
    have i₀ : Integrable (fun y => L A₀ (we y)) η :=
      reinsertion_kernel_flux_integrable hS hη continuous_const hwe
    have i₂ : Integrable (fun y => L (σ⁻¹ • (a y - scalarMatrix σ)) (we y)) η :=
      reinsertion_kernel_flux_integrable hS hη ((ha.sub continuous_const).const_smul σ⁻¹) hwe
    have i₃ : Integrable (fun y => L (σ⁻¹ • (b y - b 0)) (we y)) η :=
      reinsertion_kernel_flux_integrable hS hη ((hb.sub continuous_const).const_smul σ⁻¹) hwe
    have he (y : Vec d) : L (A y) (we y) = L A₀ (we y) +
        L (σ⁻¹ • (a y - scalarMatrix σ)) (we y) + L (σ⁻¹ • (b y - b 0)) (we y) := by
      rw [hsplit]
      change L (A₀ + σ⁻¹ • (a y - scalarMatrix σ) + σ⁻¹ • (b y - b 0)) (we y) = _
      rw [map_add, add_apply, map_add, add_apply]
    simp_rw [he]
    rw [show (∫ y, L A₀ (we y) + L (σ⁻¹ • (a y - scalarMatrix σ)) (we y) +
          L (σ⁻¹ • (b y - b 0)) (we y) ∂η) = _ from integral_add (i₀.add i₂) i₃,
      integral_add i₀ i₂]
    have hh : (∫ y, L A₀ (we y) ∂η) = L A₀ We := (L A₀).integral_comp_comm hwe
    rw [hh]
    simp only [map_smul, smul_apply, integral_smul]
    rw [hQ'avg (fun y => L (a y - scalarMatrix σ) (we y)),
      hQavg (fun y => L (b y - b 0) (we y))]
  have hKs : (∫ y, L (K y) (wo y) ∂η) = L (σ⁻¹ • k 0) (Wo) + R k wo := by
    have hs (y : Vec d) : K y = σ⁻¹ • k 0 + σ⁻¹ • (k y - k 0) := by
      simp only [K, smul_sub]
      abel
    simp_rw [hs, map_add, add_apply]
    have i₀ : Integrable (fun y => L (σ⁻¹ • k 0) (wo y)) η :=
      reinsertion_kernel_flux_integrable hS hη continuous_const hwo
    have i₁ : Integrable (fun y => L (σ⁻¹ • (k y - k 0)) (wo y)) η :=
      reinsertion_kernel_flux_integrable hS hη ((hk.sub continuous_const).const_smul σ⁻¹) hwo
    rw [integral_add i₀ i₁]
    have hh : (∫ y, L (σ⁻¹ • k 0) (wo y) ∂η) = L (σ⁻¹ • k 0) Wo :=
      (L (σ⁻¹ • k 0)).integral_comp_comm hwo
    rw [hh]
    simp only [map_smul, smul_apply, integral_smul]
    rw [hQavg (fun y => L (k y - k 0) (wo y))]
  rw [hAs, hKs]
  simp only [map_add, map_sub, add_apply, sub_apply]
  abel

private theorem reinsertion_even_flux_average {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hg : 0 < γ) (m h h₀ : ℤ) (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h)
    (ν σ : ℝ) (e : Vec d) (η : Measure (Vec d)) [IsFiniteMeasure η]
    {S : Set (Vec d)} (hS : IsCompact S) (hη : ∀ᵐ x ∂η, x ∈ S)
    (F : Option Bool → ShellGradientL2 P) :
    let κ := reinsertionBlockSkew (d := d) m h h₀
    let Φ (s : Option Bool) := shellSkewFlux ν (κ s) (fun ω => HilbertVec.ofVec e + F s ω)
    ∀ hΦ : ∀ s, MemLp (Φ s) 2 P.toMeasure,
    let J (s : Bool) := σ⁻¹ • ((hΦ (some s)).toLp (Φ (some s)) - (hΦ none).toLp (Φ none))
    let Je := (1 / 2 : ℝ) • (J false + J true)
    let w (s : Bool) ω y := shellRealization (F (some s)) ω y - shellRealization (F none) ω y
    let A (ω : ShellSequence d) x := σ⁻¹ •
      (ν • (1 : Mat d) + retainedShellSum m ∅ ∅ ω x) +
      σ⁻¹ • finiteShellIncrement ω (m + h₀) (m + h) x
    let K (ω : ShellSequence d) x := σ⁻¹ • finiteShellIncrement ω m (m + h₀) x
    let L := matToHilbertOperator d
    let Javg (ω : ShellSequence d) := ∫ y, shellRealization Je ω y ∂η
    ∀ᵐ ω ∂P.toMeasure, Javg ω =
      (∫ y, L (A ω y) ((1 / 2 : ℝ) • (w false ω y + w true ω y)) ∂η) +
      (∫ y, L (K ω y) ((1 / 2 : ℝ) • (w false ω y + (-1 : ℝ) • w true ω y)) ∂η) := by
  intro κ Φ hΦ J Je w A K L Javg
  let u (s : Bool) (ω : ShellSequence d) x := HilbertVec.ofVec e + shellRealization (F (some s)) ω x
  have hj (s : Bool) := (reinsertion_correction_average_eq hP hg m h h₀ h₀n h₀h
    ν σ e s η (F (some s)) (F none) (hΦ (some s)) (hΦ none)).2
  have hi (s : Option Bool) : ∀ᵐ ω ∂P.toMeasure, Integrable (shellRealization (F s) ω) η :=
    (ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable (F s)).measurable (Lp.memLp (F s)) η).mono
      fun _ hh => hh.integrable (by norm_num)
  filter_upwards [reinsertion_average_half_add hP η (J false) (J true),
    hj false, hj true, hi (some false), hi (some true), hi none]
    with ω hJa hJp hJm hIp hIm hI0
  have hwp : Integrable (w false ω) η := hIp.sub hI0
  have hwm : Integrable (w true ω) η := hIm.sub hI0
  have hup : Integrable (u false ω) η := (integrable_const _).add hIp
  have hum : Integrable (u true ω) η := (integrable_const _).add hIm
  have ha : Continuous (fun x => ν • (1 : Mat d) + retainedShellSum m ∅ ∅ ω x) :=
    continuous_const.add (retainedShellSum m ∅ ∅ ω).continuous
  have hb := continuous_finite_increment ω (m + h₀) (m + h)
  have hk := continuous_finite_increment ω m (m + h₀)
  have hA : Continuous (A ω) := (ha.const_smul σ⁻¹).add (hb.const_smul σ⁻¹)
  have hK : Continuous (K ω) := hk.const_smul σ⁻¹
  change Javg ω = (1 / 2 : ℝ) • ((∫ y, shellRealization (J false) ω y ∂η) +
    (∫ y, shellRealization (J true) ω y ∂η)) at hJa
  change (∫ y, shellRealization (J false) ω y ∂η) =
    ∫ y, L (A ω y) (w false ω y) + L (1 • K ω y) (u false ω y) ∂η at hJp
  change (∫ y, shellRealization (J true) ω y ∂η) =
    ∫ y, L (A ω y) (w true ω y) + L ((-1 : ℝ) • K ω y) (u true ω y) ∂η at hJm
  simp only [one_smul, neg_smul, map_neg, neg_apply] at hJp hJm
  rw [integral_add (reinsertion_kernel_flux_integrable hS hη hA hwp)
    (reinsertion_kernel_flux_integrable hS hη hK hup)] at hJp
  have hIm' : Integrable (fun y => -(L (K ω y) (u true ω y))) η :=
    (reinsertion_kernel_flux_integrable hS hη hK hum).neg
  rw [integral_add (reinsertion_kernel_flux_integrable hS hη hA hwm) hIm'] at hJm
  rw [integral_neg] at hJm
  let we (x : Vec d) := (1 / 2 : ℝ) • (w false ω x + w true ω x)
  let wo (x : Vec d) := (1 / 2 : ℝ) • (w false ω x + (-1 : ℝ) • w true ω x)
  have hweA := reinsertion_kernel_half_map hS hη (A ω) hA _ _ hwp hwm 1
  have hwoK := reinsertion_kernel_half_map hS hη (K ω) hK _ _ hup hum (-1)
  have hU (x : Vec d) : (1 / 2 : ℝ) • (u false ω x + (-1 : ℝ) • u true ω x) = wo x := by
    dsimp only [u, wo, w]
    simp only [neg_smul, one_smul]
    abel
  simp only [one_smul, neg_smul] at hweA hwoK
  have hwoK' : (∫ y, L (K ω y) (wo y) ∂η) =
      (1 / 2 : ℝ) • ((∫ y, L (K ω y) (u false ω y) ∂η) -
        (∫ y, L (K ω y) (u true ω y) ∂η)) := by
    simp only [sub_eq_add_neg, ← hU, neg_smul]
    simpa only [one_smul] using hwoK
  change Javg ω = (∫ y, L (A ω y) (we y) ∂η) + (∫ y, L (K ω y) (wo y) ∂η)
  rw [hJa, hJp, hJm, hwoK']
  change _ = (∫ y, L (A ω y) ((1 / 2 : ℝ) • (w false ω y + w true ω y)) ∂η) + _
  rw [hweA]
  simp only [smul_add, smul_sub, smul_neg]
  abel

private theorem reinsertion_even_kernel_split_signed {d : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (ρ : Vec d → ℝ) {η : Measure (Vec d)} {S Q Q' : Set (Vec d)}
    (hS : IsCompact S) (hη : ∀ᵐ x ∂η, x ∈ S)
    (hQavg : ∀ f : Vec d → HilbertVec d, (∫ x, f x ∂η) = ∫ x in Q, ρ x • f x)
    (hQ'avg : ∀ f : Vec d → HilbertVec d, (∫ x, f x ∂η) = ∫ x in Q', ρ x • f x)
    (hAllavg : ∀ f : Vec d → HilbertVec d, (∫ x, f x ∂η) = ∫ x, ρ x • f x)
    (a b k : CoeffField d) (ha : Continuous a) (hb : Continuous b) (hk : Continuous k)
    (wp wm : Vec d → HilbertVec d) (hwp : Integrable wp η) (hwm : Integrable wm η)
    (Btr : Mat d) :
    let L := matToHilbertOperator d
    let we x := (1 / 2 : ℝ) • (wp x + wm x)
    let wo x := (1 / 2 : ℝ) • (wp x + (-1 : ℝ) • wm x)
    let A (y : Vec d) := σ⁻¹ • a y + σ⁻¹ • b y
    let K (y : Vec d) := σ⁻¹ • k y
    let Wp := ∫ y, ρ y • wp y
    let Wm := ∫ y, ρ y • wm y
    let We := (1 / 2 : ℝ) • (Wp + Wm)
    let Wo := (1 / 2 : ℝ) • (Wp - Wm)
    let R (H : CoeffField d) (w : Vec d → HilbertVec d) := σ⁻¹ •
      ∫ y in Q, ρ y • L (H y - H 0) (w y)
    let R₂ := σ⁻¹ • ∫ y in Q', ρ y • L (a y - scalarMatrix σ) (we y)
    ∀ Vavg Javg : HilbertVec d,
      Vavg = We →
      Javg = ((∫ y, L (A y) (we y) ∂η) + (∫ y, L (K y) (wo y) ∂η)) →
      Javg - L (1 + Btr) Vavg =
        L (σ⁻¹ • k 0) Wo + R k wo + R₂ + R b we + L (σ⁻¹ • b 0 - Btr) We := by
  intro L we wo A K Wp Wm We Wo R R₂ Vavg Javg hV hJ
  have hwe : Integrable we η := (hwp.add hwm).smul (1 / 2 : ℝ)
  have hwo : Integrable wo η := (hwp.add (hwm.smul (-1 : ℝ))).smul (1 / 2 : ℝ)
  have hWe : (∫ y, we y ∂η) = We := by
    dsimp only [we]
    rw [integral_smul, integral_add hwp hwm, hAllavg wp, hAllavg wm]
  have hWo : (∫ y, wo y ∂η) = Wo := by
    dsimp only [wo]
    simp only [neg_smul, one_smul, ← sub_eq_add_neg]
    rw [integral_smul, integral_sub hwp hwm, hAllavg wp, hAllavg wm]
  rw [hV, hJ, ← hWe, ← hWo]
  exact reinsertion_even_kernel_split σ hσ ρ hS hη hQavg hQ'avg a b k ha hb hk we wo hwe hwo Btr

/-- At the origin, the solenoidal half-sum less the clipped coefficient
acting on the potential half-sum has the five terms of the mollified
even equation in sections/05-contraction.tex:346. The commutators here
are taken on the mollifier's support cube. -/
theorem reinsertion_even_forcing_identity {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hg : 0 < γ) (m h h₀ : ℤ) (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h)
    (ν σ : ℝ) (hσ : 0 < σ) (e : Vec d)
    (ζ : Vec d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζn : ∀ x, 0 ≤ ζ x) (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)})
    (F : Option Bool → ShellGradientL2 P) (Btr : ShellSequence d → Mat d) :
    let ρ := fun y => radialMollifier ζ m (-y)
    let η := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
    IsProbabilityMeasure η →
    let κ := reinsertionBlockSkew (d := d) m h h₀
    let Φ (s : Option Bool) := shellSkewFlux ν (κ s) (fun ω => HilbertVec.ofVec e + F s ω)
    ∀ hΦ : ∀ s, MemLp (Φ s) 2 P.toMeasure,
    let V (s : Bool) := F (some s) - F none
    let J (s : Bool) := σ⁻¹ • ((hΦ (some s)).toLp (Φ (some s)) - (hΦ none).toLp (Φ none))
    let Ve := (1 / 2 : ℝ) • (V false + V true)
    let Je := (1 / 2 : ℝ) • (J false + J true)
    let Vavg (ω : ShellSequence d) := ∫ y, shellRealization Ve ω y ∂η
    let Javg (ω : ShellSequence d) := ∫ y, shellRealization Je ω y ∂η
    let w (s : Bool) ω y := shellRealization (F (some s)) ω y - shellRealization (F none) ω y
    let W (s : Bool) ω := ∫ y, ρ y • w s ω y
    let We := (1 / 2 : ℝ) • (W false + W true)
    let Wo := (1 / 2 : ℝ) • (W false - W true)
    let a (ω : ShellSequence d) x := ν • (1 : Mat d) + retainedShellSum m ∅ ∅ ω x
    let b (ω : ShellSequence d) x := finiteShellIncrement ω (m + h₀) (m + h) x
    let k (ω : ShellSequence d) x := finiteShellIncrement ω m (m + h₀) x
    let R (H : ShellSequence d → CoeffField d) (t : ℝ) ω := σ⁻¹ •
      ∫ y in openCube (0 : Vec d) ((3 : ℝ) ^ m), ρ y •
        matToHilbertOperator d (H ω y - H ω 0)
          ((1 / 2 : ℝ) • (w false ω y + t • w true ω y))
    let R₂ (ω : ShellSequence d) := σ⁻¹ •
      ∫ y in openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1)), ρ y •
        matToHilbertOperator d (a ω y - scalarMatrix σ)
          ((1 / 2 : ℝ) • (w false ω y + w true ω y))
    let L := matToHilbertOperator d
    Vavg =ᵐ[P.toMeasure] We ∧
    ∀ᵐ ω ∂P.toMeasure,
      Javg ω - L (1 + Btr ω) (Vavg ω) =
        L (σ⁻¹ • k ω 0) (Wo ω) + R k (-1) ω + R₂ ω + R b 1 ω +
        L (σ⁻¹ • b ω 0 - Btr ω) (We ω) := by
  intro ρ η hη κ Φ hΦ V J Ve Je Vavg Javg w W We Wo a b k R R₂ L
  let : IsProbabilityMeasure η := hη
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  let Q' := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
  have hQ : MeasurableSet Q := by
    change MeasurableSet (openCube (0 : Vec d) ((3 : ℝ) ^ m))
    rw [Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hQ' : MeasurableSet Q' := by
    change MeasurableSet (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1)))
    rw [Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hQQ : Q ⊆ Q' := by
    dsimp only [Q, Q']
    rw [Classical.openCube_eq_supBall 0 (by positivity), Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  obtain ⟨hρ, hρc, hρs⟩ := Energy.block_mollifier_origin_support m hζ hζc hζs
  have hρn (x : Vec d) : 0 ≤ ρ x := mul_nonneg (by positivity) (hζn _)
  obtain ⟨hS, hQavg⟩ := reinsertion_weighted_kernel_on ρ hρ.continuous hρn hQ hρs
  have hQ'avg := (reinsertion_weighted_kernel_on ρ hρ.continuous hρn hQ' (hρs.trans hQQ)).2
  have hAllavg := (reinsertion_weighted_kernel_on ρ hρ.continuous hρn MeasurableSet.univ
    (Set.subset_univ _)).2
  let wav (s : Bool) (ω : ShellSequence d) := ∫ y, w s ω y ∂η
  have hw (s : Bool) := (reinsertion_correction_average_eq hP hg m h h₀ h₀n h₀h
    ν σ e s η (F (some s)) (F none) (hΦ (some s)) (hΦ none)).1
  have hvav : ∀ᵐ ω ∂P.toMeasure, Vavg ω = (1 / 2 : ℝ) • (wav false ω + wav true ω) := by
    filter_upwards [reinsertion_average_half_add hP η (V false) (V true), hw false, hw true]
      with ω hav h₁ h₂
    change Vavg ω = (1 / 2 : ℝ) • ((∫ y, shellRealization (V false) ω y ∂η) +
      (∫ y, shellRealization (V true) ω y ∂η)) at hav
    rw [hav, show (∫ y, shellRealization (V false) ω y ∂η) = wav false ω from h₁,
      show (∫ y, shellRealization (V true) ω y ∂η) = wav true ω from h₂]
  have hwW (s : Bool) (ω : ShellSequence d) : wav s ω = W s ω := by
    dsimp only [wav, W]
    rw [hAllavg, setIntegral_univ]
  have hVa : Vavg =ᵐ[P.toMeasure] We := hvav.mono fun ω hω => by
    rw [hω, hwW, hwW]
    rfl
  refine ⟨hVa, ?_⟩
  have hj := reinsertion_even_flux_average hP hg m h h₀ h₀n h₀h ν σ e η
    hρc.isCompact hS F hΦ
  have hi (s : Option Bool) : ∀ᵐ ω ∂P.toMeasure, Integrable (shellRealization (F s) ω) η :=
    (ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable (F s)).measurable (Lp.memLp (F s)) η).mono
      fun _ hh => hh.integrable (by norm_num)
  refine (hVa.and (hj.and ((hi (some false)).and ((hi (some true)).and (hi none))))).mono ?_
  rintro ω ⟨hVaω, hJe, hIp, hIm, hI0⟩
  have hp : Integrable (w false ω) η := hIp.sub hI0
  have hm : Integrable (w true ω) η := hIm.sub hI0
  have ha : Continuous (a ω) := continuous_const.add (retainedShellSum m ∅ ∅ ω).continuous
  have hb : Continuous (b ω) := continuous_finite_increment ω _ _
  have hk : Continuous (k ω) := continuous_finite_increment ω _ _
  have hAll (f : Vec d → HilbertVec d) : (∫ y, f y ∂η) = ∫ y, ρ y • f y := by
    rw [hAllavg, setIntegral_univ]
  simpa only [R, R₂, Wo, We, W, L, Q, Q', Pi.smul_apply, Pi.add_apply, Pi.sub_apply, one_smul] using
    reinsertion_even_kernel_split_signed σ hσ ρ hρc.isCompact hS hQavg hQ'avg hAll
    (a ω) (b ω) (k ω) ha hb hk (w false ω) (w true ω) hp hm (Btr ω) (Vavg ω) (Javg ω) hVaω hJe

end SpontaneousStochasticity.Reinsert
