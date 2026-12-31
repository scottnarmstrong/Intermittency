module

public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
import AZCondensed.Fresh.StationaryGradient.WeakHarmonic
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
public import AZCondensed.Frozen.Defs.IsShellModel
import AZCondensed.Fresh.StationaryGradient.Ergodicity
import AZCondensed.Fresh.StationaryGradient.Translation
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Prod

/-! # A stationary harmonic function of the zero shell is constant -/

public section

open MeasureTheory ProbabilityTheory
open Homogenization (Vec euclideanCoordLaplacian)
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal

namespace AZCondensed

variable {m : ℕ}

private theorem weighted_square_integrable {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {ν : Measure X} {μ : Measure Ω} [SFinite μ]
    {K : X → ℝ} (hK : Measurable K) (hKi : Integrable K ν) (hK0 : ∀ x, 0 ≤ K x)
    {A : X × Ω → ℝ} (hA : Measurable A) (E : ℝ)
    (hAint : ∀ x, Integrable (fun j ↦ A (x, j) ^ 2) μ)
    (hE : ∀ x, ∫ j, A (x, j) ^ 2 ∂μ = E) :
    Integrable (fun q ↦ K q.1 * A q ^ 2) (ν.prod μ) := by
  refine (integrable_prod_iff ((hK.comp measurable_fst).mul
    (hA.pow_const 2)).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x ↦ (hAint x).const_mul (K x)
  · have heq : ∀ x : X, ∫ j, ‖K x * A (x, j) ^ 2‖ ∂μ = K x * E := by
      intro x
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK0 x) (sq_nonneg _))]
      rw [integral_const_mul, hE x]
    have heq' : (fun x : X ↦ ∫ j, ‖K x * A (x, j) ^ 2‖ ∂μ) =
        fun x ↦ K x * E := funext heq
    change Integrable (fun x : X ↦ ∫ j, ‖K x * A (x, j) ^ 2‖ ∂μ) ν
    rw [heq']
    exact hKi.mul_const E

private theorem weighted_variance_zero {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {ν : Measure X} [SFinite ν] {μ : Measure Ω} [SFinite μ]
    {K : X → ℝ} (hK : Measurable K) (hKi : Integrable K ν) (hK0 : ∀ x, 0 ≤ K x)
    {A : X × Ω → ℝ} (hA : Measurable A) {f : Ω → ℝ} (hf : Measurable f)
    (hf_sq : Integrable (fun j ↦ f j ^ 2) μ)
    (hAint : ∀ x, Integrable (fun j ↦ A (x, j) ^ 2) μ)
    (hE : ∀ x, ∫ j, A (x, j) ^ 2 ∂μ = ∫ j, f j ^ 2 ∂μ)
    (hmean : ∀ᵐ j ∂μ, ∫ x, K x * A (x, j) ∂ν = (∫ x, K x ∂ν) * f j) :
    (fun q ↦ K q.1 * (A q - f q.2) ^ 2) =ᵐ[ν.prod μ] 0 := by
  let B := fun q : X × Ω ↦ f q.2
  have hB : Measurable B := hf.comp measurable_snd
  let E := ∫ j, f j ^ 2 ∂μ
  let M := ∫ x, K x ∂ν
  have hAsq := weighted_square_integrable hK hKi hK0 hA E hAint hE
  have hBsq : Integrable (fun q ↦ K q.1 * B q ^ 2) (ν.prod μ) := hKi.mul_prod hf_sq
  have hAB : Integrable (fun q ↦ K q.1 * (A q * B q)) (ν.prod μ) := by
    apply Integrable.mono' ((hAsq.add hBsq).const_mul (1 / 2 : ℝ))
      ((hK.comp measurable_fst).mul (hA.mul hB)).aestronglyMeasurable
    filter_upwards with q
    change ‖K q.1 * (A q * B q)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 q.1), abs_mul]
    change K q.1 * (|A q| * |B q|) ≤ 1 / 2 * (K q.1 * A q ^ 2 + K q.1 * B q ^ 2)
    have h : |A q| * |B q| ≤ (A q ^ 2 + B q ^ 2) / 2 := by
      nlinarith [sq_nonneg (|A q| - |B q|), sq_abs (A q), sq_abs (B q)]
    nlinarith [mul_le_mul_of_nonneg_left h (hK0 q.1)]
  have heA : ∫ q, K q.1 * A q ^ 2 ∂(ν.prod μ) = M * E := by
    rw [integral_prod _ hAsq]
    simp_rw [integral_const_mul, show ∀ y, (∫ j, A (y, j) ^ 2 ∂μ) = E from hE]
    rw [integral_mul_const]
  have heB : ∫ q, K q.1 * B q ^ 2 ∂(ν.prod μ) = M * E := by
    rw [integral_prod _ hBsq]
    simp_rw [integral_const_mul]
    change (∫ x, K x * E ∂ν) = _
    rw [integral_mul_const]
  have heAB : ∫ q, K q.1 * (A q * B q) ∂(ν.prod μ) = M * E := by
    rw [integral_prod _ hAB, integral_integral_swap hAB]
    have he : ∀ᵐ j ∂μ, ∫ y, K y * (A (y, j) * B (y, j)) ∂ν =
        M * f j ^ 2 := by
      filter_upwards [hmean] with j hj
      have heq : ∀ y, K y * (A (y, j) * B (y, j)) = (K y * A (y, j)) * f j := by
        intro y
        dsimp [B]
        ring
      rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_mul_const, hj]
      ring
    rw [integral_congr_ae he, integral_const_mul]
  let D := fun q ↦ K q.1 * (A q - B q) ^ 2
  have hD_eq : D = (fun q ↦ K q.1 * A q ^ 2) + (fun q ↦ K q.1 * B q ^ 2) -
      (fun q ↦ 2 * (K q.1 * (A q * B q))) := by
    funext q
    simp only [D, Pi.add_apply, Pi.sub_apply]
    ring
  have hD : Integrable D (ν.prod μ) := by
    rw [hD_eq]
    exact (hAsq.add hBsq).sub (hAB.const_mul 2)
  have hzero : ∫ q, D q ∂(ν.prod μ) = 0 := by
    rw [hD_eq]
    calc
      _ = (∫ q, (K q.1 * A q ^ 2 + K q.1 * B q ^ 2) ∂(ν.prod μ)) -
          ∫ q, 2 * (K q.1 * (A q * B q)) ∂(ν.prod μ) :=
        integral_sub (hAsq.add hBsq) (hAB.const_mul 2)
      _ = 0 := by
        rw [show (∫ q, K q.1 * A q ^ 2 + K q.1 * B q ^ 2 ∂(ν.prod μ)) =
          (∫ q, K q.1 * A q ^ 2 ∂(ν.prod μ)) + ∫ q, K q.1 * B q ^ 2 ∂(ν.prod μ)
          from integral_add hAsq hBsq, integral_const_mul, heA, heB, heAB]
        ring
  exact (integral_eq_zero_iff_of_nonneg (fun q : X × Ω ↦ mul_nonneg (hK0 q.1) (sq_nonneg (A q - B q))) hD).mp hzero

private theorem harmonic_shell_invariant
    (P : ProbabilityMeasure (ℤ → ShellField (m + 1))) (hJ1 : ShellLawJ1 (m + 1) P)
    (f : ShellField (m + 1) → ℝ) (hf : Measurable f)
    (hf₂ : MemLp f 2 (ShellField.zeroShellLaw P).toMeasure)
    (hh : ∀ᵐ j ∂(ShellField.zeroShellLaw P).toMeasure,
      Continuous (fun x ↦ f (ShellField.translate x j)) ∧
        IsWeaklyHarmonicOn Set.univ (fun x ↦ f (ShellField.translate x j))) :
    ∀ x : Vec (m + 1), (fun j ↦ f (ShellField.translate x j)) =ᵐ[
      (ShellField.zeroShellLaw P).toMeasure] f := by
  let μ := (ShellField.zeroShellLaw P).toMeasure
  have hp (x : Vec (m + 1)) : MeasurePreserving (ShellField.translate x) μ μ :=
    ⟨ShellField.measurable_translate x, hJ1.stationary x⟩
  have hf_sq : Integrable (fun j ↦ f j ^ 2) μ := hf₂.integrable_sq
  let A := fun q : Vec (m + 1) × ShellField (m + 1) ↦ f (ShellField.translate q.1 q.2)
  have hA : Measurable A := hf.comp measurable_shell_translate_joint
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [ShellField.translate_zero]
    rfl
  let r := 3 * euclideanNorm x / 2
  have hnorm : 0 < euclideanNorm x :=
    lt_of_le_of_ne (euclideanNorm_nonneg _) (Ne.symm (mt euclideanNorm_eq_zero_iff.mp hx))
  have hr : 0 < r := by dsimp [r]; positivity
  let K := fun y : Vec (m + 1) ↦ mollifierProfile m r (euclideanNorm y)
  have hK : Continuous K := (contDiff_mollifierKernel hr).continuous
  have hKc : HasCompactSupport K := hasCompactSupport_mollifierKernel hr
  have hKi : Integrable K volume := hK.integrable_of_hasCompactSupport hKc
  have hK0 : ∀ y, 0 ≤ K y := fun y ↦ mollifierProfile_nonneg hr _
  have hmass : ∫ y, K y = mollifierMass m r := by
    simpa [K] using integral_mollifierProfile_comp m r (0 : Vec (m + 1))
  let E := ∫ j, f j ^ 2 ∂μ
  have hE (y : Vec (m + 1)) : ∫ j, f (ShellField.translate y j) ^ 2 ∂μ = E := by
    change ∫ j, (fun j ↦ f j ^ 2) (ShellField.translate y j) ∂μ = E
    rw [← integral_map (hp y).measurable.aemeasurable
      ((hf.pow_const 2).aestronglyMeasurable : AEStronglyMeasurable
        (fun j ↦ f j ^ 2) (Measure.map (ShellField.translate y) μ))]
    rw [(hp y).map_eq]
  have hmean : ∀ᵐ j ∂μ, ∫ y, K y * A (y, j) = (∫ y, K y) * f j := by
    filter_upwards [hh] with j hj
    have hav := weakHarmonic_mollify_eq hj.1 hj.2 hr (0 : Vec (m + 1))
    change (∫ y, f (ShellField.translate y j) *
      mollifierProfile m r (euclideanNorm (y - 0))) / mollifierMass m r =
        f (ShellField.translate 0 j) at hav
    simp only [sub_zero, ShellField.translate_zero] at hav
    rw [hmass, mul_comm, ← (div_eq_iff (mollifierMass_pos hr).ne').mp hav]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      change K y * f (ShellField.translate y j) = f (ShellField.translate y j) * K y
      ring)
  let D := fun q : Vec (m + 1) × ShellField (m + 1) ↦ K q.1 * (A q - f q.2) ^ 2
  have hae : D =ᵐ[volume.prod μ] 0 := weighted_variance_zero hK.measurable hKi hK0 hA hf hf_sq
    (fun y ↦ (hp y).integrable_comp_of_integrable hf_sq) hE hmean
  have hae' := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := μ)
    (ν := volume)).quasiMeasurePreserving.ae hae)
  filter_upwards [hh, hae'] with j hj hDj
  have hc : Continuous (fun y ↦ D (y, j)) := by
    change Continuous (fun y ↦ K y * (f (ShellField.translate y j) - f j) ^ 2)
    exact hK.mul ((hj.1.sub (continuous_const (y := f j))).pow 2)
  have hDj' : (fun y ↦ D (y, j)) = fun _ ↦ 0 :=
    Measure.eq_of_ae_eq hDj hc continuous_const
  have hKx : 0 < K x := mollifierProfile_pos_of_mem hr (by dsimp [r]; linarith)
    (by dsimp [r]; linarith)
  have hz : K x * (f (ShellField.translate x j) - f j) ^ 2 = 0 := congrFun hDj' x
  have hsq := (mul_eq_zero.mp hz).resolve_left hKx.ne'
  exact sub_eq_zero.mp (by nlinarith : f (ShellField.translate x j) - f j = 0)

private theorem harmonic_stationary_shell_ae_zero_of_continuous
    (P : ProbabilityMeasure (ℤ → ShellField (m + 1))) (hJ1 : ShellLawJ1 (m + 1) P)
    (f : ShellField (m + 1) → ℝ) (hf : Measurable f)
    (hf₂ : MemLp f 2 (ShellField.zeroShellLaw P).toMeasure)
    (hf₀ : (∫ j, f j ∂(ShellField.zeroShellLaw P).toMeasure) = 0)
    (hh : ∀ᵐ j ∂(ShellField.zeroShellLaw P).toMeasure,
      Continuous (fun x ↦ f (ShellField.translate x j)) ∧
        IsWeaklyHarmonicOn Set.univ (fun x ↦ f (ShellField.translate x j))) :
    f =ᵐ[(ShellField.zeroShellLaw P).toMeasure] 0 := by
  have hinv := harmonic_shell_invariant P hJ1 f hf hf₂ hh
  obtain ⟨c, hc⟩ := shell_invariant_function_ae_const P hJ1 (Nat.succ_pos m) f hf hinv
  have hc0 : c = 0 := by
    rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul] at hf₀
    exact hf₀
  subst c
  exact hc

/-- A centred square-integrable function of the zero shell vanishes almost
surely if its spatial realizations are distributionally harmonic. -/
theorem harmonic_stationary_shell_ae_zero
    (P : ProbabilityMeasure (ℤ → ShellField (m + 1))) (hJ1 : ShellLawJ1 (m + 1) P)
    (f : ShellField (m + 1) → ℝ) (hf : Measurable f)
    (hf₂ : MemLp f 2 (ShellField.zeroShellLaw P).toMeasure)
    (hf₀ : (∫ j, f j ∂(ShellField.zeroShellLaw P).toMeasure) = 0)
    (hh : ∀ᵐ j ∂(ShellField.zeroShellLaw P).toMeasure,
      LocallyIntegrable (fun x ↦ f (ShellField.translate x j)) volume ∧
        IsWeaklyHarmonicOn Set.univ (fun x ↦ f (ShellField.translate x j))) :
    f =ᵐ[(ShellField.zeroShellLaw P).toMeasure] 0 := by
  let U := fun (j : ShellField (m + 1)) (x : Vec (m + 1)) ↦ f (ShellField.translate x j)
  let g := fun j ↦ mollify m 1 (U j) 0
  have hg : Measurable g := by
    have hu : Measurable (fun z : ShellField (m + 1) × Vec (m + 1) ↦ U z.1 z.2) :=
      hf.comp (measurable_shell_translate_joint.comp measurable_swap)
    have hk : Measurable (fun z : ShellField (m + 1) × Vec (m + 1) ↦
        mollifierProfile m 1 (euclideanNorm (z.2 - 0))) :=
      ((continuous_mollifierProfile m 1).comp
        (continuous_euclideanNorm.comp (continuous_snd.sub continuous_const))).measurable
    exact (hu.mul hk).stronglyMeasurable.integral_prod_right'.measurable.div_const _
  have hshift (j : ShellField (m + 1)) (x : Vec (m + 1)) :
      g (ShellField.translate x j) = mollify m 1 (U j) x := by
    let B := fun y : Vec (m + 1) ↦ U j y * mollifierProfile m 1 (euclideanNorm (y - x))
    have ht := (measurePreserving_add_right (volume : Measure (Vec (m + 1))) x).integral_comp
      (Homeomorph.addRight x).measurableEmbedding B
    change (∫ y, U (ShellField.translate x j) y * mollifierProfile m 1
      (euclideanNorm (y - 0))) / _ = (∫ y, B y) / _
    congr 1
    rw [← ht]
    apply integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have he : ShellField.translate y (ShellField.translate x j) =
        ShellField.translate (y + x) j := by
      apply ShellField.ext
      intro z
      simp only [ShellField.translate_apply, add_assoc]
    simp only [U, B, he, add_sub_cancel_right, sub_zero]
  have hweak_congr {u v : Vec (m + 1) → ℝ} (h : u =ᵐ[volume] v)
      (hv : IsWeaklyHarmonicOn Set.univ v) : IsWeaklyHarmonicOn Set.univ u := by
    intro φ hφ hφc hφu
    rw [Measure.restrict_univ]
    exact (integral_congr_ae (h.mono fun x hx ↦ congrArg (· * euclideanCoordLaplacian φ x) hx)).trans
      (by simpa only [Measure.restrict_univ] using hv φ hφ hφc hφu)
  have hreg : ∀ᵐ j ∂(ShellField.zeroShellLaw P).toMeasure,
      (fun x ↦ g (ShellField.translate x j)) =ᵐ[volume] U j := by
    filter_upwards [hh] with j hj
    obtain ⟨v, hvs, hva, _⟩ := exists_contDiff_ae_eq_of_isWeaklyHarmonicOn isOpen_univ
      zero_lt_one (fun _ _ ↦ Set.subset_univ _) hj.1 hj.2
    have hv : v =ᵐ[volume] U j := hva.mono fun x hx ↦ hx (Set.mem_univ x)
    have hgv (x : Vec (m + 1)) : g (ShellField.translate x j) = v x := by
      rw [hshift, ← weakHarmonic_mollify_eq hvs.continuous (hweak_congr hv hj.2) zero_lt_one x]
      unfold mollify
      congr 1
      exact integral_congr_ae (hv.symm.mono fun y hy ↦ congrArg (· *
        mollifierProfile m 1 (euclideanNorm (y - x))) hy)
    have hae : (fun x ↦ g (ShellField.translate x j)) =ᵐ[volume] v :=
      Filter.Eventually.of_forall hgv
    exact hae.trans hv
  have hgf : g =ᵐ[(ShellField.zeroShellLaw P).toMeasure] f :=
    (shell_ae_eq_iff_ae_ae_translate P hJ1 hg hf).mpr hreg
  refine hgf.symm.trans (harmonic_stationary_shell_ae_zero_of_continuous P hJ1 g hg
    (hf₂.ae_eq hgf.symm) ((integral_congr_ae hgf).trans hf₀) ?_)
  filter_upwards [hh, hreg] with j hj hgj
  exact ⟨by simpa only [hshift] using (contDiff_mollify zero_lt_one hj.1).continuous,
    hweak_congr hgj hj.2⟩

end AZCondensed
