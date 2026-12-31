module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Martingale.Convergence

/-! # Stable convergence to a Gaussian mixture from characteristic functions

`sections/10-pf-noise.tex`, Step 1 of the proof of Theorem 4.6. Let `𝓖` be a filtration, `Z_t ∈ ℝ^ι`
and `S` a positive semidefinite random matrix. If `E[ζ e^{i⟪u,Z_t⟫}] → E[ζ e^{-⟪u,Su⟫/2}]` for every
`u` and every bounded `ζ` measurable for some `𝓖 i`, then `E[ζ g(Z_t)] → E[ζ ∫ g d𝒩(0,S)]` for every
bounded `ζ` measurable for `⨆ i, 𝓖 i` and every bounded continuous `g`.

The extension in `ζ` is Lévy's upward theorem. The passage to bounded continuous `g` is Lévy's
continuity theorem under the probability measures with density proportional to `ζ + C`, so no
tightness hypothesis is needed. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

namespace MatrixChaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The integral of a fixed function against the centred Gaussian law with covariance `S ω` depends
measurably on `ω`. No positivity of `S` is needed: `multivariateGaussian 0 S` is the Dirac mass at
`0` if `S` is not positive semidefinite. -/
theorem measurable_integral_multivariateGaussian {S : Ω → Matrix ι ι ℝ} (hS : Measurable S)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Measurable g) :
    Measurable fun ω => ∫ z, g z ∂(multivariateGaussian 0 (S ω)) := by
  let κ : Kernel Ω (EuclideanSpace ℝ ι) :=
    ⟨fun ω => multivariateGaussian 0 (S ω),
      measurable_multivariateGaussian.comp (measurable_const.prodMk hS)⟩
  have : IsMarkovKernel κ := ⟨fun ω =>
    inferInstanceAs (IsProbabilityMeasure (multivariateGaussian 0 (S ω)))⟩
  exact (hg.stronglyMeasurable.integral_kernel (κ := κ)).measurable

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Lévy's continuity theorem under the weight `w`: if the weighted characteristic functions of
`Z n` converge to those of the Gaussian mixture, so do the weighted integrals of every bounded
continuous function. -/
private lemma stable_tendsto_of_weight {Z : ℕ → Ω → EuclideanSpace ℝ ι}
    (hZ : ∀ n, AEMeasurable (Z n) P) {S : Ω → Matrix ι ι ℝ} (hS : Measurable S)
    (hSpsd : ∀ᵐ ω ∂P, (S ω).PosSemidef) {w : Ω → ℝ} (hw : AEMeasurable w P) {C : ℝ}
    (hw1 : ∀ᵐ ω ∂P, 1 ≤ w ω) (hwC : ∀ᵐ ω ∂P, w ω ≤ C)
    (hchar : ∀ u : EuclideanSpace ℝ ι,
      Tendsto (fun n => ∫ ω, (w ω : ℂ) * Complex.exp (⟪u, Z n ω⟫ * Complex.I) ∂P) atTop
        (𝓝 (∫ ω, (w ω : ℂ) * (Real.exp (-(u.ofLp ⬝ᵥ S ω *ᵥ u.ofLp) / 2) : ℂ) ∂P)))
    (g : EuclideanSpace ℝ ι →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, w ω * g (Z n ω) ∂P) atTop
      (𝓝 (∫ ω, w ω * ∫ z, g z ∂(multivariateGaussian 0 (S ω)) ∂P)) := by
  set f : Ω → ℝ := fun ω => Real.log (w ω)
  set Q := P.tilted f
  have hexp : ∀ᵐ ω ∂P, Real.exp (f ω) = w ω := by
    filter_upwards [hw1] with ω h using Real.exp_log (by linarith)
  have hwint : Integrable w P := by
    refine Integrable.of_bound hw.aestronglyMeasurable C ?_
    filter_upwards [hw1, hwC] with ω h1 h2
    rwa [Real.norm_of_nonneg (by linarith)]
  have hfint : Integrable (fun ω => Real.exp (f ω)) P :=
    hwint.congr (EventuallyEq.symm hexp)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hfint
  set c : ℝ := ∫ ω, Real.exp (f ω) ∂P
  have hc : c ≠ 0 := (integral_exp_pos hfint).ne'
  have hQ : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Ω → E),
      ∫ ω, h ω ∂Q = c⁻¹ • ∫ ω, w ω • h ω ∂P := by
    intro E _ _ h
    rw [integral_tilted, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hexp] with ω hω
    rw [hω, smul_smul, div_eq_inv_mul]
  let κ : Kernel Ω (EuclideanSpace ℝ ι) :=
    ⟨fun ω => multivariateGaussian 0 (S ω),
      measurable_multivariateGaussian.comp (measurable_const.prodMk hS)⟩
  have : IsMarkovKernel κ := ⟨fun ω =>
    inferInstanceAs (IsProbabilityMeasure (multivariateGaussian 0 (S ω)))⟩
  set ν := (Q ⊗ₘ κ).map Prod.snd
  have hν : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : EuclideanSpace ℝ ι →ᵇ E)
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E],
      ∫ z, h z ∂ν = ∫ ω, ∫ z, h z ∂(multivariateGaussian 0 (S ω)) ∂Q := by
    intro E _ _ h _ _ _
    rw [integral_map measurable_snd.aemeasurable h.continuous.aestronglyMeasurable,
      Measure.integral_compProd]
    · rfl
    · exact Integrable.of_bound
        (h.continuous.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable ‖h‖
        (ae_of_all _ fun p => h.norm_coe_le_norm _)
  have hQP : Q ≪ P := tilted_absolutelyContinuous P f
  have hZQ : ∀ n, AEMeasurable (Z n) Q := fun n => (hZ n).mono_ac hQP
  have hweak : Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι))
      (fun n => ⟨Q.map (Z n), inferInstance⟩) atTop (𝓝 ⟨ν, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u => ?_
    have h1 : ∀ n, charFun (Q.map (Z n)) u
        = c⁻¹ • ∫ ω, (w ω : ℂ) * Complex.exp (⟪u, Z n ω⟫ * Complex.I) ∂P := by
      intro n
      rw [charFun_apply, integral_map (hZQ n) (by fun_prop), hQ]
      simp only [Complex.real_smul, real_inner_comm u]
    have h2 : charFun ν u
        = c⁻¹ • ∫ ω, (w ω : ℂ) * (Real.exp (-(u.ofLp ⬝ᵥ S ω *ᵥ u.ofLp) / 2) : ℂ) ∂P := by
      have hchi := hν (BoundedContinuousFunction.innerProbChar u)
      rw [← MeasureTheory.charFun_eq_integral_innerProbChar] at hchi
      rw [hchi, hQ]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hSpsd] with ω hω
      rw [← MeasureTheory.charFun_eq_integral_innerProbChar, charFun_multivariateGaussian hω,
        Complex.real_smul]
      simp [neg_div]
    change Tendsto (fun n => charFun (Q.map (Z n)) u) atTop (𝓝 (charFun ν u))
    simp only [h1, h2]
    exact (hchar u).const_smul _
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak g
  simp only [ProbabilityMeasure.coe_mk] at hg
  have h1 : ∀ n, ∫ z, g z ∂(Q.map (Z n)) = c⁻¹ * ∫ ω, w ω * g (Z n ω) ∂P := by
    intro n
    rw [integral_map (hZQ n) g.continuous.aestronglyMeasurable, hQ]
    simp only [smul_eq_mul]
  rw [hν g, hQ] at hg
  simp only [h1, smul_eq_mul] at hg
  simpa only [mul_inv_cancel_left₀ hc] using hg.const_mul c

/-- Extension of convergence of `∫ ζ F_n` from bounded `ζ` measurable for some `𝓖 n` to bounded `ζ`
measurable for `⨆ n, 𝓖 n`, when `F_n` and the limit `G` are bounded by one. -/
private lemma stable_tendsto_integral_mul_iSup (𝓖 : Filtration ℕ mΩ) {α : Type*} {l : Filter α}
    {F : α → Ω → ℂ} (hFm : ∀ t, AEStronglyMeasurable (F t) P) (hF : ∀ t, ∀ᵐ ω ∂P, ‖F t ω‖ ≤ 1)
    {G : Ω → ℂ} (hGm : AEStronglyMeasurable G P) (hG : ∀ᵐ ω ∂P, ‖G ω‖ ≤ 1)
    (h : ∀ n (ζ : Ω → ℝ), StronglyMeasurable[𝓖 n] ζ → (∃ C, ∀ ω, |ζ ω| ≤ C) →
      Tendsto (fun t => ∫ ω, (ζ ω : ℂ) * F t ω ∂P) l (𝓝 (∫ ω, (ζ ω : ℂ) * G ω ∂P)))
    {ζ : Ω → ℝ} (hζm : StronglyMeasurable[⨆ n, 𝓖 n] ζ) {C : ℝ} (hζ : ∀ ω, |ζ ω| ≤ C) :
    Tendsto (fun t => ∫ ω, (ζ ω : ℂ) * F t ω ∂P) l (𝓝 (∫ ω, (ζ ω : ℂ) * G ω ∂P)) := by
  have hC : 0 ≤ C := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hζ ω)
  have hζm' : AEStronglyMeasurable ζ P :=
    (hζm.mono (iSup_le 𝓖.le)).aestronglyMeasurable
  have hζint : Integrable ζ P := Integrable.of_bound hζm' C (ae_of_all _ hζ)
  -- bounded versions of the martingale `E[ζ | 𝓖 n]`
  set η : ℕ → Ω → ℝ := fun n ω => max (-C) (min C (P[ζ | 𝓖 n] ω))
  have hηm : ∀ n, StronglyMeasurable[𝓖 n] (η n) := fun n =>
    (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
      stronglyMeasurable_condExp
  have hηb : ∀ n ω, |η n ω| ≤ C := fun n ω =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hηm' : ∀ n, AEStronglyMeasurable (η n) P := fun n =>
    ((hηm n).mono (𝓖.le n)).aestronglyMeasurable
  have hL1 : Tendsto (fun n => ∫ ω, |ζ ω - η n ω| ∂P) atTop (𝓝 0) := by
    have hlim : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := integral_zero _ _
    rw [← hlim]
    refine tendsto_integral_of_dominated_convergence (fun _ => C + C)
      (fun n => (hζm'.sub (hηm' n)).norm) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hζ ω) (hηb n ω))
    · filter_upwards [hζint.tendsto_ae_condExp hζm] with ω hω
      have hclamp := (tendsto_const_nhds (x := -C)).max ((tendsto_const_nhds (x := C)).min hω)
      rw [min_eq_right (abs_le.1 (hζ ω)).2, max_eq_right (abs_le.1 (hζ ω)).1] at hclamp
      simpa using (hclamp.const_sub (ζ ω)).abs
  -- replacing `ζ` by `η n` costs at most the `L¹` distance
  have herr : ∀ (n : ℕ) (H : Ω → ℂ), AEStronglyMeasurable H P → (∀ᵐ ω ∂P, ‖H ω‖ ≤ 1) →
      ‖(∫ ω, (ζ ω : ℂ) * H ω ∂P) - ∫ ω, (η n ω : ℂ) * H ω ∂P‖ ≤ ∫ ω, |ζ ω - η n ω| ∂P := by
    intro n H hHm hH
    have hint : ∀ f : Ω → ℝ, AEStronglyMeasurable f P → (∀ ω, |f ω| ≤ C) →
        Integrable (fun ω => (f ω : ℂ) * H ω) P := by
      intro f hfm hf
      refine Integrable.of_bound
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hfm).mul hHm) C ?_
      filter_upwards [hH] with ω hω
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hω).trans (hf ω)
    rw [← integral_sub (hint ζ hζm' hζ) (hint (η n) (hηm' n) (hηb n))]
    refine norm_integral_le_of_norm_le
      (hζint.sub (Integrable.of_bound (hηm' n) C (ae_of_all _ (hηb n)))).abs ?_
    filter_upwards [hH] with ω hω
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (hL1.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)).exists
  filter_upwards [Metric.tendsto_nhds.1 (h n (η n) (hηm n) ⟨C, hηb n⟩) (ε / 3) (by positivity)]
    with t ht
  have h1 := herr n (F t) (hFm t) (hF t)
  have h2 := herr n G hGm hG
  rw [← dist_eq_norm] at h1 h2
  rw [dist_comm] at h2
  linarith [dist_triangle4 (∫ ω, (ζ ω : ℂ) * F t ω ∂P) (∫ ω, (η n ω : ℂ) * F t ω ∂P)
    (∫ ω, (η n ω : ℂ) * G ω ∂P) (∫ ω, (ζ ω : ℂ) * G ω ∂P)]

/-- **Stable convergence from characteristic functions.** Let `𝓖` be a filtration, `Z t` random
vectors in `ℝ^ι` and `S` a random matrix which is a.s. positive semidefinite. Suppose that
`E[ζ e^{i⟪u,Z_t⟫}] → E[ζ e^{-⟪u,Su⟫/2}]` along `l` for every `u` and every bounded `ζ` measurable
for some `𝓖 i`. Then `E[ζ g(Z_t)] → E[ζ ∫ g d𝒩(0,S)]` for every bounded `ζ` measurable for
`⨆ i, 𝓖 i` and every bounded continuous `g`. Tightness of `Z` follows from the hypothesis and is
not assumed. -/
theorem tendsto_integral_mul_of_charFun {τ : Type*} [Preorder τ] [Nonempty τ] [IsDirectedOrder τ]
    [(atTop : Filter τ).IsCountablyGenerated] (𝓖 : Filtration τ mΩ)
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {Z : α → Ω → EuclideanSpace ℝ ι} (hZ : ∀ t, AEMeasurable (Z t) P)
    {S : Ω → Matrix ι ι ℝ} (hS : AEMeasurable S P) (hSpsd : ∀ᵐ ω ∂P, (S ω).PosSemidef)
    (hchar : ∀ (i : τ) (ζ : Ω → ℝ), StronglyMeasurable[𝓖 i] ζ → (∃ C, ∀ ω, |ζ ω| ≤ C) →
      ∀ u : EuclideanSpace ℝ ι,
        Tendsto (fun t => ∫ ω, (ζ ω : ℂ) * Complex.exp (⟪u, Z t ω⟫ * Complex.I) ∂P) l
          (𝓝 (∫ ω, (ζ ω : ℂ) * (Real.exp (-(u.ofLp ⬝ᵥ S ω *ᵥ u.ofLp) / 2) : ℂ) ∂P)))
    {ζ : Ω → ℝ} (hζm : StronglyMeasurable[⨆ i, 𝓖 i] ζ) (hζb : ∃ C, ∀ ω, |ζ ω| ≤ C)
    (g : EuclideanSpace ℝ ι →ᵇ ℝ) :
    Tendsto (fun t => ∫ ω, ζ ω * g (Z t ω) ∂P) l
      (𝓝 (∫ ω, ζ ω * ∫ z, g z ∂(multivariateGaussian 0 (S ω)) ∂P)) := by
  -- a measurable version of `S`
  obtain ⟨S', hS'm, hSS'⟩ := hS
  have hS'psd : ∀ᵐ ω ∂P, (S' ω).PosSemidef := by
    filter_upwards [hSpsd, hSS'] with ω h h' using h' ▸ h
  have hchar' : ∀ u : EuclideanSpace ℝ ι,
      (fun ω => (Real.exp (-(u.ofLp ⬝ᵥ S ω *ᵥ u.ofLp) / 2) : ℂ))
        =ᵐ[P] fun ω => (Real.exp (-(u.ofLp ⬝ᵥ S' ω *ᵥ u.ofLp) / 2) : ℂ) := by
    intro u
    filter_upwards [hSS'] with ω h
    rw [h]
  have hRHS : (∫ ω, ζ ω * ∫ z, g z ∂(multivariateGaussian 0 (S ω)) ∂P)
      = ∫ ω, ζ ω * ∫ z, g z ∂(multivariateGaussian 0 (S' ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hSS'] with ω h
    rw [h]
  rw [hRHS]
  -- reduction to a sequence of times and a sequence of σ-algebras
  refine tendsto_of_seq_tendsto fun x hx => ?_
  obtain ⟨y, hymono, hy⟩ := exists_seq_monotone_tendsto_atTop_atTop τ
  let 𝓗 : Filtration ℕ mΩ :=
    ⟨fun n => 𝓖 (y n), fun _ _ h => 𝓖.mono (hymono h), fun n => 𝓖.le (y n)⟩
  have h𝓗 : (⨆ i, 𝓖 i) ≤ ⨆ n, 𝓗 n := by
    refine iSup_le fun i => ?_
    obtain ⟨n, hn⟩ := (hy.eventually_ge_atTop i).exists
    exact (𝓖.mono hn).trans (le_iSup (fun n => 𝓗 n) n)
  -- the characteristic functions converge for every bounded `⨆ i, 𝓖 i`-measurable weight
  have hall : ∀ w : Ω → ℝ, StronglyMeasurable[⨆ i, 𝓖 i] w → (∃ C, ∀ ω, |w ω| ≤ C) →
      ∀ u : EuclideanSpace ℝ ι,
        Tendsto (fun n => ∫ ω, (w ω : ℂ) * Complex.exp (⟪u, Z (x n) ω⟫ * Complex.I) ∂P) atTop
          (𝓝 (∫ ω, (w ω : ℂ) * (Real.exp (-(u.ofLp ⬝ᵥ S' ω *ᵥ u.ofLp) / 2) : ℂ) ∂P)) := by
    rintro w hwm ⟨C, hw⟩ u
    have hGm : Measurable fun ω => (Real.exp (-(u.ofLp ⬝ᵥ S' ω *ᵥ u.ofLp) / 2) : ℂ) := by
      have hq : Measurable fun M : Matrix ι ι ℝ => u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
        simp only [dotProduct, mulVec]
        fun_prop
      exact Complex.measurable_ofReal.comp ((hq.comp hS'm).neg.div_const 2).exp
    refine stable_tendsto_integral_mul_iSup 𝓗 (fun n => ?_) (fun n => ae_of_all _ fun ω => ?_)
      hGm.aestronglyMeasurable ?_ (fun n η hηm hηb => ?_) (hwm.mono h𝓗) hw
    · exact (by fun_prop : Continuous fun z : EuclideanSpace ℝ ι =>
        Complex.exp (⟪u, z⟫ * Complex.I)).comp_aestronglyMeasurable
        (hZ (x n)).aestronglyMeasurable
    · exact (Complex.norm_exp_ofReal_mul_I _).le
    · filter_upwards [hS'psd] with ω hω
      have hnn : 0 ≤ u.ofLp ⬝ᵥ S' ω *ᵥ u.ofLp := by
        simpa using hω.dotProduct_mulVec_nonneg u.ofLp
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith
    · have hint : (∫ ω, (η ω : ℂ) * (Real.exp (-(u.ofLp ⬝ᵥ S ω *ᵥ u.ofLp) / 2) : ℂ) ∂P)
          = ∫ ω, (η ω : ℂ) * (Real.exp (-(u.ofLp ⬝ᵥ S' ω *ᵥ u.ofLp) / 2) : ℂ) ∂P :=
        integral_congr_ae ((EventuallyEq.refl _ _).mul (hchar' u))
      rw [← hint]
      exact (hchar (y n) η hηm hηb u).comp hx
  -- Lévy's continuity theorem for the weights `ζ + C + 1` and `C + 1`
  obtain ⟨C, hζ⟩ := hζb
  have hC : 0 ≤ C := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hζ ω)
  have hweight : ∀ w : Ω → ℝ, StronglyMeasurable[⨆ i, 𝓖 i] w → (∀ ω, 1 ≤ w ω) →
      (∀ ω, w ω ≤ 2 * C + 1) →
      Tendsto (fun n => ∫ ω, w ω * g (Z (x n) ω) ∂P) atTop
        (𝓝 (∫ ω, w ω * ∫ z, g z ∂(multivariateGaussian 0 (S' ω)) ∂P)) := by
    intro w hwm hw1 hw2
    have hwb : ∀ ω, |w ω| ≤ 2 * C + 1 := fun ω =>
      abs_le.2 ⟨by linarith [hw1 ω], hw2 ω⟩
    exact stable_tendsto_of_weight (fun n => hZ (x n)) hS'm hS'psd
      (hwm.mono (iSup_le 𝓖.le)).measurable.aemeasurable (ae_of_all _ hw1) (ae_of_all _ hw2)
      (hall w hwm ⟨_, hwb⟩) g
  have h1 := hweight (fun ω => ζ ω + (C + 1)) (hζm.add stronglyMeasurable_const)
    (fun ω => by linarith [(abs_le.1 (hζ ω)).1]) (fun ω => by linarith [(abs_le.1 (hζ ω)).2])
  have h2 := hweight (fun _ => C + 1) stronglyMeasurable_const
    (fun _ => by linarith) (fun _ => by linarith)
  have hsplit : ∀ f : Ω → ℝ, AEStronglyMeasurable f P → (∀ ω, |f ω| ≤ ‖g‖) →
      (∫ ω, (ζ ω + (C + 1)) * f ω ∂P) - ∫ ω, (C + 1) * f ω ∂P = ∫ ω, ζ ω * f ω ∂P := by
    intro f hfm hf
    have hfint : Integrable f P := Integrable.of_bound hfm ‖g‖ (ae_of_all _ hf)
    have hζf : Integrable (fun ω => ζ ω * f ω) P :=
      hfint.bdd_mul (c := C) (hζm.mono (iSup_le 𝓖.le)).aestronglyMeasurable (ae_of_all _ hζ)
    simp only [add_mul (ζ _)]
    rw [integral_add hζf (hfint.const_mul _), add_sub_cancel_right]
  have hlim := h1.sub h2
  rw [hsplit (fun ω => ∫ z, g z ∂(multivariateGaussian 0 (S' ω)))
    (measurable_integral_multivariateGaussian hS'm g.continuous.measurable).aestronglyMeasurable
    (fun ω => by
      rw [← Real.norm_eq_abs]
      exact g.norm_integral_le_norm _)] at hlim
  refine hlim.congr fun n => ?_
  exact hsplit (fun ω => g (Z (x n) ω))
    (g.continuous.comp_aestronglyMeasurable (hZ (x n)).aestronglyMeasurable)
    (fun ω => g.norm_coe_le_norm _)

end MatrixChaos
