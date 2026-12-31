module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.lagFlatness
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import SpontaneousStochasticity.Brown.Path
import IntermittentField.Exponents.Dimension.Sphere
import LagrangianIntermittency.Brownian.Gauss.Moment
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.PathLaw.Mixture.Ratio
import LagrangianIntermittency.PathLaw.Moments.Main
import LagrangianIntermittency.PathLaw.MomentsBind.Moments
import LagrangianIntermittency.PathLaw.MomentsBind.Observables
import LagrangianIntermittency.Tree.Reduction.Defs

/-!
# Corollary 3.19(c): the normalized structure functions, given Theorem 3.18

`sections/11-law.tex:83`: `(τ_n σ̄_m)^{p/2} = 3^{np}(σ̄_m/σ̄_n)^{p/2}` and `σ̄_m/σ̄_n → e^λ` turn
Corollary 3.19(b) into the limits of the normalized structure functions; the bounds of Lemma 14.1(a)
are uniform in the slope, so the averages over the slopes converge by bounded convergence, and the
flatness follows with `𝔤_2 = 2`, `δ_2 = 0`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- `((τ_n σ̄_m)^{p/2})^{-1} = ((σ̄_m/σ̄_n)^{p/2})^{-1} 3^{−np}`. -/
private theorem llcmom_normalization (M : ABKModel d) (m n : ℤ) (p : ℝ) :
    ENNReal.ofReal (((diffusiveTime M n * sigmaBar M m) ^ (p / 2))⁻¹) =
      ENNReal.ofReal (((sigmaBar M m / sigmaBar M n) ^ (p / 2))⁻¹) *
        ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) := by
  have hm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hr : 0 < sigmaBar M m / sigmaBar M n := div_pos hm hn
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * n) := (zpow_pos (by norm_num) _).le
  have h : diffusiveTime M n * sigmaBar M m =
      (3 : ℝ) ^ (2 * n) * (sigmaBar M m / sigmaBar M n) := by
    unfold diffusiveTime
    ring
  have h4 : ((3 : ℝ) ^ (2 * n)) ^ (p / 2) = (3 : ℝ) ^ ((n : ℝ) * p) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg hr.le _)), h,
    Real.mul_rpow h3 hr.le, h4, mul_inv, mul_comm, neg_mul, Real.rpow_neg (by norm_num)]

/-- If `3^{−np} S_N → a G b` then `S_N/(τ_n σ̄_m)^{p/2} → a G e^{−λp/2} b`. -/
private theorem llcmom_normalize (M : ℕ → ABKModel d) (m n : ℕ → ℤ) {lam : ℝ}
    (hr : Tendsto (fun N ↦ sigmaBar (M N) (m N) / sigmaBar (M N) (n N)) atTop (𝓝 (Real.exp lam)))
    (p A a : ℝ) {b : ℝ≥0∞} {S : ℕ → ℝ≥0∞}
    (h : Tendsto (fun N ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p)) * S N) atTop
      (𝓝 (ENNReal.ofReal (a * Real.exp (A * lam)) * b))) :
    Tendsto (fun N ↦ ENNReal.ofReal
        (((diffusiveTime (M N) (n N) * sigmaBar (M N) (m N)) ^ (p / 2))⁻¹) * S N) atTop
      (𝓝 (ENNReal.ofReal (a * Real.exp ((A - p / 2) * lam)) * b)) := by
  set c : ℝ := ((Real.exp lam) ^ (p / 2))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have h1 : Tendsto (fun N ↦ ENNReal.ofReal
      (((sigmaBar (M N) (m N) / sigmaBar (M N) (n N)) ^ (p / 2))⁻¹)) atTop
        (𝓝 (ENNReal.ofReal c)) :=
    ENNReal.tendsto_ofReal ((hr.rpow_const (Or.inl (Real.exp_pos _).ne')).inv₀
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne')
  have h2 := ENNReal.Tendsto.mul h1 (Or.inl (ENNReal.ofReal_pos.2 hc0).ne') h
    (Or.inr ENNReal.ofReal_ne_top)
  have e : ENNReal.ofReal c * (ENNReal.ofReal (a * Real.exp (A * lam)) * b) =
      ENNReal.ofReal (a * Real.exp ((A - p / 2) * lam)) * b := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc0.le]
    congr 2
    rw [hc, ← Real.exp_mul, ← Real.exp_neg, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [e] at h2
  refine h2.congr fun N ↦ ?_
  rw [llcmom_normalization, mul_assoc]

/-- Bounded convergence for the average over the slopes. -/
private theorem llcmom_tendsto_avg (hd : 2 ≤ d) {s : ℕ → ℝ≥0∞} (hs : ∀ N, s N ≠ ⊤)
    {S : ℕ → Vec d → ℝ≥0∞} (hS : ∀ N, Measurable (S N)) {L B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ᶠ N in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → s N * S N ξ ≤ B)
    (hlim : ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → Tendsto (fun N ↦ s N * S N ξ) atTop (𝓝 L)) :
    Tendsto (fun N ↦ s N *
        ∫⁻ ξ, S N (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂sphereProb d) atTop (𝓝 L) := by
  have : IsProbabilityMeasure (sphereProb d) :=
    Dimension.isProbabilityMeasure_sphereProb (by omega)
  have heu : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Book.Ch02.vecNorm (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) = 1 := fun ξ ↦ by
    simp [Book.Ch02.vecNorm]
  have hm : ∀ N, Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      S N (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) := fun N ↦
    (hS N).comp ((WithLp.measurable_ofLp 2 _).comp measurable_subtype_coe)
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := sphereProb d) (l := atTop)
    (F := fun N ξ ↦ s N * S N (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) (f := fun _ ↦ L)
    (fun _ ↦ B) (Eventually.of_forall fun N ↦ (hm N).const_mul _)
    (hbound.mono fun N h ↦ ae_of_all _ fun ξ ↦ h _ (heu ξ))
    (by simpa using hB) (ae_of_all _ fun ξ ↦ hlim _ (heu ξ))
  rw [lintegral_const, measure_univ, mul_one] at h
  exact h.congr fun N ↦ lintegral_const_mul' _ _ (hs N)

/-- Lemma 14.1(a) at every order `p > 0`: eventually, uniformly in the slope, `3^{−np}` times
`S^L_p`, `S^{L,*}_p`, `D^L_p` is bounded. -/
private theorem llcmom_uniform_bound (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (p : ℝ) (hp : 0 < p) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ N in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p)) *
          lagStructureFn (M N) hd (hγ N) p (m N) (n N) ξ ≤ B ∧
      ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p)) *
          lagMaxStructureFn (M N) hd (hγ N) p (m N) (n N) ξ ≤ B ∧
      ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p)) *
          lagDissipationFn (M N) hd (hγ N) p (m N) (n N) ξ ≤ B := by
  set q : ℝ := max 2 p with hq
  have hpq : p ≤ q := le_max_right _ _
  have hq0 : 0 < q := hp.trans_le hpq
  obtain ⟨C, hC⟩ := lllaw1_normalized_le d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam
    hlam hlim q (le_max_left _ _)
  refine ⟨1 + ENNReal.ofReal C, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.ofReal_ne_top⟩, ?_⟩
  filter_upwards [hC] with N hN ξ hξ
  obtain ⟨X, Y, V, -, -, -, hXY, -, -, -, hmX, hmY, hmV⟩ :=
    llcmom_observables (M N) (hM N) hcstar.1 hd (hγ N) (m N) (n N) ξ hξ
  have := Laws.lljoint_isProbabilityMeasure (M N) (hM N) hcstar.1 hd (hγ N) (m N)
  have hmono : ∀ (a : ℝ≥0∞) {r t : ℝ}, 0 ≤ r → r ≤ t → a ^ r ≤ 1 + a ^ t := by
    intro a r t hr hrt
    rcases le_total a 1 with h | h
    · exact (ENNReal.rpow_le_one h hr).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h hrt).trans le_add_self
  have key : ∀ (Z : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0∞) {r t : ℝ}, 0 ≤ r →
      r ≤ t → ∫⁻ z, Z z ^ t ∂(Laws.lljoint_law (M N) hd (hγ N) (m N)) ≤ ENNReal.ofReal C →
      ∫⁻ z, Z z ^ r ∂(Laws.lljoint_law (M N) hd (hγ N) (m N)) ≤ 1 + ENNReal.ofReal C := by
    intro Z r t hr hrt hZ
    refine (lintegral_mono fun z ↦ hmono (Z z) hr hrt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact add_le_add_right hZ _
  have hY : ∫⁻ z, ENNReal.ofReal |Y z| ^ q ∂(Laws.lljoint_law (M N) hd (hγ N) (m N)) ≤
      ENNReal.ofReal C := by
    rw [← hmY q hq0]
    exact (hN ξ hξ).1
  have hV : ∫⁻ z, ENNReal.ofReal |V z| ^ (q / 2) ∂(Laws.lljoint_law (M N) hd (hγ N) (m N)) ≤
      ENNReal.ofReal C := by
    rw [← hmV q hq0]
    exact (hN ξ hξ).2
  refine ⟨?_, ?_, ?_⟩
  · rw [hmX p hp]
    refine key _ hp.le hpq ((lintegral_mono fun z ↦ ?_).trans hY)
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hXY z)) hq0.le
  · rw [hmY p hp]
    exact key _ hp.le hpq hY
  · rw [hmV p hp]
    exact key _ (by positivity) (by linarith) hV

/-- The flatness of order `p` is the quotient of the normalized averages. -/
private theorem llcmom_flatness_eq (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (hp : 0 ≤ p) (m n : ℤ) :
    lagFlatness M hd hγ p m n =
      (ENNReal.ofReal (((diffusiveTime M n * sigmaBar M m) ^ (p / 2))⁻¹) *
          lagStructureFnAvg M hd hγ p m n) /
        (ENNReal.ofReal (((diffusiveTime M n * sigmaBar M m) ^ ((2 : ℝ) / 2))⁻¹) *
          lagStructureFnAvg M hd hγ 2 m n) ^ (p / 2) := by
  have hc : 0 < diffusiveTime M n * sigmaBar M m :=
    mul_pos (Tree.lltree2_diffusiveTime_pos M n) (Annealed.sigmaBar M m).2
  set c : ℝ := diffusiveTime M n * sigmaBar M m
  have hp2 : 0 ≤ p / 2 := by positivity
  have hs : ENNReal.ofReal ((c ^ ((2 : ℝ) / 2))⁻¹) ^ (p / 2) =
      ENNReal.ofReal ((c ^ (p / 2))⁻¹) := by
    rw [div_self two_ne_zero, Real.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hc.le) hp2, Real.inv_rpow hc.le]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp2, hs, ENNReal.mul_div_mul_left _ _
    (ENNReal.ofReal_pos.2 (inv_pos.2 (Real.rpow_pos_of_pos hc _))).ne' ENNReal.ofReal_ne_top,
    lagFlatness]

/-- **Corollary 3.19(c)** (`01-statements.tex:403–409`), `e.L.structure`, conditional on the last
conclusion of Theorem 3.18 at `t₀ = 1` for every unit slope: the statement of
`tendsto_lagStructureFn_normalized` with that premise. -/
theorem llcmom_lagStructureFn_normalized_of_lawPath (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (hlaw : haveI : NeZero d := ⟨by omega⟩
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
        lagExpect (M N) hd (hγ N) (m N) G
      let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
      let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
      let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
      let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
        solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
          (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
      let Q : ℕ → ContinuousPath (Vec d) → Set (Vec d) := fun N w ↦
        cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)
      let B : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
        cubeMatrix (M N).nu_pos (m N) 0 (Q N w) ω
      let Y : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
        energyTensor (M N) (m N) (Q N w) ω
      let Xt : ℕ → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, Vec d) := fun N w ↦
        windowOf 0 1 (τ N) fun t ↦ (3 : ℝ) ^ (-n N) • (w (stoppedTime (U N) t w) - w 0)
      let Mt : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
        fun N ω w ↦ windowOf 0 1 (τ N) fun t ↦ (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w
      let Af : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
        (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (g N ω) t w).toReal
      let At : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
        fun N ω w ↦ windowOf 0 1 (τ N) (Af N ω w)
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
        let F : Ω₀ → Mat d := MatrixChaos.brownianSL hG₀ lam.toNNReal
        let BW : Measure (ContinuousPath (Vec d)) :=
          (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure
        let W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, Vec d) := fun w ↦
          windowOf 0 1 1 fun t ↦ w t
        ∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) 1, Vec d) × C(Set.Icc (0 : ℝ) 1, ℝ) ×
            C(Set.Icc (0 : ℝ) 1, ℝ)) →ᵇ ℝ≥0,
          Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w, Mt N ω w, At N ω w)) atTop
            (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w,
                windowOf 0 1 1 (fun t ↦ vecDot (matVecMul (F ω₀) ξ) (w t)),
                windowOf 0 1 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul (F ω₀) ξ))) ∂BW
              ∂P₀))) :
    (∀ p : ℝ, 1 ≤ p →
      let s : ℕ → ℝ≥0∞ := fun N ↦
        ENNReal.ofReal (((diffusiveTime (M N) (n N) * sigmaBar (M N) (m N)) ^ (p / 2))⁻¹)
      let G : ℝ := Real.exp ((growthExponent d p - p / 2) * lam)
      let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
        ∂brownianMotion 0
      Tendsto (fun N ↦ s N * lagStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
        Tendsto (fun N ↦ s N * lagMaxStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
        Tendsto (fun N ↦ s N * lagDissipationFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
        Tendsto (fun N ↦ s N * lagStructureFnAvg (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
        Tendsto (fun N ↦ s N * lagMaxStructureFnAvg (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
        Tendsto (fun N ↦ s N * lagDissipationFnAvg (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
        Tendsto (fun N ↦ lagFlatness (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 ((∫⁻ z, ENNReal.ofReal (|z| ^ p) ∂gaussianReal 0 1) * ENNReal.ofReal G))) ∧
    Tendsto (fun N ↦ lagFlatness (M N) hd (hγ N) 4 (m N) (n N)) atTop
      (𝓝 (ENNReal.ofReal (3 * Real.exp (4 * lam / ((d : ℝ) + 2))))) := by
  have : NeZero d := ⟨by omega⟩
  have hr := llmix_tendsto_sigmaBar_div d hd cstar hcstar γ (fun N ↦ (hγ N).1) hγ0 M hM hRot m n
    hmn lam hlim
  have hs : ∀ (p : ℝ) N, ENNReal.ofReal
      (((diffusiveTime (M N) (n N) * sigmaBar (M N) (m N)) ^ (p / 2))⁻¹) ≠ ⊤ :=
    fun _ _ ↦ ENNReal.ofReal_ne_top
  -- the three limits for one slope
  have one : ∀ p : ℝ, 0 < p → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let s : ℕ → ℝ≥0∞ := fun N ↦
        ENNReal.ofReal (((diffusiveTime (M N) (n N) * sigmaBar (M N) (m N)) ^ (p / 2))⁻¹)
      let G : ℝ := Real.exp ((growthExponent d p - p / 2) * lam)
      let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
        ∂brownianMotion 0
      Tendsto (fun N ↦ s N * lagStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
        Tendsto (fun N ↦ s N * lagMaxStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
        Tendsto (fun N ↦ s N * lagDissipationFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) := by
    intro p hp ξ hξ s G βstar
    obtain ⟨h1, h2, h3⟩ := llcmom_lagMoments_of_lawPath d hd cstar hcstar R γ hγ hγ0 M hM hRot m n
      hmn hϱ lam hlam hlim ξ hξ (hlaw ξ hξ) p hp
    refine ⟨?_, llcmom_normalize M m n hr p _ _ h3, ?_⟩
    · have h := llcmom_normalize M m n hr p (growthExponent d p) (gaussAbsMoment p) (b := 1)
        (h1.trans_eq (by rw [mul_one]))
      rwa [mul_one] at h
    · have h := llcmom_normalize M m n hr p (growthExponent d p) ((2 : ℝ) ^ (p / 2)) (b := 1)
        (h2.trans_eq (by rw [mul_one]))
      rwa [mul_one] at h
  -- the averages over the slopes
  have avg : ∀ p : ℝ, 0 < p →
      let s : ℕ → ℝ≥0∞ := fun N ↦
        ENNReal.ofReal (((diffusiveTime (M N) (n N) * sigmaBar (M N) (m N)) ^ (p / 2))⁻¹)
      let G : ℝ := Real.exp ((growthExponent d p - p / 2) * lam)
      let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
        ∂brownianMotion 0
      Tendsto (fun N ↦ s N * lagStructureFnAvg (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
        Tendsto (fun N ↦ s N * lagMaxStructureFnAvg (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
        Tendsto (fun N ↦ s N * lagDissipationFnAvg (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) := by
    intro p hp s G βstar
    obtain ⟨B, hB, hbd⟩ := llcmom_uniform_bound d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ
      lam hlam hlim p hp
    -- bounded: the normalization is `3^{−np}` times a convergent factor
    set c : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal
      (((sigmaBar (M N) (m N) / sigmaBar (M N) (n N)) ^ (p / 2))⁻¹) with hc
    set c₀ : ℝ := ((Real.exp lam) ^ (p / 2))⁻¹ with hc₀
    have hcb : ∀ᶠ N in atTop, c N ≤ ENNReal.ofReal (c₀ + 1) := by
      have h := (hr.rpow_const (p := p / 2) (Or.inl (Real.exp_pos lam).ne')).inv₀
        (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
      exact (h.eventually (ge_mem_nhds (lt_add_one c₀))).mono fun N hN ↦
        ENNReal.ofReal_le_ofReal hN
    have hB' : ENNReal.ofReal (c₀ + 1) * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
    have bound : ∀ (S : ℕ → Vec d → ℝ≥0∞), (∀ᶠ N in atTop, ∀ ξ : Vec d,
        Book.Ch02.vecNorm ξ = 1 → ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p)) * S N ξ ≤ B) →
        ∀ᶠ N in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          s N * S N ξ ≤ ENNReal.ofReal (c₀ + 1) * B := by
      intro S hS
      filter_upwards [hS, hcb] with N h1 h2 ξ hξ
      change ENNReal.ofReal _ * S N ξ ≤ _
      rw [llcmom_normalization, mul_assoc]
      exact mul_le_mul' h2 (h1 ξ hξ)
    refine ⟨llcmom_tendsto_avg hd (hs p)
        (fun N ↦ Paths.measurable_lagStructureFn (M N) (hM N) hcstar.1 hd (hγ N) p (m N) (n N)) hB'
        (bound _ (hbd.mono fun N h ξ hξ ↦ (h ξ hξ).1)) (fun ξ hξ ↦ (one p hp ξ hξ).1),
      llcmom_tendsto_avg hd (hs p)
        (fun N ↦ Paths.measurable_lagMaxStructureFn (M N) (hM N) hcstar.1 hd (hγ N) p (m N) (n N))
        hB' (bound _ (hbd.mono fun N h ξ hξ ↦ (h ξ hξ).2.1)) (fun ξ hξ ↦ (one p hp ξ hξ).2.1),
      llcmom_tendsto_avg hd (hs p)
        (fun N ↦ Paths.measurable_lagDissipationFn (M N) (hM N) hcstar.1 hd (hγ N) p (m N) (n N))
        hB' (bound _ (hbd.mono fun N h ξ hξ ↦ (h ξ hξ).2.2)) (fun ξ hξ ↦ (one p hp ξ hξ).2.2)⟩
  -- the flatness
  have flat : ∀ p : ℝ, 0 < p → Tendsto (fun N ↦ lagFlatness (M N) hd (hγ N) p (m N) (n N)) atTop
      (𝓝 ((∫⁻ z, ENNReal.ofReal (|z| ^ p) ∂gaussianReal 0 1) *
        ENNReal.ofReal (Real.exp ((growthExponent d p - p / 2) * lam)))) := by
    intro p hp
    have h2 := (avg 2 two_pos).1
    have hG2 : Real.exp ((growthExponent d 2 - 2 / 2) * lam) = 1 := by
      have : growthExponent d 2 = 1 := by
        unfold growthExponent
        field_simp
        ring
      rw [this, div_self two_ne_zero, sub_self, zero_mul, Real.exp_zero]
    rw [hG2, mul_one, Brownian.llgauss_gaussAbsMoment_two] at h2
    have hp2 : 0 ≤ p / 2 := by positivity
    have h := ENNReal.Tendsto.div (avg p hp).1
      (Or.inr (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 two_pos) ENNReal.ofReal_ne_top).ne')
      (h2.ennrpow_const (p / 2))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp2 ENNReal.ofReal_ne_top))
    have e : ENNReal.ofReal (gaussAbsMoment p *
          Real.exp ((growthExponent d p - p / 2) * lam)) / ENNReal.ofReal 2 ^ (p / 2) =
        (∫⁻ z, ENNReal.ofReal (|z| ^ p) ∂gaussianReal 0 1) *
          ENNReal.ofReal (Real.exp ((growthExponent d p - p / 2) * lam)) := by
      have hI : ∫⁻ z, ENNReal.ofReal (|z| ^ p) ∂gaussianReal 0 1 =
          ∫⁻ z, ENNReal.ofReal |z| ^ p ∂gaussianReal 0 1 := lintegral_congr fun z ↦
        (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg z) hp.le).symm
      rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ← llcmom_gaussAbsMoment_eq p hp.le, hI,
        ENNReal.ofReal_rpow_of_pos two_pos, mul_assoc, mul_comm, ENNReal.mul_div_cancel_right
          (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos two_pos _)).ne' ENNReal.ofReal_ne_top]
    rw [e] at h
    exact h.congr fun N ↦ (llcmom_flatness_eq (M N) hd (hγ N) p hp.le (m N) (n N)).symm
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have hp0 : 0 < p := by linarith
    obtain ⟨h1, h2, h3⟩ := one p hp0 ξ hξ
    obtain ⟨h4, h5, h6⟩ := avg p hp0
    exact ⟨h1, h2, h3, h4, h5, h6, flat p hp0⟩
  · have h := flat 4 (by norm_num)
    have h4 : ∫⁻ z, ENNReal.ofReal (|z| ^ (4 : ℝ)) ∂gaussianReal 0 1 = ENNReal.ofReal 3 := by
      obtain ⟨hi, he⟩ := Brownian.llgauss_integral_pow_four
      rw [← he, ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun z ↦ Even.pow_nonneg (by decide) z)]
      refine lintegral_congr fun z ↦ ?_
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide)]
    have hA : (growthExponent d 4 - 4 / 2) * lam = 4 * lam / ((d : ℝ) + 2) := by
      unfold growthExponent
      field_simp
      ring
    rwa [h4, hA, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)] at h

end LagrangianIntermittency.PathLaw
