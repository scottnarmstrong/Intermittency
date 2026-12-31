module

public import LagrangianIntermittency.Decay.Low.Frequencies
public import LagrangianIntermittency.Invariance.Erlang.Iterate
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import SpontaneousStochasticity.Brown.BrownianClock
import LagrangianIntermittency.Brownian.Path.Tail
import LagrangianIntermittency.Decay.Low.Clock
import LagrangianIntermittency.Decay.Low.Gaussian
import LagrangianIntermittency.Invariance.Erlang.Gamma
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Cell.Cover

/-!
# The low frequencies on a good tile (Proposition 4.8, Step 5)

`sections/12-decay.tex:76-79`. On a tile `z + □_{M'-1}` with `z + □_{M'} ⊆ U`, the transform `I_ϑ`
of the killed semigroup in `U` is compared, through the Gamma clock, with the killed semigroup in
`U_z = z + □_{M'}`, then with the killed Brownian motion in `U_z` (by a resolvent comparison, taken
here as a hypothesis), then with the free Brownian motion, whose average of a function with mean
zero on small cells is small (`lldec3_pointwise`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity SpontaneousStochasticity.Brown
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ}

/-- Two finite measures which differ by at most `K` on the continuous functions bounded by `B`
differ by at most `K` on the Borel functions bounded by `B`. -/
private theorem lldec3_integral_sub_le (α β : Measure (Vec d)) [IsFiniteMeasure α]
    [IsFiniteMeasure β] {B K : ℝ}
    (h : ∀ φ : Vec d →ᵇ ℝ, ‖φ‖ ≤ B → |(∫ y, φ y ∂α) - ∫ y, φ y ∂β| ≤ K)
    {g : Vec d → ℝ} (hg : Measurable g) (hB : ∀ y, |g y| ≤ B) :
    |(∫ y, g y ∂α) - ∫ y, g y ∂β| ≤ K := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hgi : Integrable g (α + β) :=
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun y ↦ by simpa using hB y)
  obtain ⟨φ, hφ, -⟩ := hgi.exists_boundedContinuous_integral_sub_le hε
  set ψ : Vec d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ max (-B) (min B (φ y))) (by fun_prop) B fun y ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩ with hψ
  have hψB : ‖ψ‖ ≤ B := (BoundedContinuousFunction.norm_le hB0).2 fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclose (y : Vec d) : ‖g y - ψ y‖ ≤ ‖g y - φ y‖ := by
    have hy := abs_le.1 (hB y)
    change |g y - max (-B) (min B (φ y))| ≤ |g y - φ y|
    rcases le_total (φ y) B with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total (-B) (φ y) with h2 | h2
      · rw [max_eq_right h2]
      · rw [max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
    · rw [min_eq_left h1, max_eq_right (by linarith : -B ≤ B), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
  have hψi (μ : Measure (Vec d)) [IsFiniteMeasure μ] : Integrable ψ μ := ψ.integrable μ
  have hgμ (μ : Measure (Vec d)) [IsFiniteMeasure μ] : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun y ↦ by simpa using hB y)
  have hone (μ : Measure (Vec d)) [IsFiniteMeasure μ] :
      |(∫ y, g y ∂μ) - ∫ y, ψ y ∂μ| ≤ ∫ y, ‖g y - φ y‖ ∂μ := by
    have hφi : Integrable φ μ := φ.integrable μ
    rw [← integral_sub (hgμ μ) (hψi μ), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((hgμ μ).sub hφi).norm (ae_of_all _ hclose)
  have hsum : (∫ y, ‖g y - φ y‖ ∂α) + ∫ y, ‖g y - φ y‖ ∂β ≤ ε := by
    have hφi : Integrable φ (α + β) := φ.integrable _
    have hi := (hgi.sub hφi).norm
    exact (integral_add_measure hi.left_of_add_measure hi.right_of_add_measure).symm.trans_le hφ
  have h1 := abs_le.1 (hone α)
  have h2 := abs_le.1 (hone β)
  have h3 := abs_le.1 (h ψ hψB)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The event that the path is alive at the clock time. -/
private theorem lldec3_measurableSet_alive {U : Set (Vec d)} (hU : IsOpen U) :
    MeasurableSet {p : ℝ≥0 × ContinuousPath (Vec d) |
      (p.1 : ℝ≥0∞) < ContinuousPath.exitTime U p.2} :=
  measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
    ((ContinuousPath.measurable_exitTime _ hU).comp measurable_snd)

/-- Evaluation `(t, w) ↦ w t` is Borel. Adapted from `measurable_clockEval` in the
SpontaneousStochasticity library. -/
private theorem lldec3_measurable_eval :
    Measurable fun p : ℝ≥0 × ContinuousPath (Vec d) ↦ p.2 p.1 :=
  (ContinuousEval.continuous_eval.comp continuous_swap).measurable

/-- **The two clock averages.** If the `N`th powers of the viscous and the Brownian resolvents of
the cube differ by at most `K ‖f‖` on continuous data, then the killed observations of a bounded
Borel `g` at the clock time differ by at most `K sup |g|`. -/
private theorem lldec3_clock_sub (hd : 2 ≤ d) [NeZero d] {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (rate sigma : Set.Ioi (0 : ℝ)) (N : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hres : ∀ (f : openCube z r →ᵇ ℝ) (y : openCube z r),
      |(Gauss.gaussianViscousCubeDiscountedResolvent hd hγ
          ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩
          ⟨M.nu, M.nu_pos⟩ z hr rate)^[N] f y -
        (brownianCubeDiscountedResolvent hd z hr sigma rate)^[N] f y| ≤ K * ‖f‖)
    {g : Vec d → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ y, |g y| ≤ c) {x : Vec d}
    (hx : x ∈ openCube z r) :
    |(∫ p : ℝ≥0 × ContinuousPath (Vec d),
        {p : ℝ≥0 × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) p.2}.indicator
          (fun p ↦ g (p.2 p.1)) p
          ∂(exponentialClockSum rate N).prod
            (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure) -
      ∫ p : ℝ≥0 × ContinuousPath (Vec d),
        {p : ℝ≥0 × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) p.2}.indicator
          (fun p ↦ g (p.2 p.1)) p
          ∂(exponentialClockSum rate N).prod (brownianPathLaw sigma x).toMeasure| ≤ K * c := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hU : IsOpen (openCube z r) := (Resolvent.killed_openCube_domain z r).isOpen
  have := exponentialClockSum_isProbabilityMeasure rate N
  have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
  have := (brownianPathLaw sigma x).2
  set S : Set (ℝ≥0 × ContinuousPath (Vec d)) :=
    {p | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) p.2} with hS
  have hSm : MeasurableSet S := lldec3_measurableSet_alive hU
  set Pa := (exponentialClockSum rate N).prod
    (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure with hPa
  set Pb := (exponentialClockSum rate N).prod (brownianPathLaw sigma x).toMeasure with hPb
  have push (μ : Measure (ℝ≥0 × ContinuousPath (Vec d))) (f : Vec d → ℝ) (hf : Measurable f) :
      ∫ p, S.indicator (fun p ↦ f (p.2 p.1)) p ∂μ =
        ∫ y, f y ∂(μ.restrict S).map (fun p ↦ p.2 p.1) := by
    rw [integral_indicator hSm,
      integral_map lldec3_measurable_eval.aemeasurable hf.aestronglyMeasurable]
  rw [push Pa g hg, push Pb g hg]
  refine lldec3_integral_sub_le _ _ (fun φ hφ ↦ ?_) hg hc
  rw [← push Pa φ φ.continuous.measurable, ← push Pb φ φ.continuous.measurable]
  set f : openCube z r →ᵇ ℝ := φ.compContinuous ⟨Subtype.val, continuous_subtype_val⟩ with hf
  have hfc : ‖f‖ ≤ c := (BoundedContinuousFunction.norm_le hc0).2 fun y ↦
    (φ.norm_coe_le_norm _).trans hφ
  have hext : (fun p : ℝ≥0 × ContinuousPath (Vec d) ↦
      S.indicator (fun p ↦ Viscous.extendCubeDatum (openCube z r) f (p.2 p.1)) p) =
      S.indicator fun p ↦ φ (p.2 p.1) := by
    refine Set.indicator_congr fun q hq ↦ ?_
    have hQ := ContinuousPath.mem_of_lt_exitTime _ q.2 q.1 hq
    rw [Viscous.extendCubeDatum_apply]
    simp [hQ, hf]
  have eA : (Gauss.gaussianViscousCubeDiscountedResolvent hd hγ
      ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ ⟨M.nu, M.nu_pos⟩ z hr rate)^[N] f
        ⟨x, hx⟩ = ∫ p, S.indicator (fun p ↦ φ (p.2 p.1)) p ∂Pa := by
    rw [Invariance.llerl_iterate hd hγ M m hω z hr rate N]
    exact congrArg (fun F ↦ ∫ p, F p ∂Pa) hext
  have eB : (brownianCubeDiscountedResolvent hd z hr sigma rate)^[N] f ⟨x, hx⟩ =
      ∫ p, S.indicator (fun p ↦ φ (p.2 p.1)) p ∂Pb := by
    rw [brownianCubeDiscountedResolvent_iterate_exponentialClockSum]
    exact congrArg (fun F ↦ ∫ p, F p ∂Pb) hext
  have h := hres f ⟨x, hx⟩
  rw [eA, eB] at h
  exact h.trans (mul_le_mul_of_nonneg_left hfc hK)

/-- **`I_ϑ` on a good tile** (12:76-79). Let `U = □_k`, `U_z = z + □_{M'} ⊆ U`, `x ∈ z + □_{M'-1}`,
and `g` bounded by `2` with mean zero on the cells of side `3^l` of `U`. Suppose that the diffusion
leaves `U_z` before time `2T` with probability at most `p`, and that for the rates `N / (rT)`,
`r ∈ [1/8, 7/8]`, the `N`th powers of the viscous resolvent and of the Brownian resolvent with
diffusivity `σ` in `U_z` differ by at most `K ‖f‖`. Then `|I_ϑ(x)|` is bounded as stated. -/
theorem lldec3_pointwise (hd : 2 ≤ d) [NeZero d] {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m k : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (z : Vec d)
    (M' : ℤ) (hsub : cube z M' ⊆ cube (0 : Vec d) k) {x : Vec d} (hx : x ∈ cube z (M' - 1))
    {χ₀ : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1)
    {g : Vec d → ℝ} (hg : Measurable g) (hg2 : ∀ y, |g y| ≤ 2) {l : ℤ} (hlk : l ≤ k)
    (hg0 : ∀ y ∈ cellIndex d l k, ∫ w in cube (latticePt l y) l, g w = 0)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (sigma : Set.Ioi (0 : ℝ)) {p K : ℝ} (hp : 0 ≤ p)
    (hK : 0 ≤ K)
    (hexit : (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
      {w | ContinuousPath.exitTime (cube z M') w ≤ ENNReal.ofReal (2 * T)} ≤ ENNReal.ofReal p)
    (hres : ∀ rate : Set.Ioi (0 : ℝ), (rate : ℝ) ≤ 8 * N / T →
      ∀ (f : openCube z ((3 : ℝ) ^ M') →ᵇ ℝ) (y : openCube z ((3 : ℝ) ^ M')),
        |(Gauss.gaussianViscousCubeDiscountedResolvent hd hγ
            ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ ⟨M.nu, M.nu_pos⟩ z
              (zpow_pos (by norm_num) M') rate)^[N] f y -
          (brownianCubeDiscountedResolvent hd z (zpow_pos (by norm_num) M') sigma rate)^[N] f y| ≤
            K * ‖f‖)
    (ϑ : ℝ) :
    ‖lldec3_I hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube (0 : Vec d) k) χ₀ T g ϑ x‖ ≤
      2 * p + 12 / N + 4 * K +
        4 * (2 * d * Real.exp (-(((3 : ℝ) ^ (M' - 1)) ^ 2 / (8 * sigma.1 * T)))) +
        2 * (2 ^ d * d * (3 : ℝ) ^ l / Real.sqrt (sigma.1 * T / 8)) +
        2 * ((8 * L + 9) * (1 + |ϑ|)) / Real.sqrt N := by
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩ with hν
  set U := cube (0 : Vec d) k with hUdef
  set r₀ : ℝ := (3 : ℝ) ^ M' with hr₀
  have hr₀0 : 0 < r₀ := zpow_pos (by norm_num) _
  have hUz : cube z M' = openCube z r₀ := IntermittentField.ivcell_cube_eq_openCube z M'
  have hUo : IsOpen U := by
    rw [hUdef, IntermittentField.Dimension.cube_eq_ball]; exact Metric.isOpen_ball
  have hUzo : IsOpen (openCube z r₀) := (Resolvent.killed_openCube_domain z r₀).isOpen
  have hsub' : openCube z r₀ ⊆ U := hUz ▸ hsub
  have hρ : 3 * (3 : ℝ) ^ (M' - 1) = r₀ := by
    rw [hr₀, ← zpow_one_add₀ (by norm_num)]; congr 1; ring
  have hxρ : ‖x - z‖ < (3 : ℝ) ^ (M' - 1) / 2 := by
    rwa [IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm] at hx
  have hρ0 : (0 : ℝ) < (3 : ℝ) ^ (M' - 1) := zpow_pos (by norm_num) _
  have hball (y : Vec d) (hy : ‖y - x‖ < (3 : ℝ) ^ (M' - 1)) : y ∈ openCube z r₀ := by
    rw [← hUz, IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm]
    have := norm_sub_le_norm_sub_add_norm_sub y x z
    linarith
  have hxUz : x ∈ openCube z r₀ := hball x (by rw [sub_self, norm_zero]; exact hρ0)
  have := (cutoffDiffusion hd hγ ν m ω x).2
  have := (brownianPathLaw sigma x).2
  set P := (cutoffDiffusion hd hγ ν m ω x).toMeasure with hP
  set Q := (brownianPathLaw sigma x).toMeasure with hQ
  -- the three killed semigroups
  set a : ℝ → ℝ := fun s ↦ killedIntegral hd hγ ν m ω U (s * T).toNNReal g x with ha
  set b : ℝ≥0 → ℝ := fun t ↦ killedIntegral hd hγ ν m ω (openCube z r₀) t g x with hb
  set c : ℝ≥0 → ℝ := fun t ↦ ∫ w,
    {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r₀) w}.indicator
      (fun w ↦ g (w t)) w ∂Q with hc
  have ham : Measurable a :=
    ((lldec1a_measurable_killed hd hγ ν m ω hUo hg).comp
      ((measurable_id.mul_const T).prodMk (measurable_const (a := x))) :)
  have haB (s : ℝ) : |a s| ≤ 2 := by
    rw [← Real.norm_eq_abs]; exact llmarkov_killedIntegral_norm_le hd hγ ν m ω hg2 _ _
  have hbB (t : ℝ≥0) : |b t| ≤ 2 := by
    rw [← Real.norm_eq_abs]; exact llmarkov_killedIntegral_norm_le hd hγ ν m ω hg2 _ _
  have hcB (t : ℝ≥0) : |c t| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 2) (ae_of_all _ fun w ↦ ?_)).trans (by simp)
    exact (norm_indicator_le_norm_self _ _).trans (hg2 _)
  have hbm : Measurable b := by
    have h := (lldec1a_measurable_killed hd hγ ν m ω hUzo hg).comp
      (measurable_coe_nnreal_real.prodMk (measurable_const (a := x)))
    have e : b = fun t : ℝ≥0 ↦
        killedIntegral hd hγ ν m ω (openCube z r₀) (t : ℝ).toNNReal g x := by
      funext t; rw [Real.toNNReal_coe]
    rw [e]; exact h
  have hF : Measurable fun p : ℝ≥0 × ContinuousPath (Vec d) ↦
      {p : ℝ≥0 × ContinuousPath (Vec d) |
        (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r₀) p.2}.indicator
        (fun p ↦ g (p.2 p.1)) p :=
    (hg.comp lldec3_measurable_eval).indicator (lldec3_measurableSet_alive hUzo)
  have hcm : Measurable c :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable
  -- the gamma clock of mean one
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set rate₁ : Set.Ioi (0 : ℝ) := ⟨N, hN0⟩ with hrate₁
  set μ := exponentialClockSum rate₁ N with hμ
  have : IsProbabilityMeasure μ := exponentialClockSum_isProbabilityMeasure rate₁ N
  set bnd : ℝ := 2 * p + 12 / N + 4 * K +
    4 * (2 * d * Real.exp (-(((3 : ℝ) ^ (M' - 1)) ^ 2 / (8 * sigma.1 * T)))) +
    2 * (2 ^ d * d * (3 : ℝ) ^ l / Real.sqrt (sigma.1 * T / 8)) with hbnd
  have hmain : ∀ s₀ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), |∫ s : ℝ≥0, a (s₀ * s) ∂μ| ≤ bnd := by
    intro s₀ hs₀
    have hs₀0 : 0 < s₀ := lt_of_lt_of_le (by norm_num) hs₀.1
    set κ : ℝ≥0 := (s₀ * T).toNNReal with hκ
    have hκr : (κ : ℝ) = s₀ * T := Real.coe_toNNReal _ (mul_pos hs₀0 hT).le
    have hκ0 : 0 < κ := by
      rw [← NNReal.coe_pos, hκr]; exact mul_pos hs₀0 hT
    set rate : Set.Ioi (0 : ℝ) := ⟨N / (s₀ * T), div_pos hN0 (mul_pos hs₀0 hT)⟩ with hrate
    have hmap : μ.map (fun s ↦ κ * s) = exponentialClockSum rate N :=
      lldec3_clock_map rate₁ rate hκ0 (by rw [hκr]) N
    have hacκ (s : ℝ≥0) : a (s₀ * s) = killedIntegral hd hγ ν m ω U (κ * s) g x := by
      have e : (s₀ * (s : ℝ) * T).toNNReal = κ * s := by
        have : s₀ * (s : ℝ) * T = ((κ * s : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_mul, hκr]; ring
        rw [this, Real.toNNReal_coe]
      simp only [ha, e]
    have hint {f : ℝ≥0 → ℝ} (hf : Measurable f) (hfB : ∀ s, |f s| ≤ 2) :
        Integrable (fun s ↦ f (κ * s)) μ :=
      Integrable.of_bound (hf.comp (measurable_const_mul κ)).aestronglyMeasurable 2
        (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs]; exact hfB _)
    have haκm : Measurable fun t : ℝ≥0 ↦ killedIntegral hd hγ ν m ω U t g x := by
      have h := (lldec1a_measurable_killed hd hγ ν m ω hUo hg).comp
        (measurable_coe_nnreal_real.prodMk (measurable_const (a := x)))
      have e : (fun t : ℝ≥0 ↦ killedIntegral hd hγ ν m ω U t g x) =
          fun t : ℝ≥0 ↦ killedIntegral hd hγ ν m ω U (t : ℝ).toNNReal g x := by
        funext t; rw [Real.toNNReal_coe]
      rw [e]; exact h
    have haB' (t : ℝ≥0) : |killedIntegral hd hγ ν m ω U t g x| ≤ 2 := by
      rw [← Real.norm_eq_abs]; exact llmarkov_killedIntegral_norm_le hd hγ ν m ω hg2 _ _
    have iaa := hint haκm haB'
    have ib := hint hbm hbB
    have ic := hint hcm hcB
    -- (i) from `U` to `U_z`
    have hI1 : |(∫ s, killedIntegral hd hγ ν m ω U (κ * s) g x ∂μ) - ∫ s, b (κ * s) ∂μ| ≤
        2 * p + 4 / N := by
      have hpt (s : ℝ≥0) : |killedIntegral hd hγ ν m ω U (κ * s) g x - b (κ * s)| ≤
          2 * p + {s : ℝ≥0 | 2 * (1 : ℝ) < s}.indicator (fun _ ↦ (4 : ℝ)) s := by
        by_cases hs : 2 * (1 : ℝ) < s
        · rw [Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | 2 * (1 : ℝ) < s} from hs)]
          refine (abs_sub _ _).trans ?_
          linarith [haB' (κ * s), hbB (κ * s)]
        · rw [Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | 2 * (1 : ℝ) < s} from hs), add_zero]
          set u := κ * s with hu
          have hu2 : (u : ℝ≥0∞) ≤ ENNReal.ofReal (2 * T) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hu, NNReal.coe_mul, hκr]
            rw [not_lt, mul_one] at hs
            have h78 : s₀ ≤ 1 := hs₀.2.trans (by norm_num)
            calc s₀ * T * s ≤ 1 * T * 2 := by
                  exact mul_le_mul (mul_le_mul_of_nonneg_right h78 hT.le) hs s.2
                    (mul_nonneg zero_le_one hT.le)
              _ = 2 * T := by ring
          set E : Set (ContinuousPath (Vec d)) :=
            {w | ContinuousPath.exitTime (openCube z r₀) w ≤ ENNReal.ofReal (2 * T)} with hE
          have hEm : MeasurableSet E :=
            (ContinuousPath.measurable_exitTime _ hUzo) measurableSet_Iic
          have hobs (V : Set (Vec d)) (hV : IsOpen V) : Integrable
              (fun w : ContinuousPath (Vec d) ↦ {w : ContinuousPath (Vec d) |
                (u : ℝ≥0∞) < ContinuousPath.exitTime V w}.indicator (fun w ↦ g (w u)) w) P :=
            Integrable.of_bound (llmarkov_measurable_killedObs hV u hg).aestronglyMeasurable 2
              (ae_of_all _ fun w ↦ (norm_indicator_le_norm_self _ _).trans (hg2 _))
          have hPE : P.real E ≤ p := by
            refine ENNReal.toReal_le_of_le_ofReal hp ?_
            rw [hE, ← hUz]; exact hexit
          have hdiff : |killedIntegral hd hγ ν m ω U u g x - b u| ≤ 2 * P.real E := by
            have e : killedIntegral hd hγ ν m ω U u g x - b u = ∫ w,
                ({w : ContinuousPath (Vec d) | (u : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
                    (fun w ↦ g (w u)) w -
                  {w : ContinuousPath (Vec d) | (u : ℝ≥0∞) <
                    ContinuousPath.exitTime (openCube z r₀) w}.indicator (fun w ↦ g (w u)) w) ∂P :=
              (integral_sub (hobs U hUo) (hobs _ hUzo)).symm
            rw [e, ← Real.norm_eq_abs, mul_comm, ← smul_eq_mul,
              ← integral_indicator_const (2 : ℝ) hEm]
            refine norm_integral_le_of_norm_le ((integrable_const _).indicator hEm)
              (ae_of_all _ fun w ↦ ?_)
            have hmono := ContinuousPath.exitTime_mono hsub' w
            by_cases h2 : (u : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r₀) w
            · rw [Set.indicator_of_mem (show w ∈ {w | (u : ℝ≥0∞) <
                ContinuousPath.exitTime U w} from h2.trans_le hmono),
                Set.indicator_of_mem (show w ∈ {w | (u : ℝ≥0∞) <
                ContinuousPath.exitTime (openCube z r₀) w} from h2), sub_self, norm_zero]
              exact Set.indicator_nonneg (fun _ _ ↦ zero_le_two) _
            · have hwE : w ∈ E := (not_lt.1 h2).trans hu2
              rw [Set.indicator_of_mem hwE, Set.indicator_of_notMem (show w ∉ {w | (u : ℝ≥0∞) <
                ContinuousPath.exitTime (openCube z r₀) w} from h2), sub_zero]
              exact (norm_indicator_le_norm_self _ _).trans (hg2 _)
          exact hdiff.trans (mul_le_mul_of_nonneg_left hPE zero_le_two)
      have htail : μ.real {s : ℝ≥0 | 2 * (1 : ℝ) < s} ≤ 1 / N := by
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        exact Invariance.llerl_gamma_gt_two rate₁ hN one_pos (mul_one _)
      have hSm : MeasurableSet {s : ℝ≥0 | 2 * (1 : ℝ) < s} :=
        measurableSet_lt measurable_const measurable_coe_nnreal_real
      have hind : Integrable ({s : ℝ≥0 | 2 * (1 : ℝ) < s}.indicator fun _ ↦ (4 : ℝ)) μ :=
        (integrable_const _).indicator hSm
      have hsum : Integrable
          (fun s ↦ 2 * p + {s : ℝ≥0 | 2 * (1 : ℝ) < s}.indicator (fun _ ↦ (4 : ℝ)) s) μ :=
        (integrable_const _).add hind
      rw [← integral_sub iaa ib, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hsum (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs]; exact hpt s)).trans ?_
      rw [integral_add (integrable_const _) hind, integral_const, probReal_univ, one_smul,
        integral_indicator_const _ hSm, smul_eq_mul]
      have e : (4 : ℝ) / N = 1 / N * 4 := by ring
      rw [e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right htail (by norm_num))
    -- (ii) from the diffusion to the Brownian motion in `U_z`
    have hI2 : |(∫ s, b (κ * s) ∂μ) - ∫ s, c (κ * s) ∂μ| ≤ K * 2 := by
      have := exponentialClockSum_isProbabilityMeasure rate N
      have hFi (Rm : Measure (ContinuousPath (Vec d))) [IsProbabilityMeasure Rm] :
          Integrable (fun p : ℝ≥0 × ContinuousPath (Vec d) ↦
            {p : ℝ≥0 × ContinuousPath (Vec d) |
              (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r₀) p.2}.indicator
              (fun p ↦ g (p.2 p.1)) p) ((exponentialClockSum rate N).prod Rm) :=
        Integrable.of_bound hF.aestronglyMeasurable 2
          (ae_of_all _ fun q ↦ (norm_indicator_le_norm_self _ _).trans (hg2 _))
      set Obs : ℝ≥0 → ContinuousPath (Vec d) → ℝ := fun t w ↦
        {w : ContinuousPath (Vec d) |
          (t : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r₀) w}.indicator (fun w ↦ g (w t)) w
        with hObs
      have hrw (Rm : Measure (ContinuousPath (Vec d))) [IsProbabilityMeasure Rm] (f : ℝ≥0 → ℝ)
          (hf : Measurable f) (hfe : ∀ t, f t = ∫ w, Obs t w ∂ Rm) :
          ∫ s, f (κ * s) ∂μ = ∫ p : ℝ≥0 × ContinuousPath (Vec d),
            {p : ℝ≥0 × ContinuousPath (Vec d) |
              (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r₀) p.2}.indicator
              (fun p ↦ g (p.2 p.1)) p ∂(exponentialClockSum rate N).prod Rm := by
        rw [← integral_map (measurable_const_mul κ).aemeasurable hf.aestronglyMeasurable, hmap,
          integral_prod _ (hFi Rm)]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        exact hfe t
      rw [hrw P b hbm fun _ ↦ rfl, hrw Q c hcm fun _ ↦ rfl]
      have hle : (rate : ℝ) ≤ 8 * N / T := by
        change (N : ℝ) / (s₀ * T) ≤ 8 * N / T
        rw [div_le_div_iff₀ (mul_pos hs₀0 hT) hT]
        have h8 : 1 ≤ 8 * s₀ := by linarith [hs₀.1]
        have h := mul_le_mul_of_nonneg_left h8 (mul_nonneg hN0.le hT.le)
        linarith
      exact lldec3_clock_sub hd hγ M m hω z hr₀0 rate sigma N hK (hres rate hle) hg hg2 hxUz
    -- (iii) the Brownian motion
    set pbm : ℝ := 2 * d * Real.exp (-(((3 : ℝ) ^ (M' - 1)) ^ 2 / (8 * sigma.1 * T))) with hpbm
    set Sm : ℝ := 2 * (2 ^ d * d * (3 : ℝ) ^ l / Real.sqrt (sigma.1 * T / 8)) with hSmd
    have hsig : (0 : ℝ) < sigma.1 := sigma.2
    have hpbm0 : 0 ≤ pbm := by positivity
    have hSm0 : 0 ≤ Sm := by positivity
    have hI3 : |∫ s, c (κ * s) ∂μ| ≤ 4 * pbm + Sm + 8 / N := by
      set F : Set ℝ≥0 := {s : ℝ≥0 | (1 / 2 : ℝ) < |(s : ℝ) - 1|} with hFdef
      have hFm : MeasurableSet F :=
        measurableSet_lt measurable_const (measurable_coe_nnreal_real.sub_const 1).norm
      have hpt (s : ℝ≥0) : |c (κ * s)| ≤ 4 * pbm + Sm + F.indicator (fun _ ↦ (2 : ℝ)) s := by
        by_cases hs : s ∈ F
        · rw [Set.indicator_of_mem hs]
          linarith [hcB (κ * s)]
        rw [Set.indicator_of_notMem hs, add_zero]
        have hs' : |(s : ℝ) - 1| ≤ 1 / 2 := not_lt.1 hs
        set u := κ * s with hu
        have hur : (u : ℝ) = s₀ * T * s := by rw [hu, NNReal.coe_mul, hκr]
        have hslo : 1 / 2 ≤ (s : ℝ) := by linarith [(abs_le.1 hs').1]
        have hshi : (s : ℝ) ≤ 3 / 2 := by linarith [(abs_le.1 hs').2]
        have hulo : T / 16 ≤ (u : ℝ) := by
          rw [hur]
          calc T / 16 = 1 / 8 * T * (1 / 2) := by ring
            _ ≤ s₀ * T * s := mul_le_mul (mul_le_mul_of_nonneg_right hs₀.1 hT.le) hslo
                (by norm_num) (mul_nonneg hs₀0.le hT.le)
        have huhi : (u : ℝ) ≤ 2 * T := by
          rw [hur]
          calc s₀ * T * s ≤ 7 / 8 * T * (3 / 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hs₀.2 hT.le) hshi s.2
                  (mul_nonneg (by norm_num) hT.le)
            _ ≤ 2 * T := by linarith
        have hu0' : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hulo
        have hu0 : 0 < u := by exact_mod_cast hu0'
        set G : Vec d → ℝ := U.indicator g with hG
        have hUm : MeasurableSet U := hUo.measurableSet
        have hGm : Measurable G := hg.indicator hUm
        have hGB (y : Vec d) : |G y| ≤ 2 := by
          rw [← Real.norm_eq_abs]
          exact (norm_indicator_le_norm_self _ _).trans (hg2 _)
        have eG : c u = ∫ w, {w : ContinuousPath (Vec d) |
            (u : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r₀) w}.indicator
              (fun w ↦ G (w u)) w ∂Q := by
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          refine congrFun (Set.indicator_congr fun v hv ↦ ?_) w
          have hvU := hsub' (ContinuousPath.mem_of_lt_exitTime _ v u hv)
          exact (Set.indicator_of_mem hvU g).symm
        have hvf := Brownian.llbm_killed_vs_free sigma x hUzo u hGm hGB
        rw [← eG] at hvf
        have hexitB :
            Q.real {w | ContinuousPath.exitTime (openCube z r₀) w ≤ (u : ℝ≥0∞)} ≤ pbm := by
          refine ENNReal.toReal_le_of_le_ofReal hpbm0 ?_
          refine (Brownian.llbm_exit_tail sigma hρ0 hu0 hUzo hball).trans ?_
          rw [hpbm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))) _
          refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (mul_pos (by norm_num) hsig) hu0')
            ?_
          calc 4 * sigma.1 * (u : ℝ) ≤ 4 * sigma.1 * (2 * T) :=
                mul_le_mul_of_nonneg_left huhi (mul_nonneg (by norm_num) hsig.le)
            _ = 8 * sigma.1 * T := by ring
        set v : ℝ≥0 := brownianVarianceRate sigma * u with hv
        have hvr : (v : ℝ) = 2 * sigma.1 * u := rfl
        have hv0 : v ≠ 0 := by
          rw [← NNReal.coe_ne_zero, hvr]
          exact (mul_pos (mul_pos two_pos hsig) hu0').ne'
        have hfree : |∫ w, G (w u) ∂Q| ≤ Sm := by
          have hev : Measurable fun w : ContinuousPath (Vec d) ↦ w u :=
            (ContinuousPath.continuous_eval u).measurable
          rw [← integral_map hev.aemeasurable hGm.aestronglyMeasurable, hQ,
            brownianPathLaw_map_eval_pi]
          refine (lldec3_gaussian_cells x hv0 hlk hg hg2 hg0).trans ?_
          rw [hSmd]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
            (Real.sqrt_pos.2 (div_pos (mul_pos hsig hT) (by norm_num))) (Real.sqrt_le_sqrt ?_))
            zero_le_two
          rw [hvr]
          calc sigma.1 * T / 8 = 2 * sigma.1 * (T / 16) := by ring
            _ ≤ 2 * sigma.1 * (u : ℝ) :=
              mul_le_mul_of_nonneg_left hulo (mul_nonneg zero_le_two hsig.le)
        have h4 := abs_sub_abs_le_abs_sub (c u) (∫ w, G (w u) ∂Q)
        have h5 : 2 * 2 * Q.real {w | ContinuousPath.exitTime (openCube z r₀) w ≤ (u : ℝ≥0∞)} ≤
            4 * pbm := by linarith
        linarith
      have htail : μ.real F ≤ 4 / N := by
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        refine (Invariance.llerl_gamma_chebyshev rate₁ hN (mul_one (N : ℝ))
          (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq ?_
        congr 1
        ring
      have hind : Integrable (F.indicator fun _ ↦ (2 : ℝ)) μ := (integrable_const _).indicator hFm
      have hsum : Integrable (fun s ↦ 4 * pbm + Sm + F.indicator (fun _ ↦ (2 : ℝ)) s) μ :=
        (integrable_const _).add hind
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hsum (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs]; exact hpt s)).trans ?_
      rw [integral_add (integrable_const _) hind, integral_const, probReal_univ, one_smul,
        integral_indicator_const _ hFm, smul_eq_mul]
      have e : (8 : ℝ) / N = 4 / N * 2 := by ring
      rw [e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right htail zero_le_two)
    have e : ∫ s : ℝ≥0, a (s₀ * s) ∂μ = ∫ s, killedIntegral hd hγ ν m ω U (κ * s) g x ∂μ :=
      integral_congr_ae (ae_of_all _ hacκ)
    rw [e]
    have e' : bnd = (2 * p + 4 / N) + K * 4 + (4 * pbm + Sm + 8 / N) := by
      rw [hbnd]; ring
    have h1' := abs_le.1 hI1
    have h2' := abs_le.1 hI2
    have h3' := abs_le.1 hI3
    have hK2 : K * 2 ≤ K * 4 := mul_le_mul_of_nonneg_left (by norm_num) hK
    rw [e', abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2]
  have h := lldec3_clock_bound hL h0 h1 ham haB hN rate₁ rfl hmain ϑ
  exact h

end LagrangianIntermittency.Decay
