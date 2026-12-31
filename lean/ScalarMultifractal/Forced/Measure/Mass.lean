module

public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Interfaces.Energyform
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import ScalarMultifractal.Forced.Limit.Main
import ScalarMultifractal.Forced.Measure.Converge
import ScalarMultifractal.Forced.Measure.Escape
import ScalarMultifractal.Forced.Measure.Exists
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.Bounds
import SpontaneousStochasticity.Shell.Actions

/-!
# The mass of the dissipation measure

`sections/14-forced.tex:39,57`, Lemma 13.1(c): almost surely `μ_θ(ℝ^d) = D(θ) = ⟨f, θ⟩ - λ ‖θ‖₂²`,
and this is at most `(4λ)⁻¹ ‖f‖₂²`. The upper bound is the energy identity at `ν > 0`; the lower
bound is that no dissipation escapes to infinity.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Set
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open LagrangianIntermittency
open scoped Topology

namespace ScalarMultifractal.Forced

variable {d : ℕ}

private theorem integral_mul_eq_inner (a b : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) :
    ∫ x, a x * b x = inner ℝ a b := by
  rw [L2.inner_def, ← setIntegral_univ]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])

/-- The smooth cutoff which is `1` on the ball of radius `k + 1` and `0` outside the ball of radius
`k + 2`. -/
private theorem exists_bump (d : ℕ) : ∃ ζ : ℕ → Vec d → ℝ, ∀ k, ContDiff ℝ (⊤ : ℕ∞)
    (ζ k) ∧ HasCompactSupport (ζ k) ∧
    (∀ x, 0 ≤ ζ k x ∧ ζ k x ≤ 1) ∧ ∀ x, ‖x‖ ≤ k + 1 → ζ k x = 1 := by
  let b (k : ℕ) : ContDiffBump (0 : Vec d) := ⟨k + 1, k + 2, by positivity, by linarith⟩
  exact ⟨fun k ↦ b k, fun k ↦ ⟨(b k).contDiff, (b k).hasCompactSupport, fun x ↦
    ⟨(b k).nonneg, (b k).le_one⟩,
    fun x hx ↦ (b k).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)⟩⟩

/-- One sample: a finite measure which is the limit of dissipations, no part of which escapes to
infinity, has the mass of the limit of the total dissipations. -/
private theorem real_univ_eq {μ : Measure (Vec d)} [IsFiniteMeasure μ] {G : ℕ → Vec d → ℝ} {D : ℝ}
    (hG : ∀ n, Integrable (G n)) (h0 : ∀ n x, 0 ≤ G n x)
    (hD : Tendsto (fun n ↦ ∫ x, G n x) atTop (𝓝 D))
    (hlim : ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
      Tendsto (fun n ↦ ∫ x, χ x * G n x) atTop (𝓝 (∫ x, χ x ∂μ)))
    (hesc : ∀ ε > 0, ∃ r : ℝ, ∀ᶠ n in atTop, D - ε ≤ ∫ x in Metric.ball 0 r, G n x)
      : μ.real univ = D := by
  obtain ⟨ζ, hζ⟩ := exists_bump d
  have hc k : Continuous (ζ k) := (hζ k).1.continuous
  have ha k x : ‖ζ k x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ((hζ k).2.2.1 x).1]
    exact ((hζ k).2.2.1 x).2
  have hi k n : Integrable fun x ↦ ζ k x * G n x :=
    (hG n).bdd_mul (hc k).aestronglyMeasurable (.of_forall (ha k))
  have hiμ k : Integrable (ζ k) μ := (hc k).integrable_of_hasCompactSupport (hζ k).2.1
  refine le_antisymm ?_ (le_of_forall_sub_le fun ε hε ↦ ?_)
  · have h1 : Tendsto (fun k ↦ ∫ x, ζ k x ∂μ) atTop (𝓝 (∫ _x, (1 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun k ↦ (hc k).aestronglyMeasurable)
        (integrable_const _)
        (fun k ↦ .of_forall (ha k)) (.of_forall fun x ↦ tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
          exact ((hζ k).2.2.2 x ((Nat.ceil_le.1 hk).trans (by linarith))).symm))
    rw [integral_const, smul_eq_mul, mul_one] at h1
    refine le_of_tendsto' h1 fun k ↦ le_of_tendsto_of_tendsto' (hlim _ (hc k) (hζ k).2.1) hD fun n ↦
      ?_
    exact integral_mono (hi k n) (hG n) fun x ↦ mul_le_of_le_one_left (h0 n x) ((hζ k).2.2.1 x).2
  · obtain ⟨r, hr⟩ := hesc ε hε
    obtain ⟨k, hk⟩ := exists_nat_ge r
    have h1 : D - ε ≤ ∫ x, ζ k x ∂μ := by
      refine ge_of_tendsto (hlim _ (hc k) (hζ k).2.1) (hr.mono fun n hn ↦ hn.trans ?_)
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono ((hG n).indicator measurableSet_ball) (hi k n) fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball (0 : Vec d) r
      · dsimp only
        rw [indicator_of_mem hx, (hζ k).2.2.2 x (by linarith [mem_ball_zero_iff.1 hx]), one_mul]
      · dsimp only
        rw [indicator_of_notMem hx]
        exact mul_nonneg ((hζ k).2.2.1 x).1 (h0 n x)
    have h2 := integral_mono (hiμ k) (integrable_const (1 : ℝ)) fun x ↦ ((hζ k).2.2.1 x).2
    rw [integral_const, smul_eq_mul, mul_one] at h2
    exact h1.trans h2

/-- **Lemma 13.1(c).** Every finite random measure `μ_θ` which is the limit in probability of the
local dissipations has almost surely the mass `⟨f, θ⟩ - λ ‖θ‖₂²`, where `θ` is the inviscid
resolvent at the reversed shells. This is at most `(4λ)⁻¹ ‖f‖₂²`, hence at most `λ⁻¹ ‖f‖₂²`. -/
theorem ae_dissipationMeasure_univ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P → ∀ lam : ℝ, 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    ∀ (g : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (μ : ShellSequence d →
        Measure (Vec d)),
    (∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
    (∀ᵐ ω ∂P.toMeasure, IsFiniteMeasure (μ ω)) →
    (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μ ω) →
    ∀ᵐ ω ∂P.toMeasure,
      let θ : Vec d → ℝ := inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam
        (MemLp.toLp f (hf.restrict _))
      (μ ω).real univ = (∫ x, f x * θ x) - lam * ∫ x, θ x ^ 2 ∧
      (μ ω).real univ ≤ (4 * lam)⁻¹ * ∫ x, f x ^ 2 ∧ (μ ω).real univ ≤ lam⁻¹ * ∫ x, f x ^ 2 := by
  obtain ⟨γ1, h1, h1', H1⟩ := exists_seq_ae_tendsto_dissipation d hd cstar hcstar
  obtain ⟨γ2, h2, -, H2⟩ := ae_tendsto_viscousResolvent_seq d hd cstar hcstar
  obtain ⟨γ3, h3, -, H3⟩ := ae_exists_ball_le_dissipation d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), lt_min h1 (lt_min h2 h3), (min_le_left _ _).trans h1', ?_⟩
  intro γ hγ hle P hP lam hlam f hfc hf0 hf g μ hg hfin hlim
  simp only [le_min_iff] at hle
  obtain ⟨νs, -, hν, H1⟩ := H1 γ hγ hle.1 P hP lam hlam f hfc hf0 hf
  let f2 := MemLp.toLp f (hf.restrict (univ : Set (Vec d)))
  have hf2 : ⇑f2 =ᵐ[volume] f := by
    simpa only [Measure.restrict_univ] using MemLp.coeFn_toLp (hf.restrict (univ : Set (Vec d)))
  obtain ⟨B, -, hB⟩ := exists_ae_abs_toLp_le hfc hf0 (hf.restrict (univ : Set (Vec d)))
  have hfB : ∀ᵐ x, |f2 x| ≤ B := (ae_restrict_iff' .univ).1 hB |>.mono fun _ h ↦ h trivial
  have hneg := (Shell.measurePreserving_negate hP).quasiMeasurePreserving
  filter_upwards [hg, hfin, H1 g μ hg hfin hlim, hneg.ae (H2 γ hγ hle.2.1 P hP),
    hneg.ae (H3 γ hγ hle.2.2 P hP)]
    with ω ⟨hω, hu⟩ hfinω hconv ⟨_, hL2⟩ ⟨_, hesc⟩
  let Θ : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) :=
    inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam f2
  have hΘ := hL2 lam hlam f hfc hf0 hf νs (fun n ↦ g (νs n) ω) hν fun n ↦ hu _
  have hbd n := viscousResolvent_bounds hd hγ _ (νs n) hlam f2 _ (hu (νs n))
  have hE n : ∫ x, (νs n).1 * ‖(g (νs n) ω).2 x‖ ^ 2 =
      inner ℝ f2 (g (νs n) ω).1 - lam * ‖(g (νs n) ω).1‖ ^ 2 := by
    rw [(integral_dissipation _ _).2, ← integral_mul_eq_inner, ← (hbd n).1]
    ring
  have hD : Tendsto (fun n ↦ ∫ x, (νs n).1 * ‖(g (νs n) ω).2 x‖ ^ 2) atTop
    (𝓝 (inner ℝ f2 Θ - lam * ‖Θ‖ ^ 2)) := by
    simp only [hE]
    exact (tendsto_const_nhds.inner hΘ).sub ((hΘ.norm.pow 2).const_mul lam)
  have hmass : (μ ω).real univ = inner ℝ f2 Θ - lam * ‖Θ‖ ^ 2 := by
    refine real_univ_eq (fun n ↦ (integral_dissipation _ _).1)
      (fun n x ↦ mul_nonneg (νs n).2.le (sq_nonneg _)) hD hconv
      fun ε hε ↦ ?_
    obtain ⟨r, hr⟩ := hesc lam hlam f2 Θ B hfB ε hε
    refine ⟨r, ?_⟩
    rw [← integral_mul_eq_inner]
    exact hr νs (fun n ↦ g (νs n) ω) hν (fun n ↦ hu _) hΘ
  have hsq (a : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) : ‖a‖ ^ 2 = ∫ x, a x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← integral_mul_eq_inner]
    simp only [sq]
  have hfsq : ∫ x, f x ^ 2 = ‖f2‖ ^ 2 := by
    rw [hsq]
    exact integral_congr_ae (hf2.mono fun x hx ↦ by dsimp only; rw [hx])
  have hle4 : (μ ω).real univ ≤ (4 * lam)⁻¹ * ∫ x, f x ^ 2 := by
    rw [hmass, hfsq]
    refine le_of_tendsto' hD fun n ↦ ?_
    rw [(integral_dissipation _ _).2]
    exact (hbd n).2.1
  refine ⟨?_, hle4, hle4.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x ↦
    sq_nonneg _))⟩
  · rw [hmass, hsq, ← integral_mul_eq_inner]
    exact congrArg (· - _) (integral_congr_ae (hf2.mono fun x hx ↦ by dsimp only; rw [hx]))
  · exact inv_anti₀ hlam (by linarith)

end ScalarMultifractal.Forced
