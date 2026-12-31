module

public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.Exports.HomogenizationP3
import LagrangianIntermittency.InviscidRes.Viscous.Main
import LagrangianIntermittency.Sobolev.Square.Product
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import ScalarMultifractal.Forced.Measure.Cutoff
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.Local
import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Twoform.Flux
import SpontaneousStochasticity.Viscous.Data.Series

/-!
# The dissipation tested with a resolvent of the reversed stream

`sections/14-forced.tex:57` (proof of Lemma 13.1(c)). Let `u` be the viscous resolvent of `f` for
the stream `k̂`, and `v` a bounded viscous resolvent of `g` for the stream `-k̂`, both for the same
`ν > 0`. Then `∫ v ν|∇u|² = ∫ (f - λu) u v - ½ ∫ (g - λ'v) u²`: the stream does not appear on the
right side. The source cites SS (12.12), with the smooth windows `χ_R`, for the lower bound of the
mass; this identity is used here instead. Outside the support of its load a viscous resolvent
satisfies the maximum principle.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 TopologicalSpace Filter Set
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal Topology

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : {v : ℝ // 0 < v}}
  {lam lam' : ℝ}
  {f g : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))}
  {u v : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}

/-- The energy density of a viscous field: the skew part drops out. -/
private theorem flux_self (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) (ν : {v : ℝ // 0 < v})
    (x : Vec d)
    (p : EuclideanSpace ℝ (Fin d)) :
    vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp p)) (WithLp.ofLp p) =
      ν.1 * ‖p‖ ^ 2 := by
  have h := Resolvent.killedWeak_flux_transpose (Viscous.anchoredStream_skew hγ j x) ν.1
    (WithLp.ofLp p)
    (WithLp.ofLp p)
  have h2 : vecDot (WithLp.ofLp p) (WithLp.ofLp p) = ‖p‖ ^ 2 := (HilbertVec.norm_sq_ofVec _).symm
  rw [sub_eq_add_neg] at h
  simp only [Twoform.twoform_matVecMul_viscous, neg_matVecMul, vecDot_add_left, vecDot_neg_left,
    vecDot_smul_left] at h ⊢
  rw [← h2]
  linarith only [h]

/-- The equation of a viscous resolvent on a ball, tested with a zero-trace function of the ball
that vanishes outside the ball: both sides as integrals over the ball, and the flux term is
integrable. -/
private theorem test_ball (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) (r : ℝ)
    (z : H10Function (Metric.ball (0 : Vec d) r)) :
    IntegrableOn (fun x ↦
      vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp (u.2 x)))
      (z.toH1Function.grad x)) (Metric.ball 0 r) ∧
    ∫ x in Metric.ball 0 r, vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x)
      (WithLp.ofLp (u.2 x)))
        (z.toH1Function.grad x) =
      ∫ x in Metric.ball 0 r, (f x - lam * u.1 x) * z.toH1Function.toFun x := by
  have hQ := isOpenBoundedConvexDomain_ball (d := d) r
  refine ⟨?_, viscousResolvent_weak_h10 hu hQ z⟩
  obtain ⟨w, -, hwg⟩ := exists_h1Function_viscousResolvent hu
  have hflux := LagrangianIntermittency.InviscidRes.lrvisc_flux_memL2 hγ j ν.2 hQ
    (w.restrict hQ.isOpen (subset_univ _))
  have hg : (w.restrict hQ.isOpen (subset_univ (Metric.ball (0 : Vec d) r))).grad =
    fun x ↦ WithLp.ofLp (u.2 x) := hwg
  rw [hg] at hflux
  have : IsFiniteMeasure (volumeMeasureOn (Metric.ball (0 : Vec d) r)) :=
    hQ.isBoundedDomain.isFiniteMeasure_restrict_volume
  exact integrableOn_vecDot_of_memVectorL2 hflux z.toH1Function.grad_memVectorL2

/-- A smooth cutoff times a function of `H¹` of the ball is a zero-trace function, with the product
gradient. -/
private theorem exists_h10_cutoff_mul {r : ℝ} {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hs : tsupport χ ⊆ Metric.ball 0 r) (w : H1Function (Metric.ball (0 : Vec d) r)) :
    ∃ z : H10Function (Metric.ball (0 : Vec d) r), z.toH1Function.toFun =
      (fun x ↦ χ x * w.toFun x) ∧
      z.toH1Function.grad = fun x i ↦ χ x * w.grad x i + w.toFun x * fderiv ℝ χ x (basisVec i) := by
  have hQ := isOpenBoundedConvexDomain_ball (d := d) r
  have hc : HasCompactSupport χ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ) (Metric.isBounded_ball.subset hs)
  obtain ⟨z₀, hz₀⟩ := memH10_mul_of_contDiff_hasCompactSupport hQ hχ hc hs w.memH1
  obtain ⟨z, hz⟩ := LagrangianIntermittency.Sobolev.ljsq_h10_of_ae_eq hQ
    (w.mulContDiffHasCompactSupport hχ hc) z₀
    (.of_eq (by rw [hz₀, H1Function.mulContDiffHasCompactSupport_toFun]))
  exact ⟨z, by rw [hz, H1Function.mulContDiffHasCompactSupport_toFun],
    by rw [hz, H1Function.mulContDiffHasCompactSupport_grad]⟩

/-- The equation of `u` tested with `χ p q`, for bounded `p, q ∈ H¹(ℝ^d)` and a smooth cutoff
`χ`. -/
private theorem test_cutoff_mul_mul (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) {r : ℝ}
    {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : tsupport χ ⊆ Metric.ball 0 r) (hχ1 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (p q : H1Function (univ : Set (Vec d))) {b c : ℝ} (hp : ∀ᵐ x, |p.toFun x| ≤ b)
    (hq : ∀ᵐ x, |q.toFun x| ≤ c) :
    let F :=
      fun x ↦ vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp (u.2 x)))
      (q.toFun x • (χ x • p.grad x + p.toFun x • fun i ↦ fderiv ℝ χ x (basisVec i)) +
        (χ x * p.toFun x) • q.grad x)
    Integrable F ∧ ∫ x, F x = ∫ x, (f x - lam * u.1 x) * (χ x * p.toFun x * q.toFun x) := by
  intro F
  have hQ := isOpenBoundedConvexDomain_ball (d := d) r
  let P := p.restrict hQ.isOpen (subset_univ _)
  let Q := q.restrict hQ.isOpen (subset_univ _)
  obtain ⟨z, hz, hzg⟩ := exists_h10_cutoff_mul hχ hs P
  obtain ⟨w, hw, hwg⟩ := LagrangianIntermittency.Sobolev.ljsq_exists_h10_mul hQ z Q (B := b)
    (C := c)
    (by
      rw [hz]
      filter_upwards [ae_restrict_of_ae hp] with x hx
      rw [abs_mul, abs_of_nonneg (hχ1 x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 x).2).trans hx)
    (ae_restrict_of_ae hq)
  obtain ⟨h1, h2⟩ := test_ball hu r w
  have hχ0 (x) (hx : x ∉ Metric.ball (0 : Vec d) r) : χ x = 0 ∧ fderiv ℝ χ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h), fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦
      hx (hs h)⟩
  have hF0 (x) (hx : x ∉ Metric.ball (0 : Vec d) r) : F x = 0 := by
    simp only [F, (hχ0 x hx).1, (hχ0 x hx).2, zero_apply, zero_smul, zero_mul, zero_add, add_zero]
    simp [vecDot]
  have hg : w.toH1Function.grad = fun x ↦ q.toFun x • (χ x • p.grad x + p.toFun x • fun i ↦
      fderiv ℝ χ x (basisVec i)) + (χ x * p.toFun x) • q.grad x := by
    rw [hwg, hz, hzg]
    rfl
  rw [hg] at h1 h2
  refine ⟨(integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).1 h1, ?_⟩
  · by_contra h
    exact hx (hF0 x h)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0, h2, hw, hz]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp only [(hχ0 x hx).1, zero_mul, mul_zero]

private theorem memLp_fst (F : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) :
    MemLp F 2 (volume : Measure (Vec d)) := by
  simpa only [Measure.restrict_univ] using Lp.memLp F

private theorem memLp_vecNorm (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    MemLp (fun x ↦ vecNorm (WithLp.ofLp (F x))) 2 (volume : Measure (Vec d)) :=
  (Lp.memLp F).norm

private theorem tendsto_inv_sqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))))

/-- **The dissipation of `u` tested with a bounded resolvent `v` of the reversed stream.** -/
theorem integral_mul_dissipation_eq (hu : isWholeSpaceWeakResolvent hγ j ν lam f u)
    (hv : isWholeSpaceWeakResolvent hγ (Gauge.negateOmegaReg j) ν lam' g v) {b c : ℝ}
    (hub : ∀ᵐ x, |u.1 x| ≤ b) (hvc : ∀ᵐ x, |v.1 x| ≤ c) :
    ∫ x, v.1 x * (ν.1 * ‖u.2 x‖ ^ 2) =
      (∫ x, (f x - lam * u.1 x) * (v.1 x * u.1 x)) - 1 / 2 * ∫ x, (g x - lam' * v.1 x) *
        (u.1 x * u.1 x) := by
  obtain ⟨U, hU, hUg⟩ := exists_h1Function_viscousResolvent hu
  obtain ⟨V, hV, hVg⟩ := exists_h1Function_viscousResolvent hv
  obtain ⟨χ, r, B, hB, hχ, hχ1, hχB⟩ := exists_cutoff_sequence d
  obtain ⟨K, hK, hKb⟩ := exists_flux_cutoff_bound hγ j ν
  obtain ⟨K', hK', hKb'⟩ := exists_flux_cutoff_bound hγ (Gauge.negateOmegaReg j) ν
  have hu2 := memLp_fst u.1
  have hv2 := memLp_fst v.1
  have hdiss : Integrable fun x ↦ v.1 x * (ν.1 * ‖u.2 x‖ ^ 2) :=
    ((Lp.memLp u.2).norm.integrable_sq.const_mul _).bdd_mul hv2.aestronglyMeasurable hvc
  have hvu : MemLp (fun x ↦ v.1 x * u.1 x) 2 (volume : Measure (Vec d)) :=
    hu2.of_le_mul (hv2.aestronglyMeasurable.mul hu2.aestronglyMeasurable)
      (hvc.mono fun x hx ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  have huu : MemLp (fun x ↦ u.1 x * u.1 x) 2 (volume : Measure (Vec d)) :=
    hu2.of_le_mul (hu2.aestronglyMeasurable.mul hu2.aestronglyMeasurable)
      (hub.mono fun x hx ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  have hR1 : Integrable fun x ↦ (f x - lam * u.1 x) * (v.1 x * u.1 x) :=
    ((memLp_fst f).sub (hu2.const_mul lam)).integrable_mul hvu
  have hR2 : Integrable fun x ↦ (g x - lam' * v.1 x) * (u.1 x * u.1 x) :=
    ((memLp_fst g).sub (hv2.const_mul lam')).integrable_mul huu
  let H : Vec d → ℝ := fun x ↦ K * (|v.1 x * u.1 x| * vecNorm (WithLp.ofLp (u.2 x))) +
    K' * (|u.1 x * u.1 x| * vecNorm (WithLp.ofLp (v.2 x)))
  have hH : Integrable H :=
    ((hvu.norm.integrable_mul (memLp_vecNorm u.2)).const_mul K).add
      ((huu.norm.integrable_mul (memLp_vecNorm v.2)).const_mul K')
  -- the identity with a cutoff
  have hn (n : ℕ) : |(∫ x, χ n x * (v.1 x * (ν.1 * ‖u.2 x‖ ^ 2))) -
      ((∫ x, χ n x * ((f x - lam * u.1 x) * (v.1 x * u.1 x))) -
        1 / 2 * ∫ x, χ n x * ((g x - lam' * v.1 x) * (u.1 x * u.1 x)))| ≤
      B * (Real.sqrt (n + 1))⁻¹ * ∫ x, H x := by
    obtain ⟨hs, hsupp, h01⟩ := hχ n
    obtain ⟨i1, e1⟩ := test_cutoff_mul_mul hu hs hsupp h01 V U (hV ▸ hvc) (hU ▸ hub)
    obtain ⟨i2, e2⟩ := test_cutoff_mul_mul hv hs hsupp h01 U U (hU ▸ hub) (hU ▸ hub)
    rw [hU, hV, hUg, hVg] at i1 e1
    rw [hU, hUg] at i2 e2
    beta_reduce at i1 e1 i2 e2
    have hL : Integrable fun x ↦ χ n x * (v.1 x * (ν.1 * ‖u.2 x‖ ^ 2)) :=
      hdiss.bdd_mul (c := 1) hs.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2)
    have e1' : ∫ x, (f x - lam * u.1 x) * (χ n x * v.1 x * u.1 x) =
        ∫ x, χ n x * ((f x - lam * u.1 x) * (v.1 x * u.1 x)) :=
      integral_congr_ae (.of_forall fun x ↦ by ring)
    have e2' : ∫ x, (g x - lam' * v.1 x) * (χ n x * u.1 x * u.1 x) =
        ∫ x, χ n x * ((g x - lam' * v.1 x) * (u.1 x * u.1 x)) :=
      integral_congr_ae (.of_forall fun x ↦ by ring)
    have hi := i1.sub (i2.const_mul (1 / 2))
    simp only [Pi.sub_def] at hi
    rw [← e1', ← e2', ← e1, ← e2, ← integral_const_mul, ← integral_sub i1 (i2.const_mul (1 / 2)),
      ← integral_sub hL hi, ← integral_const_mul]
    refine (Real.norm_eq_abs _).symm.trans_le
      (norm_integral_le_of_norm_le (hH.const_mul _) (.of_forall fun x ↦ ?_))
    set q : Vec d := fun i ↦ fderiv ℝ (χ n) x (basisVec i)
    have h1 := hKb x (WithLp.ofLp (u.2 x)) q _ (hχB n x)
    have h2 := hKb' x (WithLp.ofLp (v.2 x)) q _ (hχB n x)
    have h3 := flux_self hγ j ν x (u.2 x)
    have h4 : vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp (u.2 x)))
          (WithLp.ofLp (v.2 x)) =
        vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ (Gauge.negateOmegaReg j) x)
          (WithLp.ofLp (v.2 x))) (WithLp.ofLp (u.2 x)) := by
      rw [Gauge.anchoredStream_negate_omegaReg, ← sub_eq_add_neg]
      exact Resolvent.killedWeak_flux_transpose (Viscous.anchoredStream_skew hγ j x) ν.1 _ _
    simp only [vecDot_add_right, vecDot_smul_right, h3, h4]
    set X := vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp (u.2 x))) q
    set Y := vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ (Gauge.negateOmegaReg j) x)
      (WithLp.ofLp (v.2 x))) q
    have h5 : |v.1 x * u.1 x * X| ≤ |v.1 x * u.1 x| *
        (K * (B * (Real.sqrt (n + 1))⁻¹) * vecNorm (WithLp.ofLp (u.2 x))) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h6 : |u.1 x * u.1 x * Y| ≤ |u.1 x * u.1 x| *
        (K' * (B * (Real.sqrt (n + 1))⁻¹) * vecNorm (WithLp.ofLp (v.2 x))) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    calc _ = |-(v.1 x * u.1 x * X) + 1 / 2 * (u.1 x * u.1 x * Y)| := by
          rw [Real.norm_eq_abs]; congr 1; ring
      _ ≤ |v.1 x * u.1 x * X| + |u.1 x * u.1 x * Y| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul (1 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith only [abs_nonneg (u.1 x * u.1 x * Y)]
      _ ≤ _ := (add_le_add h5 h6).trans_eq (by simp only [H]; ring)
  -- the cutoffs are removed
  have hc n : Continuous (χ n) := (hχ n).1.continuous
  have h01 n := (hχ n).2.2
  have hlim := (tendsto_integral_cutoff_mul hc h01 hχ1 hdiss).sub
    ((tendsto_integral_cutoff_mul hc h01 hχ1 hR1).sub
    ((tendsto_integral_cutoff_mul hc h01 hχ1 hR2).const_mul (1 / 2)))
  have h0 : Tendsto (fun n : ℕ ↦ B * (Real.sqrt (n + 1))⁻¹ * ∫ x, H x) atTop (𝓝 0) := by
    have h := (tendsto_inv_sqrt.const_mul B).mul_const (∫ x, H x)
    simpa only [mul_zero, zero_mul] using h
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim (squeeze_zero_norm hn h0))

/-- **Maximum principle outside the load.** If the load of a viscous resolvent vanishes outside a
ball and the resolvent is at most `δ ≥ 0` on a shell around this ball, then it is at most `δ`
outside the ball. -/
theorem viscousResolvent_le_of_le_shell (hlam : 0 < lam)
    (hv : isWholeSpaceWeakResolvent hγ j ν lam g v)
    {ρ ρ' δ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ') (hδ : 0 ≤ δ) (hg : ∀ᵐ x : Vec d, ρ ≤ ‖x‖ → g x = 0)
    (hs : ∀ᵐ x : Vec d, ρ ≤ ‖x‖ → ‖x‖ ≤ ρ' → v.1 x ≤ δ) : ∀ᵐ x : Vec d, ρ ≤ ‖x‖ → v.1 x ≤ δ := by
  obtain ⟨V, hV, hVg⟩ := exists_h1Function_viscousResolvent hv
  obtain ⟨χ, r, B, hB, hχ, hχ1, hχB⟩ := exists_cutoff_sequence d
  obtain ⟨K, hK, hKb⟩ := exists_flux_cutoff_bound hγ j ν
  have hv2 := memLp_fst v.1
  let η : ContDiffBump (0 : Vec d) := ⟨ρ, ρ', hρ, hρ'⟩
  let ζ : Vec d → ℝ := fun x ↦ 1 - η x
  let W : Vec d → ℝ := fun x ↦ max (v.1 x - δ) 0
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := η.contDiff
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := contDiff_const.sub hη
  have hζ01 (x) : 0 ≤ ζ x ∧ ζ x ≤ 1 := ⟨sub_nonneg.2 η.le_one, sub_le_self _ η.nonneg⟩
  have hW0 (x) : 0 ≤ W x := le_max_right _ _
  have hWv (x) : ‖W x‖ ≤ ‖v.1 x‖ := by
    rw [Real.norm_of_nonneg (hW0 x)]
    exact max_le ((sub_le_self _ hδ).trans (le_abs_self _)) (norm_nonneg _)
  have hW2 : MemLp W 2 (volume : Measure (Vec d)) := hv2.of_le
    ((hv2.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
    (.of_forall hWv)
  -- the truncation vanishes where the inner cutoff varies
  have hWζ : ∀ᵐ x, ∀ i, W x * fderiv ℝ ζ x (basisVec i) = 0 := by
    filter_upwards [hs] with x hx i
    have hd : fderiv ℝ ζ x = -fderiv ℝ η x := fderiv_const_sub 1
    rw [hd]
    by_cases h1 : ‖x‖ < ρ
    · have h : fderiv ℝ η x = 0 := by
        rw [(η.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 h1)).fderiv_eq]
        exact fderiv_const_apply 1
      simp [h]
    by_cases h2 : ‖x‖ ≤ ρ'
    · have h : W x = 0 := max_eq_right (sub_nonpos.2 (hx (not_lt.1 h1) h2))
      rw [h, zero_mul]
    · have h : fderiv ℝ η x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) (by
        rw [η.tsupport_eq, mem_closedBall_zero_iff]; exact h2)
      simp [h]
  have hG : Integrable fun x ↦ ζ x * W x ^ 2 :=
    hW2.integrable_sq.bdd_mul (c := 1) hζ.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hζ01 x).1]; exact (hζ01 x).2)
  have hH : Integrable fun x ↦ W x * vecNorm (WithLp.ofLp (v.2 x)) :=
    hW2.integrable_mul (memLp_vecNorm v.2)
  -- the energy inequality with a cutoff
  have hn (n : ℕ) : lam * ∫ x, χ n x * (ζ x * W x ^ 2) ≤
      K * (B * (Real.sqrt (n + 1))⁻¹) * ∫ x, W x * vecNorm (WithLp.ofLp (v.2 x)) := by
    obtain ⟨hχs, hsupp, h01⟩ := hχ n
    have hQ := isOpenBoundedConvexDomain_ball (d := d) (r n)
    obtain ⟨T, hT, hTg⟩ := exists_h1_max_sub_const hQ (V.restrict hQ.isOpen (subset_univ _)) δ
    have hsupp' : tsupport (fun x ↦ χ n x * ζ x) ⊆ Metric.ball 0 (r n) :=
      (closure_mono fun x hx ↦ left_ne_zero_of_mul hx).trans hsupp
    obtain ⟨z, hz, hzg⟩ := exists_h10_cutoff_mul (hχs.mul hζ) hsupp' T
    obtain ⟨i1, e1⟩ := test_ball hv (r n) z
    have hTW : T.toFun = W := by rw [hT]; change (fun x ↦ max (V.toFun x - δ) 0) = W; rw [hV]
    have hTg' : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Vec d) (r n)),
        T.grad x = {y | δ < v.1 y}.indicator (fun x ↦ WithLp.ofLp (v.2 x)) x := by
      filter_upwards [hTg] with x hx
      rw [hx]
      change {y | δ < V.toFun y}.indicator V.grad x = _
      rw [hV, hVg]
    have hsub (F : Vec d → ℝ) : ∫ x in Metric.ball 0 (r n), χ n x * F x = ∫ x, χ n x * F x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), zero_mul]
    have hχG : Integrable fun x ↦ χ n x * (ζ x * W x ^ 2) :=
      hG.bdd_mul (c := 1) hχs.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2)
    have hload : ∫ x in Metric.ball 0 (r n), (g x - lam * v.1 x) * z.toH1Function.toFun x ≤
        -(lam * ∫ x, χ n x * (ζ x * W x ^ 2)) := by
      rw [← hsub, ← integral_const_mul, ← integral_neg]
      have hgL : MemLp (fun x ↦ g x - lam * v.1 x) 2
        (volume.restrict (Metric.ball (0 : Vec d) (r n))) :=
        ((memLp_fst g).sub (hv2.const_mul lam)).restrict _
      refine integral_mono_ae (hgL.integrable_mul z.toH1Function.memL2)
        (hχG.restrict.const_mul lam).neg ?_
      filter_upwards [ae_restrict_of_ae hg] with x hx
      rw [hz, hTW]
      dsimp only
      by_cases h : ρ ≤ ‖x‖
      · rw [hx h, zero_sub]
        have h1 : W x * W x ≤ v.1 x * W x := by
          rcases le_total (v.1 x - δ) 0 with h' | h'
          · have : W x = 0 := max_eq_right h'
            rw [this, mul_zero, mul_zero]
          · refine mul_le_mul_of_nonneg_right ?_ (hW0 x)
            have : W x = v.1 x - δ := max_eq_left h'
            rw [this]; exact sub_le_self _ hδ
        have h2 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam.le (mul_nonneg (h01 x).1 (hζ01 x).1))
        linarith only [h2]
      · have : ζ x = 0 := by
          have : η x = 1 := η.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (not_le.1 h).le)
          change 1 - η x = 0
          rw [this, sub_self]
        rw [this]
        simp
    have hflux : -(K * (B * (Real.sqrt (n + 1))⁻¹) * ∫ x, W x * vecNorm (WithLp.ofLp (v.2 x))) ≤
        ∫ x in Metric.ball 0 (r n), vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x)
          (WithLp.ofLp (v.2 x))) (z.toH1Function.grad x) := by
      have hC0 : 0 ≤ K * (B * (Real.sqrt (n + 1))⁻¹) := by positivity
      refine (neg_le_neg (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s :=
        Metric.ball 0 (r n)) hH (.of_forall fun x ↦
        mul_nonneg (hW0 x) (vecNorm_nonneg _))) hC0)).trans ?_
      rw [← integral_const_mul, ← integral_neg]
      refine integral_mono_ae (hH.restrict.const_mul _).neg i1 ?_
      filter_upwards [hTg', ae_restrict_of_ae hWζ] with x h1 h2
      set q : Vec d := fun i ↦ fderiv ℝ (χ n) x (basisVec i)
      have h3 := hKb x (WithLp.ofLp (v.2 x)) q _ (hχB n x)
      have h4 : z.toH1Function.grad x = (χ n x * ζ x) • T.grad x + (W x * ζ x) • q := by
        rw [hzg, hTW]
        funext i
        have hf : fderiv ℝ (fun x ↦ χ n x * ζ x) x = χ n x • fderiv ℝ ζ x +
          ζ x • fderiv ℝ (χ n) x :=
          fderiv_fun_mul (hχs.differentiable (by simp) x) (hζ.differentiable (by simp) x)
        simp only [hf, add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, q]
        linear_combination χ n x * h2 i
      rw [h4, vecDot_add_right, vecDot_smul_right, vecDot_smul_right]
      have h5 : 0 ≤
        vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp (v.2 x)))
          (T.grad x) := by
        rw [h1]
        by_cases h : x ∈ {y | δ < v.1 y}
        · rw [indicator_of_mem h, flux_self]
          exact mul_nonneg ν.2.le (sq_nonneg _)
        · rw [indicator_of_notMem h]
          simp [vecDot]
      set X := vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp (v.2 x)))
        q
      have h6 : W x * ζ x * |X| ≤
        W x * (K * (B * (Real.sqrt (n + 1))⁻¹) * vecNorm (WithLp.ofLp (v.2 x))) :=
        mul_le_mul (mul_le_of_le_one_right (hW0 x) (hζ01 x).2) h3 (abs_nonneg _) (hW0 x)
      have h7 := mul_nonneg (mul_nonneg (h01 x).1 (hζ01 x).1) h5
      have h8 := mul_le_mul_of_nonneg_left (neg_abs_le X) (mul_nonneg (hW0 x) (hζ01 x).1)
      linarith only [h6, h7, h8]
    linarith only [hload, hflux, e1]
  have hzero : ∫ x, ζ x * W x ^ 2 ≤ 0 := by
    have h1 :=
      (tendsto_integral_cutoff_mul (fun n ↦ (hχ n).1.continuous) (fun n ↦ (hχ n).2.2) hχ1
      hG).const_mul lam
    have h2 : Tendsto (fun n : ℕ ↦ K * (B * (Real.sqrt (n + 1))⁻¹) * ∫ x, W x *
      vecNorm (WithLp.ofLp (v.2 x)))
        atTop (𝓝 0) := by
      have h := ((tendsto_inv_sqrt.const_mul B).const_mul K).mul_const
        (∫ x, W x * vecNorm (WithLp.ofLp (v.2 x)))
      simpa only [mul_zero, zero_mul] using h
    exact nonpos_of_mul_nonpos_right (le_of_tendsto_of_tendsto' h1 h2 hn) hlam
  have h0 (x) : 0 ≤ ζ x * W x ^ 2 := mul_nonneg (hζ01 x).1 (sq_nonneg _)
  filter_upwards
    [hs, (integral_eq_zero_iff_of_nonneg h0 hG).1 (le_antisymm hzero (integral_nonneg h0))]
    with x h1 h2 h3
  by_cases h : ‖x‖ ≤ ρ'
  · exact h1 h3 h
  have hη0 : η x = 0 := η.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 h).le)
  have h4 : W x ^ 2 = 0 := by
    have h5 : ζ x = 1 := by change 1 - η x = 1; rw [hη0, sub_zero]
    simpa only [h5, one_mul, Pi.zero_apply] using h2
  exact sub_nonpos.1 ((le_max_left _ _).trans (pow_eq_zero_iff two_ne_zero |>.1 h4).le)

end ScalarMultifractal.Forced
