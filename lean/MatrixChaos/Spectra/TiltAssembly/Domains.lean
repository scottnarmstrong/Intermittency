module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Frozen.Defs.closedCube
public import Mathlib.Analysis.Convex.Basic
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Geometry
import MatrixChaos.Spectra.Variational.Direction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exhaustion of the two tilt domains by compact convex sets (`12-spectra.tex:114, 153–155`). -/

public section

open Matrix Set Filter Topology

namespace MatrixChaos.Spectra

variable {d : ℕ}

private theorem isCompact_convex_dotProduct_le (c : ℝ) :
    IsCompact {θ : Fin d → ℝ | θ ⬝ᵥ θ ≤ c} ∧ Convex ℝ {θ : Fin d → ℝ | θ ⬝ᵥ θ ≤ c} := by
  rcases lt_or_ge c 0 with hc | hc
  · have h : {θ : Fin d → ℝ | θ ⬝ᵥ θ ≤ c} = ∅ := by
      refine eq_empty_of_forall_notMem fun θ (hθ : θ ⬝ᵥ θ ≤ c) => ?_
      have h0 : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      linarith
    rw [h]
    exact ⟨isCompact_empty, convex_empty⟩
  have h : {θ : Fin d → ℝ | θ ⬝ᵥ θ ≤ c} = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt c) := by
    ext θ
    have hn : ‖WithLp.toLp 2 θ‖ ^ 2 = θ ⬝ᵥ θ := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => pow_two _
    have hiff : θ ⬝ᵥ θ ≤ c ↔ WithLp.toLp 2 θ ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt c) := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) hc, hn]
    refine ⟨fun hθ => ⟨_, hiff.1 hθ, rfl⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact hiff.2 hx
  rw [h]
  exact ⟨(isCompact_closedBall _ _).image (PiLp.continuous_ofLp 2 _),
    (convex_closedBall _ _).linear_image (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap⟩

private theorem exists_nat_rate_le {x D : ℝ} (hx : x < D) : ∃ n : ℕ, x ≤ D - 1 / ((n : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
  exact ⟨n, by linarith⟩

/-- The trace tilt domain is a countable union of compact convex sets on which the rate stays
below `d`. -/
theorem exists_exhaustion_traceTiltDomain (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) :
    ∃ K : ℕ → Set (Fin d → ℝ), (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧
      K n ⊆ traceTiltDomain d hd v hv ∧ ∀ θ ∈ K n, ∃ hθ : θ ∈ sumZero d,
        qrRate d hd v hv (tiltPoint d hd v θ hθ) ≤ d - 1 / ((n : ℝ) + 1)) ∧
      traceTiltDomain d hd v hv ⊆ ⋃ n, K n := by
  have hk := spectraK_pos hd hv
  let z (θ : Fin d → ℝ) := qrDrift d hd v + spectraK d hd v • θ
  let c (n : ℕ) : ℝ := 2 * (d - 1 / ((n : ℝ) + 1)) / spectraK d hd v
  have hrate (n : ℕ) (θ : Fin d → ℝ) (hθ : θ ∈ sumZero d) :
      qrRate d hd v hv (tiltPoint d hd v θ hθ) ≤ d - 1 / ((n : ℝ) + 1) ↔ θ ⬝ᵥ θ ≤ c n := by
    rw [tiltRate_eq hv hd θ hθ, le_div_iff₀ hk, div_le_iff₀ zero_lt_two]
    constructor <;> intro h <;> linarith
  have hsc : IsClosed {θ : Fin d → ℝ | θ ∈ sumZero d} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hsv : Convex ℝ {θ : Fin d → ℝ | θ ∈ sumZero d} := by
    intro x (hx : ∑ i, x i = 0) y (hy : ∑ i, y i = 0) a b _ _ _
    change ∑ i, (a * x i + b * y i) = 0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
    ring
  have hzc : Continuous z := continuous_const.add (continuous_const_smul _)
  have hzv : Convex ℝ (z ⁻¹' qrCone d) := by
    intro x hx y hy a b ha hb hab
    have h := convex_qrCone d hx hy ha hb hab
    change z (a • x + b • y) ∈ qrCone d
    convert h using 1
    ext i
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(qrDrift d hd v i)) * hab
  refine ⟨fun n => ({θ | θ ∈ sumZero d} ∩ z ⁻¹' qrCone d) ∩ {θ | θ ⬝ᵥ θ ≤ c n}, fun n =>
    ⟨(isCompact_convex_dotProduct_le _).1.inter_left (hsc.inter ((isClosed_qrCone d).preimage hzc)),
      (hsv.inter hzv).inter (isCompact_convex_dotProduct_le _).2, ?_, ?_⟩, ?_⟩
  · rintro θ ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨h₁, h₂, ((hrate n θ h₁).2 h₃).trans_lt (sub_lt_self _ (by positivity))⟩
  · rintro θ ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨h₁, (hrate n θ h₁).2 h₃⟩
  · rintro θ ⟨h₁, h₂, h₃⟩
    obtain ⟨n, hn⟩ := exists_nat_rate_le h₃
    exact mem_iUnion.2 ⟨n, ⟨h₁, h₂⟩, (hrate n θ h₁).1 hn⟩

/-- The tilt domain of one direction is a countable union of compact segments on which the rate
stays below `d`. -/
theorem exists_exhaustion_dirTiltDomain [NeZero d] (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) :
    ∃ K : ℕ → Set (Fin d → ℝ), (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧
      K n ⊆ dirTiltDomain d hd v hv ∧ ∀ θ ∈ K n, ∃ hθ : θ ∈ sumZero d,
        qrRate d hd v hv (tiltPoint d hd v θ hθ) ≤ d - 1 / ((n : ℝ) + 1)) ∧
      dirTiltDomain d hd v hv ⊆ ⋃ n, K n := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let q₀ := -(1 + 1 / spectraK d hd v) / 2
  let c (n : ℕ) : ℝ := 2 * (d - 1 / ((n : ℝ) + 1)) / v
  have hc (n : ℕ) : 0 ≤ c n := by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact div_nonneg (by linarith) hv.le
  have hsq (n : ℕ) (q : ℝ) : v / 2 * q ^ 2 ≤ d - 1 / ((n : ℝ) + 1) ↔ q ^ 2 ≤ c n := by
    rw [le_div_iff₀ hv]
    constructor <;> intro h <;> linarith
  let L : ℝ →ₗ[ℝ] (Fin d → ℝ) := LinearMap.toSpanSingleton ℝ _ (thetaE d)
  let J (n : ℕ) := Icc (max q₀ (-Real.sqrt (c n))) (Real.sqrt (c n))
  have hJ (n : ℕ) (q : ℝ) : q ∈ J n ↔ q₀ ≤ q ∧ v / 2 * q ^ 2 ≤ d - 1 / ((n : ℝ) + 1) := by
    rw [hsq, ← Real.sqrt_le_sqrt_iff (hc n), Real.sqrt_sq_eq_abs, abs_le]
    simp only [J, mem_Icc, max_le_iff, and_assoc]
  refine ⟨fun n => L '' J n, fun n => ⟨isCompact_Icc.image L.continuous_of_finiteDimensional,
    (convex_Icc _ _).linear_image L, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h₁, h₂⟩ := (hJ n q).1 hq
    exact ⟨smul_thetaE_mem_sumZero q, q, h₁, h₂.trans_lt (sub_lt_self _ (by positivity)), rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨smul_thetaE_mem_sumZero q,
      (tiltPoint_thetaE_rate hd hv q).trans_le ((hJ n q).1 hq).2⟩
  · rintro _ ⟨-, q, h₁, h₂, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_rate_le h₂
    exact mem_iUnion.2 ⟨n, q, (hJ n q).2 ⟨h₁, hn⟩, rfl⟩

/-- A rate bound below `d` leaves room for a moment of some order `s ∈ (1, 2]`. -/
theorem exists_momentOrder {c D : ℝ} (hc : 0 < c) (hcD : c < D) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ s * c < D := by
  refine ⟨min 2 ((1 + D / c) / 2), lt_min one_lt_two ?_, min_le_left _ _, ?_⟩
  · have := (one_lt_div hc).2 hcD
    linarith
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le).trans_lt ?_
    rw [div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hc.ne']
    linarith

/-- Countably many closed roots of side at most one: every open cube contains one of them. -/
theorem exists_root_subset_openCube (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ i m : ℕ, closedCube (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) i)
      (1 / ((m : ℝ) + 1)) (by positivity) ⊆ openCube a r hr := by
  let x : Fin d → ℝ := fun i => a i + r / 2
  have ho : IsOpen (WithLp.ofLp ⁻¹' Metric.ball x (r / 8) : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.isOpen_ball.preimage (PiLp.continuous_ofLp 2 _)
  obtain ⟨i, hi⟩ :=
    (TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin d))).exists_mem_open
    ho ⟨WithLp.toLp 2 x, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < r / 8 by positivity)
  refine ⟨i, m, fun y hy => ?_⟩
  set b := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) i
  set s := 1 / ((m : ℝ) + 1)
  have hs : 0 < s := by positivity
  change dist (WithLp.ofLp y) (fun i => b i + s / 2) ≤ s / 2 at hy
  change dist (WithLp.ofLp b) x < r / 8 at hi
  change dist (WithLp.ofLp y) x < r / 2
  have hb : dist (fun i => b i + s / 2) (WithLp.ofLp b) ≤ s / 2 := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have h₁ := dist_triangle (WithLp.ofLp y) (fun i => b i + s / 2) x
  have h₂ := dist_triangle (fun i => b i + s / 2) (WithLp.ofLp b) x
  linarith

end MatrixChaos.Spectra
