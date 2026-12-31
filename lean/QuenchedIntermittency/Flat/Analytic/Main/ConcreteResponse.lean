module

public import QuenchedIntermittency.Flat.Analytic.Main.Limit
public import QuenchedIntermittency.Flat.Analytic.Main.AffineError
public import QuenchedIntermittency.Flat.Analytic.Step3.Gauge
import QuenchedIntermittency.Flat.Analytic.Main.Identify
import QuenchedIntermittency.Flat.Analytic.Main.Inviscid
import QuenchedIntermittency.Flat.Analytic.Main.Cutoff
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import QuenchedIntermittency.Flat.Analytic.Fredholm.Operators
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Measure.Total

/-! # The common analytic response for the canonical solutions

This is the deterministic assembly in Proposition 9.2(b). The solution
operators and unperturbed profiles are supplied by the regularity estimates.
The affine-error summand of (Z_{L,i}) controls the response at the removed cutoff.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem qiflatD_cutoff_eq {ν : ℝ} {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (L : ℕ) :
    coeffField ν (-(L : ℤ)) ω =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ coeffField ν 0 ω x + (extendCube (-topShellSum L ω).1.1 x : Mat d) := by
  classical
  filter_upwards [ae_restrict_mem (cube_isDomain (0 : Vec d) 0).1.measurableSet] with x hx
  have hc := Metric.ball_subset_closedBall (IntermittentField.ivmeasA_cube_zero ▸ hx)
  rw [← qiflatC_coeffField_sub_topShellSum ν L hω ⟨x, hc⟩]
  change Sub.sub (α := Mat d) (coeffField ν 0 ω x) ((topShellSum L ω).1.1 ⟨x, hc⟩) =
    coeffField ν 0 ω x + (extendCube (-topShellSum L ω).1.1 x : Mat d)
  have he : (extendCube (-topShellSum L ω).1.1 x : Mat d) = -((topShellSum L ω).1.1 ⟨x, hc⟩) := by
    exact (dite_eq_left hc).trans rfl
  rw [he]
  exact sub_eq_add_neg _ _

omit [NeZero d] in
private theorem qiflatD_sample_eq (ν : ℝ) (ω ω' : ℤ → ShellField d) (h : SkewC2 d)
    (hh : ∀ x : qiholder_Dbar d, h.1.1 x = (coeffField 0 0 ω' x - coeffField 0 0 ω x : Mat d)) :
    coeffField ν 0 ω' =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ coeffField ν 0 ω x + (extendCube h.1.1 x : Mat d) := by
  classical
  filter_upwards [ae_restrict_mem (cube_isDomain (0 : Vec d) 0).1.measurableSet] with x hx
  have hc := Metric.ball_subset_closedBall (IntermittentField.ivmeasA_cube_zero ▸ hx)
  rw [ivbridge_coeffField_split ν 0 ω' x, ivbridge_coeffField_split ν 0 ω x]
  have he : (extendCube h.1.1 x : Mat d) = h.1.1 ⟨x, hc⟩ := dite_eq_left hc
  change _ = _ + (extendCube h.1.1 x : Mat d)
  rw [he, hh ⟨x, hc⟩]
  abel

/-- Proposition 9.2(b) given the Step 1 solution operators and the Step 4
convergence of the unperturbed profiles. The common subsequence and analytic
map identify the canonical perturbed problems, agree with other inviscid
profiles on the closed cube, and obey the shell-removal bound. The limit
retains the inverse formula from the same subsequence. -/
theorem qiflatD_exists_concrete_response_with_inverse (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (ω : ℤ → ShellField d) (ν : ℕ → {v : ℝ // 0 < v}) (L : ℕ) (lam varsigma C θ : ℝ),
      Cutoff.LowerTailGood ω → 0 ≤ lam →
      Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) →
      (∀ k, ivpre_R M (ν k) ω ≤ lam) →
      (∀ k, ENNReal.ofReal ((3 : ℝ) ^ (varsigma * (L : ℝ))) *
        (∑ i, qiflatD_affineError (ν k) L ω i) ≤ ENNReal.ofReal lam) →
      0 ≤ C → 1 / 2 < θ →
      let D := cube (0 : Vec d) 0
      let a := fun k ↦ coeffField (ν k).1 0 ω
      let ha := fun k ↦ coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1
      ∀ (R : ℕ → (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d),
        (∀ k g, ∃ v, QIS1Rep (a k) (ha k) C θ g v ∧ ∀ x : qiholder_Dbar d, R k g x = v x) →
        (∀ k g x, |R k g x| ≤ C * ‖g‖) →
        (∀ k g x y, |R k g x - R k g y| ≤ C * ‖g‖ * dist x y ^ θ) →
        ∀ {u : ℕ → Fin d → qiLittleHolder d} {u₀ : Fin d → qiLittleHolder d},
        (∀ k i, (fun x ↦ u k i (qiflatS1_clamp x)) =ᵐ[volume.restrict D]
          ivlim_sol 0 (basisVec i) ω (ν k)) →
        (∀ i, Tendsto (fun k ↦ u k i) atTop (𝓝 (u₀ i))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Φ : SkewC2 d → Fin d → qiLittleHolder d)
          (w : ℕ → SkewC2 d → Fin d → qiLittleHolder d),
          IsRealAnalytic Φ ∧
          (∀ k h, ∃ hb : IsUniformlyElliptic D (fun x ↦ a (φ k) x + (extendCube h.1.1 x : Mat d)),
            ∀ i, (fun x ↦ w k h i (qiflatS1_clamp x)) =ᵐ[volume.restrict D]
              TwoLevel.solutionFun D (cube_isDomain 0 0)
                (fun x ↦ a (φ k) x + (extendCube h.1.1 x : Mat d)) hb (basisVec i) 0) ∧
          (∀ h i, Tendsto (fun k ↦ w k h i) atTop (𝓝 (Φ h i))) ∧
          (∀ (ω' : ℤ → ShellField d) (h : SkewC2 d),
            (∀ x : qiholder_Dbar d, h.1.1 x = (coeffField 0 0 ω' x - coeffField 0 0 ω x : Mat d)) →
            ∀ i {U : Vec d → ℝ}, IsInviscidLimit 0 (basisVec i) ω' U →
              ∀ x : qiholder_Dbar d, Φ h i x = U x) ∧
          (∑ i, eLpNorm (fun x ↦ Φ (-topShellSum L ω) i (qiflatS1_clamp x) - x i) 2
            (volume.restrict D) ≤ ENNReal.ofReal (lam * (3 : ℝ) ^ (-varsigma * (L : ℝ)))) ∧
          ∃ R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d,
            (∀ g, Tendsto (fun k ↦ R (φ k) g) atTop (𝓝 (R₀ g))) ∧
            (∀ h, IsUnit (1 - qiflatA_T R₀ h)) ∧
            ∀ h i, Φ h i = Ring.inverse (1 - qiflatA_T R₀ h) (u₀ i) := by
  obtain ⟨γA, hγA, H⟩ := qiflatC_exists_analytic_response_with_inverse d hd cstar hcstar
  refine ⟨γA, hγA, ?_⟩
  intro γ hγ hsmall M hM ω ν L lam varsigma C θ hω hlam hν hRν hbudget hc hθ D a ha R hrep hsup hhol u u₀ hu ht
  obtain ⟨φ, hφ, Φ, hΦ, hfin, hconv, R₀, hR₀, hunit, hformula⟩ :=
    H γ hγ hsmall M hM ω ν lam C θ hRν hc hθ R hrep hsup hhol ht
  let w k h i := Ring.inverse (1 - qiflatA_T (R (φ k)) h) (u (φ k) i)
  have heq (k) (h : SkewC2 d) (i : Fin d) :
      w k h i - qiflatA_T (R (φ k)) h (w k h i) = u (φ k) i :=
    qiflatB_inverse_sub_apply (hfin k h) _
  have hid (k) (h : SkewC2 d) {b : CoeffField d} (hb : IsUniformlyElliptic D b)
      (hab : b =ᵐ[volume.restrict D] fun x ↦ a (φ k) x + (extendCube h.1.1 x : Mat d))
      (i : Fin d) :
      (fun x ↦ w k h i (qiflatS1_clamp x)) =ᵐ[volume.restrict D]
        TwoLevel.solutionFun D (cube_isDomain 0 0) b hb (basisVec i) 0 :=
    qiflatD_finite_solution hb (hrep (φ k)) h hab _ (heq k h i) (hu (φ k) i)
  refine ⟨φ, hφ, Φ, w, hΦ, ?_, hconv, ?_, ?_, R₀, hR₀, hunit, hformula⟩
  · intro k h
    obtain ⟨H, hH, _⟩ := qiflatS3_exists_unit_skew h
    obtain ⟨_, _, B⟩ := qiflatS3_perturbed_gauge hd
    exact ⟨(B h H hH (a (φ k)) (ha (φ k))).1, hid k h _ Filter.EventuallyEq.rfl⟩
  · intro ω' h hh i U hU
    exact qiflatC_eq_inviscidLimit hU (hν.comp hφ.tendsto_atTop) (hconv h i) fun k ↦
      hid k h (coeffField_isUniformlyElliptic (ν (φ k)).2 0 ω' (cube_isDomain 0 0).2.1)
        (qiflatD_sample_eq (ν (φ k)).1 ω ω' h hh) i
  · apply qiflatC_removal_bound (fun i ↦ hconv (-topShellSum L ω) i)
    intro k
    have hc (i : Fin d) : eLpNorm (fun x ↦ w k (-topShellSum L ω) i (qiflatS1_clamp x) - x i)
        2 (volume.restrict D) = qiflatD_affineError (ν (φ k)) L ω i := by
      rw [qiflatD_affineError_eq]
      exact eLpNorm_congr_ae ((hid k (-topShellSum L ω)
        (coeffField_isUniformlyElliptic (ν (φ k)).2 (-(L : ℤ)) ω (cube_isDomain 0 0).2.1)
        (qiflatD_cutoff_eq hω L) i).mono fun x hx ↦ congrArg (· - x i) hx)
    rw [Finset.sum_congr rfl fun i _ ↦ hc i]
    let r : ℝ := (3 : ℝ) ^ (varsigma * (L : ℝ))
    have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have h : ENNReal.ofReal r⁻¹ * (ENNReal.ofReal r * ∑ i, qiflatD_affineError (ν (φ k)) L ω i)
        ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal lam :=
      mul_le_mul_right (hbudget (φ k)) _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le)] at h
    rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), mul_comm lam]
    exact h

/-- The canonical perturbed problems and their common limit in Proposition 9.2(b). -/
theorem qiflatD_exists_concrete_response_of_regular (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (ω : ℤ → ShellField d) (ν : ℕ → {v : ℝ // 0 < v}) (L : ℕ) (lam varsigma C θ : ℝ),
      Cutoff.LowerTailGood ω → 0 ≤ lam →
      Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) →
      (∀ k, ivpre_R M (ν k) ω ≤ lam) →
      (∀ k, ENNReal.ofReal ((3 : ℝ) ^ (varsigma * (L : ℝ))) *
        (∑ i, qiflatD_affineError (ν k) L ω i) ≤ ENNReal.ofReal lam) →
      0 ≤ C → 1 / 2 < θ →
      let D := cube (0 : Vec d) 0
      let a := fun k ↦ coeffField (ν k).1 0 ω
      let ha := fun k ↦ coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1
      ∀ (R : ℕ → (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d),
        (∀ k g, ∃ v, QIS1Rep (a k) (ha k) C θ g v ∧ ∀ x : qiholder_Dbar d, R k g x = v x) →
        (∀ k g x, |R k g x| ≤ C * ‖g‖) →
        (∀ k g x y, |R k g x - R k g y| ≤ C * ‖g‖ * dist x y ^ θ) →
        ∀ {u : ℕ → Fin d → qiLittleHolder d} {u₀ : Fin d → qiLittleHolder d},
        (∀ k i, (fun x ↦ u k i (qiflatS1_clamp x)) =ᵐ[volume.restrict D]
          ivlim_sol 0 (basisVec i) ω (ν k)) →
        (∀ i, Tendsto (fun k ↦ u k i) atTop (𝓝 (u₀ i))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Φ : SkewC2 d → Fin d → qiLittleHolder d)
          (w : ℕ → SkewC2 d → Fin d → qiLittleHolder d),
          IsRealAnalytic Φ ∧
          (∀ k h, ∃ hb : IsUniformlyElliptic D (fun x ↦ a (φ k) x + (extendCube h.1.1 x : Mat d)),
            ∀ i, (fun x ↦ w k h i (qiflatS1_clamp x)) =ᵐ[volume.restrict D]
              TwoLevel.solutionFun D (cube_isDomain 0 0)
                (fun x ↦ a (φ k) x + (extendCube h.1.1 x : Mat d)) hb (basisVec i) 0) ∧
          (∀ h i, Tendsto (fun k ↦ w k h i) atTop (𝓝 (Φ h i))) ∧
          (∀ (ω' : ℤ → ShellField d) (h : SkewC2 d),
            (∀ x : qiholder_Dbar d, h.1.1 x = (coeffField 0 0 ω' x - coeffField 0 0 ω x : Mat d)) →
            ∀ i {U : Vec d → ℝ}, IsInviscidLimit 0 (basisVec i) ω' U →
              ∀ x : qiholder_Dbar d, Φ h i x = U x) ∧
          ∑ i, eLpNorm (fun x ↦ Φ (-topShellSum L ω) i (qiflatS1_clamp x) - x i) 2
            (volume.restrict D) ≤ ENNReal.ofReal (lam * (3 : ℝ) ^ (-varsigma * (L : ℝ))) := by
  obtain ⟨γA, hγA, H⟩ := qiflatD_exists_concrete_response_with_inverse d hd cstar hcstar
  refine ⟨γA, hγA, ?_⟩
  intro γ hγ hsmall M hM ω ν L lam varsigma C θ hω hlam hν hRν hbudget hc hθ D a ha R hrep hsup hhol u u₀ hu ht
  obtain ⟨φ, hφ, Φ, w, hΦ, hw, hconv, hid, hrem, _⟩ :=
    H γ hγ hsmall M hM ω ν L lam varsigma C θ hω hlam hν hRν hbudget hc hθ R hrep hsup hhol hu ht
  exact ⟨φ, hφ, Φ, w, hΦ, hw, hconv, hid, hrem⟩

end QuenchedIntermittency.Flat
