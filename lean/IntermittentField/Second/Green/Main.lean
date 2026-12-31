module

public import IntermittentField.Second.Green.Weak
import IntermittentField.Second.Green.Face
import IntermittentField.Second.Frac.Energy
public import IntermittentField.Frozen.Defs.IsShellResponseC1
import IntermittentField.Second.Green.OneDim
import IntermittentField.Second.Green.Split
import IntermittentField.Frozen.IsShellResponseC1_unique
import SpontaneousStochasticity.Cellpair.SharpDirichletHessian
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Transport
import Mathlib.Probability.Moments.Variance

/-! # Lemma 13.2(i): the Dirichlet problem in the cube

`sections/10-second.tex:59-69`. For `F ∈ C¹(D̄)` and `f = ∇·F`, the function `𝓡F` (here `shellResponse F`) has
a representative in `C¹(D̄)` vanishing on `∂D` (`sogreen_c1`), and `‖∇𝓡F‖_{L^∞} + ‖∇²𝓡F‖_{L²} ≤ C ‖∇·F‖_{L^∞}`
(`sogreen_bound`). Both come from the weak solution `z ∈ H¹₀(D)` of `-Δz = f` for bounded `f`
(`sogreen_weak_c1`, `sogreen_weak_h2`). The proof extends `z` oddly across the faces (`Reflect`), so that
`-Δũ = f̃` in `(-3/2, 3/2)^d`.
-/

public section

open MeasureTheory SpontaneousStochasticity Homogenization AnomalousScaling Filter Set Metric
  DivergenceFormProcess.Form
open scoped ENNReal Topology

namespace IntermittentField

variable {d : ℕ} [NeZero d] {F : Vec d → Vec d}

/-- The energy bound `‖∂_k z‖_{L¹(D)} ≤ C ‖f‖_∞` for the weak solution `z ∈ H¹₀(D)` of `-Δz = f`. -/
private theorem sogreen_energy (d : ℕ) [NeZero d] : ∃ P : ℝ, 0 ≤ P ∧ ∀ (f : Vec d → ℝ)
    (z : H10Function (cube (0 : Vec d) 0)),
    (∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ x in cube (0 : Vec d) 0, vecDot (z.grad x) (φ.grad x) =
        ∫ x in cube (0 : Vec d) 0, f x * φ.toFun x) →
    ∀ M : ℝ, 0 ≤ M → (∀ x ∈ openCube (0 : Vec d) 1, |f x| ≤ M) →
    ∀ k, ∫ x in cube (0 : Vec d) 0, |z.grad x k| ≤ P * M := by
  obtain ⟨P, hP, hPoin⟩ := Model.exists_poincare_zeroTraceSobolev
    (cube_isDomain (0 : Vec d) 0).1 (cube_isDomain (0 : Vec d) 0).2.1
  refine ⟨P, hP, fun f z hweak M hM0 hM k => ?_⟩
  have hm : MeasurableSet (cube (0 : Vec d) 0) := by rw [sofrac_cube_eq]; exact sgref_measurableSet _ _
  have hprob : IsProbabilityMeasure (volume.restrict (cube (0 : Vec d) 0)) := ⟨by
    rw [Measure.restrict_apply_univ, ← ENNReal.toReal_eq_one_iff,
      (compare_cube_domain (0 : Vec d) 0).2.2.2, zpow_zero, one_pow]⟩
  -- `(∫ |u|)² ≤ ∫ u²` on the unit cube
  have hCS : ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (cube (0 : Vec d) 0)) →
      (∫ x in cube (0 : Vec d) 0, |u x|) ^ 2 ≤ ∫ x in cube (0 : Vec d) 0, u x ^ 2 := fun u hu => by
    have h := ProbabilityTheory.variance_nonneg (fun x => |u x|)
      (volume.restrict (cube (0 : Vec d) 0))
    have e := ProbabilityTheory.variance_eq_sub (μ := volume.restrict (cube (0 : Vec d) 0))
      (X := fun x => |u x|) hu.abs
    simp only [Pi.pow_apply, sq_abs] at e
    linarith
  set w := ZeroTraceSobolev.ofH10Function z with hw
  have hv : ∫ x in cube (0 : Vec d) 0, z.toFun x ^ 2 = ‖ZeroTraceSobolev.toL2 w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [z.toH1Function.coeFn_toScalarL2] with x hx
    have e : ZeroTraceSobolev.toL2 w x = z.toFun x := hx
    simp [e, sq]
  have hg : ∫ x in cube (0 : Vec d) 0, vecNormSq (z.grad x) =
      ‖ZeroTraceSobolev.gradient w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sodir_inner]
    refine integral_congr_ae ?_
    filter_upwards [sodir_grad_ofH10 z] with x hx
    rw [← hx]; rfl
  set N := ‖ZeroTraceSobolev.gradient w‖ with hN
  have hz1 : ∫ x in cube (0 : Vec d) 0, |z.toFun x| ≤ P * N := by
    refine le_of_sq_le_sq ((hCS _ z.memL2).trans ?_) (by positivity)
    rw [hv]
    exact pow_le_pow_left₀ (norm_nonneg _) (hPoin w) 2
  have henergy : N ^ 2 ≤ M * (P * N) := by
    have e : N ^ 2 = ∫ x in cube (0 : Vec d) 0, f x * z.toFun x := by
      rw [← hg, ← hweak z]; rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz1 hM0)
    rw [e, ← integral_const_mul]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le
      (((z.memL2.integrable (by norm_num)).abs).const_mul M)
      ((ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => ?_)))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x (sofrac_cube_eq ▸ hx)) (abs_nonneg _)
  have hNb : N ≤ P * M := by
    rcases (norm_nonneg (ZeroTraceSobolev.gradient w)).lt_or_eq with h | h
    · exact le_of_mul_le_mul_right (by linear_combination henergy) (hN ▸ h)
    · rw [hN, ← h]; positivity
  have hk : MemLp (fun x => z.grad x k) 2 (volume.restrict (cube (0 : Vec d) 0)) := z.gradMemL2 k
  have hgz : MemLp z.grad 2 (volume.restrict (cube (0 : Vec d) 0)) := memLp_pi_iff.2 z.gradMemL2
  refine le_trans (le_of_sq_le_sq ((hCS _ hk).trans ?_) (norm_nonneg _)) hNb
  rw [← hg]
  refine integral_mono hk.integrable_sq (sodir_integrable_vecDot hgz hgz) fun x => ?_
  simp only [vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun i => z.grad x i * z.grad x i)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ k)

/-- **The `C¹(D̄)` representative of the solution of the Dirichlet problem, with its gradient bound.** For a
bounded measurable `f` on `D` and the weak solution `z ∈ H¹₀(D)` of `-Δz = f`. -/
theorem sogreen_weak_c1 (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ,
    AEStronglyMeasurable f (volume.restrict (openCube (0 : Vec d) 1)) → ∀ M : ℝ,
    (∀ x ∈ openCube (0 : Vec d) 1, |f x| ≤ M) → ∀ z : H10Function (cube (0 : Vec d) 0),
    (∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ x in cube (0 : Vec d) 0, vecDot (z.grad x) (φ.grad x) =
        ∫ x in cube (0 : Vec d) 0, f x * φ.toFun x) →
    ∃ g : Vec d → ℝ, ContDiffOn ℝ 1 g (closure (openCube (0 : Vec d) 1)) ∧
      g =ᵐ[volume.restrict (openCube (0 : Vec d) 1)] z.toFun ∧
      (∀ x ∉ openCube (0 : Vec d) 1, g x = 0) ∧
      (∀ x ∈ openCube (0 : Vec d) 1, ‖fderiv ℝ g x‖ ≤ C * M) ∧
      ∀ k, (fun x => fderiv ℝ g x (basisVec k)) =ᵐ[volume.restrict (openCube (0 : Vec d) 1)]
        fun x => z.grad x k := by
  obtain ⟨Cw, hCw0, hCw⟩ := sgweyl_bound d (eps := 1 / 8) (by norm_num)
  obtain ⟨P, hP, hPb⟩ := sogreen_energy d
  set A : ℝ := Cw * ((3 : ℝ) ^ d * (P + 3 * (d + 1))) + 3 * (d + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨d * A, by positivity, fun f hfm M hM z hweak => ?_⟩
  set D := openCube (0 : Vec d) 1 with hD
  set Q := openCube (0 : Vec d) 3 with hQ
  have hDo : IsOpen D := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hQo : IsOpen Q := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hDm : MeasurableSet D := hDo.measurableSet
  have hDc : cube (0 : Vec d) 0 = D := sofrac_cube_eq
  have hmemD : ∀ x : Vec d, x ∈ D ↔ ∀ i, |x i| < 1 / 2 := fun x => by
    simp only [hD, openCube, mem_univ_pi, mem_Ioo, Pi.zero_apply, zero_sub, zero_add, abs_lt]
  have hD1 : D ⊆ ball (0 : Vec d) 1 := fun x hx => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun i => ((hmemD x).1 hx i).trans (by norm_num)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ((hmemD 0).2 fun _ => by norm_num))
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ, ← hDc]; exact (compare_cube_domain (0 : Vec d) 0).2.2.1.lt_top⟩
  have hfi : IntegrableOn f D := Integrable.of_bound hfm M ((ae_restrict_iff' hDm).2 (Eventually.of_forall hM))
  have hzi : IntegrableOn z.toFun D := (hDc ▸ z.memL2 : MemLp z.toFun 2 (volume.restrict D)).integrable
    (by norm_num)
  have hgi : ∀ k, IntegrableOn (fun x => z.grad x k) D := fun k =>
    (hDc ▸ z.gradMemL2 k : MemLp (fun x => z.grad x k) 2 (volume.restrict D)).integrable
      (by norm_num)
  -- the odd extensions
  set w : Vec d → ℝ := sgref_ext sgref_sign z.toFun with hw
  set G : Fin d → Vec d → ℝ := fun k =>
    sgref_ext (fun α => sgref_sign α * sgref_sg (α k)) (fun x => z.grad x k) with hG
  set b : Vec d → ℝ := sgref_ext sgref_sign f with hb
  have hwi : IntegrableOn w Q := (sgref_integrable _ hzi).integrableOn
  have hGi : ∀ k, IntegrableOn (G k) Q := fun k => (sgref_integrable _ (hgi k)).integrableOn
  have hbB : ∀ x, ‖b x‖ ≤ M := fun x => by
    by_cases h : ∃ α : Fin d → Fin 3, x ∈ sgref_cell α
    · obtain ⟨α, hα⟩ := h
      rw [hb, sgref_ext_of_mem_cell _ _ hα, norm_mul, Real.norm_eq_abs (sgref_sign α),
        sgref_abs_sign, one_mul]
      refine hM _ ((sgref_map_mem_cell α _).1 ?_)
      rwa [sgref_map_involutive α x]
    · have h0 : b x = 0 := Finset.sum_eq_zero fun α _ =>
        indicator_of_notMem (fun hα => h ⟨α, hα⟩) _
      rw [h0, norm_zero]; exact hM0
  have hbm : MemLp b ∞ (volume.restrict Q) := memLp_top_of_bound
    (sgref_integrable _ hfi).aestronglyMeasurable.restrict M (Eventually.of_forall hbB)
  have hGrad : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      ∀ k, ∫ x in Q, w x * euclideanCoordDeriv k φ x = -∫ x in Q, G k x * φ x := by
    intro φ hφ hc _ k
    obtain ⟨hΨs, hΨc, hΨd⟩ := sgref_fold hφ hc (fun α => sgref_sign α * sgref_sg (α k))
    have hΨd' : ∀ y, ∑ α : Fin d → Fin 3, sgref_sign α * sgref_sg (α k) * sgref_sg (α k) *
        fderiv ℝ φ (sgref_map α y) (basisVec k) =
          ∑ α : Fin d → Fin 3, sgref_sign α * fderiv ℝ φ (sgref_map α y) (basisVec k) := fun y =>
      Finset.sum_congr rfl fun α _ => by
        rw [mul_assoc (sgref_sign α), sgref_sg_mul_self, mul_one]
    have hdφ : Continuous (euclideanCoordDeriv k φ) := (contDiff_euclideanCoordDeriv hφ k).continuous
    rw [sgref_integral_mul _ hzi hdφ (hasCompactSupport_euclideanCoordDeriv hc k),
      sgref_integral_mul _ (hgi k) hφ.continuous hc]
    have h := sgweak_parts z hΨs hΨc k
    simp only [hΨd, hΨd'] at h
    rw [show openCube (0 : Vec d) 1 = cube (0 : Vec d) 0 from sofrac_cube_eq.symm]
    exact h
  have hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      ∫ x in Q, ∑ k, G k x * euclideanCoordDeriv k φ x = ∫ x in Q, b x * φ x := by
    intro φ hφ hc hs
    obtain ⟨hΦs, hΦc, hΦd⟩ := sgref_fold hφ hc sgref_sign
    have hdφ : ∀ k, Continuous (euclideanCoordDeriv k φ) := fun k =>
      (contDiff_euclideanCoordDeriv hφ k).continuous
    have hdφc : ∀ k, HasCompactSupport (euclideanCoordDeriv k φ) := fun k =>
      hasCompactSupport_euclideanCoordDeriv hc k
    have hI : ∀ k, IntegrableOn (fun x => G k x * euclideanCoordDeriv k φ x) Q := fun k => by
      obtain ⟨B, hB⟩ := (hdφ k).bounded_above_of_compact_support (hdφc k)
      exact (hGi k).mul_bdd (hdφ k).aestronglyMeasurable (Eventually.of_forall hB)
    have hv := sgweak_vanishing_of_weak (hDc ▸ hfi) z hweak hΦs hΦc fun y hy hyD => sgref_face_sum hs hy hyD
    have hv' : ∑ k, ∫ x in D, z.grad x k * fderiv ℝ
        (fun y => ∑ α : Fin d → Fin 3, sgref_sign α * φ (sgref_map α y)) x (basisVec k) =
          ∫ x in D, f x * ∑ α : Fin d → Fin 3, sgref_sign α * φ (sgref_map α x) := by
      simpa only [← hDc] using hv
    rw [integral_finsetSum _ fun k _ => hI k, sgref_integral_mul _ hfi hφ.continuous hc]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hv'
    rw [sgref_integral_mul _ (hgi k) (hdφ k) (hdφc k)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hΦd]
    rfl
  obtain ⟨F', hF'c, hF'b, hharm⟩ := sgfield_exists d hbm (Eventually.of_forall hbB) hM0 hGi hGrad hdiv
  have hF'i : ∀ k, IntegrableOn (F' k) Q := fun k => by
    refine ((hF'c k).integrableOn_compact ?_).mono_set subset_closure
    rw [openCube, closure_pi_set]
    exact isCompact_univ_pi fun _ => by
      rw [closure_Ioo (by norm_num)]; exact isCompact_Icc
  have hball : ∀ x₀ : Vec d, ∀ r : ℝ, (∀ i, |x₀ i| + r < 3 / 2) → 0 ≤ r → closedBall x₀ r ⊆ Q := by
    intro x₀ r h hr y hy
    refine mem_univ_pi.2 fun i => ?_
    have h' : |y i - x₀ i| ≤ r := by
      rw [← Real.norm_eq_abs, ← Pi.sub_apply]
      exact (norm_le_pi_norm (y - x₀) i).trans (mem_closedBall_iff_norm.1 hy)
    have := abs_le.1 h'
    simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo]
    constructor <;> linarith [h i, neg_abs_le (x₀ i), le_abs_self (x₀ i)]
  obtain ⟨h, hh1, hhw, hhG⟩ := sgint_c1_of_field hQo hwi hGi hF'i
    (fun k => (hF'c k).mono subset_closure) hGrad hharm (x₀ := 0) (r := 1) (δ := 1 / 8)
    one_pos (by norm_num) (hball 0 _ (fun _ => by norm_num) (by norm_num))
  have hwD : ∀ x ∈ D, w x = z.toFun x := fun x hx => by
    have := sgref_ext_apply sgref_sign z.toFun (fun _ => 1) (hD ▸ hx)
    rwa [sgref_map_one, id, sgref_sign_one, one_mul] at this
  have hhu : h =ᵐ[volume.restrict D] z.toFun := by
    filter_upwards [ae_restrict_of_ae hhw, ae_restrict_mem hDm] with x hx hxD
    rw [hx (hD1 hxD), hwD x hxD]
  have hh0 : ∀ y ∈ closure D, y ∉ D → h y = 0 := fun y hy hyD =>
    sgref_face_zero hh1.continuousOn hhw hy hyD
  set g : Vec d → ℝ := D.indicator h with hg
  have hgh : EqOn g h (closure D) := fun x hx => by
    by_cases hxD : x ∈ D
    · exact indicator_of_mem hxD h
    · rw [hg, indicator_of_notMem hxD, hh0 x hx hxD]
  have hclb : closure D ⊆ ball (0 : Vec d) 1 := fun x hx => by
    rw [hD, sgweak_closure] at hx
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun i => lt_of_le_of_lt (abs_le.2 (mem_univ_pi.1 hx i)) (by norm_num)
  have hfg : ∀ x ∈ D, fderiv ℝ g x = fderiv ℝ h x := fun x hx =>
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hDo.mem_nhds hx] with y hy using indicator_of_mem hy h)
  have hgd : ∀ k, (fun x => fderiv ℝ g x (basisVec k)) =ᵐ[volume.restrict D]
      fun x => z.grad x k := fun k => by
    filter_upwards [ae_restrict_of_ae hhG, ae_restrict_mem hDm] with x hx hxD
    have e := hx (hD1 hxD) k
    have eG : G k x = z.grad x k := by
      have := sgref_ext_apply (fun α => sgref_sign α * sgref_sg (α k)) (fun x => z.grad x k)
        (fun _ => 1) (hD ▸ hxD)
      rw [sgref_map_one, id, sgref_sign_one, one_mul] at this
      simpa [hG, sgref_sg] using this
    rw [hfg x hxD]
    change euclideanCoordDeriv k h x = _
    rw [e, eG]
  -- the sup bound, a.e. and then everywhere by continuity
  have hbound : ∀ k, ∀ x ∈ D, |fderiv ℝ h x (basisVec k)| ≤ A * M := by
    intro k
    have hW : IntegrableOn (fun x => G k x + F' k x) Q := (hGi k).add (hF'i k)
    have hI : ∫ x in Q, |G k x + F' k x| ≤ (3 : ℝ) ^ d * (P + 3 * (d + 1)) * M := by
      have h1 : ∫ x in Q, |G k x| = (3 : ℝ) ^ d * ∫ y in D, |z.grad y k| :=
        sgref_integral_abs (fun α => by rw [abs_mul, sgref_abs_sign, sgref_abs_sg, one_mul]) (hgi k)
      have h2 : ∫ y in D, |z.grad y k| ≤ P * M := by
        have h := hPb f z hweak M hM0 hM k
        simpa only [hDc] using h
      have hvol : volume.real Q = (3 : ℝ) ^ d := by
        rw [measureReal_def, hQ, openCube, volume_pi_pi]
        simp only [Pi.zero_apply, zero_sub, zero_add, Real.volume_Ioo, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
        norm_num
      have hQfin : volume Q < ∞ := by
        rw [hQ, openCube, volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ => measure_Ioo_lt_top
      have h3 : ∫ x in Q, |F' k x| ≤ 3 * (d + 1) * M * (3 : ℝ) ^ d := by
        have := norm_setIntegral_le_of_norm_le_const (f := fun x => |F' k x|) hQfin
          (C := 3 * (d + 1) * M) (fun x hx => by
            rw [Real.norm_eq_abs, abs_abs]; exact hF'b k x hx)
        rw [hvol] at this
        exact (Real.le_norm_self _).trans this
      refine (integral_mono hW.abs ((hGi k).abs.add (hF'i k).abs)
        fun x => abs_add_le _ _).trans ?_
      have e : ∫ x in Q, (|G k x| + |F' k x|) = (∫ x in Q, |G k x|) + ∫ x in Q, |F' k x| :=
        integral_add (hGi k).abs (hF'i k).abs
      refine e.le.trans ?_
      rw [h1]
      have h4 := mul_le_mul_of_nonneg_left h2 (pow_nonneg zero_le_three d)
      linarith
    have hae : ∀ᵐ x ∂volume.restrict D, |fderiv ℝ h x (basisVec k)| ≤ A * M := by
      filter_upwards [ae_restrict_of_ae hhG, ae_restrict_mem hDm,
        ae_restrict_of_ae (hCw hQo hW (hharm k))] with x hx hxD hxW
      have hin : x ∈ Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.innerRegion Q (1 / 8) :=
        hball x _ (fun i => by linarith [(hmemD x).1 hxD i]) (by norm_num)
      have e : fderiv ℝ h x (basisVec k) = (G k x + F' k x) - F' k x := by
        rw [add_sub_cancel_right]; exact hx (hD1 hxD) k
      have hxQ : x ∈ Q := hball x 0 (fun i => by linarith [(hmemD x).1 hxD i]) le_rfl
        (mem_closedBall_self le_rfl)
      have h5 := (hxW hin).trans (mul_le_mul_of_nonneg_left hI hCw0)
      rw [e, hA]
      refine (abs_sub _ _).trans ((add_le_add h5 (hF'b k x hxQ)).trans_eq ?_)
      ring
    have hc : ContinuousOn (fun x => |fderiv ℝ h x (basisVec k)|) D :=
      (((hh1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hD1).clm_apply
        continuousOn_const).abs
    have heq : EqOn (fun x => min |fderiv ℝ h x (basisVec k)| (A * M))
        (fun x => |fderiv ℝ h x (basisVec k)|) D :=
      Measure.eqOn_open_of_ae_eq (hae.mono fun x hx => min_eq_left hx) hDo
        (hc.inf continuousOn_const) hc
    exact fun x hx => min_eq_left_iff.1 (heq hx)
  refine ⟨g, (hh1.mono hclb).congr hgh, ?_, fun x hx => indicator_of_notMem hx h,
    fun x hx => ?_, hgd⟩
  · filter_upwards [hhu, ae_restrict_mem hDm] with x hx hxD
    rw [hg, indicator_of_mem hxD, hx]
  rw [hfg x hx]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = ∑ k, v k • basisVec k := by
    ext l; simp [basisVec, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k ∈ Finset.univ, ‖fderiv ℝ h x (v k • basisVec k)‖ ≤ A * M * ‖v‖ := fun k _ => by
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul (hbound k x hx) (norm_le_pi_norm v k) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum this).trans_eq ?_
  simp [mul_assoc]

/-- The Dirichlet `H²` identity on `D`, from SpontaneousStochasticity. -/
private theorem sogreen_hessian {U : Set (Vec d)} (hU : U = openCubeSet (originCube d 0))
    (z : H10Function U) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hweak : ∀ φ : H10Function U,
      ∫ x in U, vecDot (z.grad x) (φ.grad x) = ∫ x in U, f x * φ.toFun x) :
    ∃ H : Fin d → Fin d → Vec d → ℝ, (∀ i j, MemLp (H i j) 2 (volume.restrict U)) ∧
      (∀ i j, HasWeakPartialDerivOn U j (fun x => z.grad x i) (H i j)) ∧
      ∑ i, ∑ j, ∫ x in U, H i j x ^ 2 = ∫ x in U, f x ^ 2 := by
  subst hU
  obtain ⟨H, hH⟩ := Cellpair.exists_cellpair_dirichlet_hessian_sq_eq (originCube d 0) hf z hweak
  exact ⟨H.hess, H.hess_memL2, H.weak_second, hH⟩

/-- **The `H²(D)` bound for the Dirichlet problem.** For `|f| ≤ M` on `D`, the gradient of the weak
solution `z ∈ H¹₀(D)` of `-Δz = f` has weak derivatives in `L²(D)`, with `‖∇²z‖_{L²(D)} ≤ M`. -/
theorem sogreen_weak_h2 {f : Vec d → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (cube (0 : Vec d) 0))) {M : ℝ}
    (hM : ∀ x ∈ cube (0 : Vec d) 0, |f x| ≤ M) (z : H10Function (cube (0 : Vec d) 0))
    (hweak : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ x in cube (0 : Vec d) 0, vecDot (z.grad x) (φ.grad x) =
        ∫ x in cube (0 : Vec d) 0, f x * φ.toFun x) :
    ∃ H : Fin d → Fin d → Vec d → ℝ,
      (∀ i j, MemLp (H i j) 2 (volume.restrict (cube (0 : Vec d) 0))) ∧
      (∀ i j, HasWeakPartialDerivOn (cube (0 : Vec d) 0) j (fun x => z.grad x i) (H i j)) ∧
      ∑ i, ∑ j, ∫ x in cube (0 : Vec d) 0, H i j x ^ 2 ≤ M ^ 2 := by
  have hm : MeasurableSet (cube (0 : Vec d) 0) := by rw [sofrac_cube_eq]; exact sgref_measurableSet _ _
  have hvol : volume (cube (0 : Vec d) 0) ≠ ∞ := (compare_cube_domain (0 : Vec d) 0).2.2.1
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol.lt_top⟩
  obtain ⟨H, hH1, hH2, hH3⟩ := sogreen_hessian (cube_zero_eq 0) z
    (MemLp.of_bound hfm M ((ae_restrict_iff' hm).2 (Eventually.of_forall hM))) hweak
  refine ⟨H, hH1, hH2, ?_⟩
  rw [hH3]
  have := norm_setIntegral_le_of_norm_le_const (f := fun x => f x ^ 2) hvol.lt_top
    (C := M ^ 2) (fun x hx => by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM x hx) 2)
  rw [measureReal_def, (compare_cube_domain (0 : Vec d) 0).2.2.2, zpow_zero, one_pow,
    mul_one] at this
  exact (Real.le_norm_self _).trans this

/-- `𝓡F` is the weak solution in `H¹₀(D)` of `-Δz = ∇·F`. -/
theorem sogreen_response (hF : ContDiffOn ℝ 1 F (closure (openCube (0 : Vec d) 1))) :
    ∃ z : H10Function (cube (0 : Vec d) 0),
      z.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] shellResponse F ∧
      z.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] shellResponseGrad F ∧
      ∀ φ : H10Function (cube (0 : Vec d) 0),
        ∫ x in cube (0 : Vec d) 0, vecDot (z.grad x) (φ.grad x) =
          ∫ x in cube (0 : Vec d) 0, (∑ i, fderiv ℝ F x (basisVec i) i) * φ.toFun x := by
  obtain ⟨z, h1, h2⟩ := sodir_h10 F
  refine ⟨z, h1, h2, fun φ => ?_⟩
  rw [← sgweak_form hF φ]
  refine integral_congr_ae ?_
  filter_upwards [h2] with x hx
  rw [hx]

/-- The `C¹(D̄)` representative of `𝓡F` with its gradient bound. -/
private theorem sogreen_core (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → Vec d,
    ContDiffOn ℝ 1 F (closure (openCube (0 : Vec d) 1)) → ∀ M : ℝ,
    (∀ x ∈ openCube (0 : Vec d) 1, |∑ i, fderiv ℝ F x (basisVec i) i| ≤ M) →
    ∃ g : Vec d → ℝ, ContDiffOn ℝ 1 g (closure (openCube (0 : Vec d) 1)) ∧
      g =ᵐ[volume.restrict (openCube (0 : Vec d) 1)] shellResponse F ∧
      (∀ x ∉ openCube (0 : Vec d) 1, g x = 0) ∧
      (∀ x ∈ openCube (0 : Vec d) 1, ‖fderiv ℝ g x‖ ≤ C * M) ∧
      ∀ k, (fun x => fderiv ℝ g x (basisVec k)) =ᵐ[volume.restrict (openCube (0 : Vec d) 1)]
        fun x => shellResponseGrad F x k := by
  obtain ⟨C, hC0, hC⟩ := sogreen_weak_c1 d
  refine ⟨C, hC0, fun F hF M hM => ?_⟩
  obtain ⟨z, h1, h2, hz⟩ := sogreen_response hF
  have h1' : z.toFun =ᵐ[volume.restrict (openCube (0 : Vec d) 1)] shellResponse F := by
    rw [← sofrac_cube_eq]; exact h1
  have h2' : z.grad =ᵐ[volume.restrict (openCube (0 : Vec d) 1)] shellResponseGrad F := by
    rw [← sofrac_cube_eq]; exact h2
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := hC _ (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ F _)).aestronglyMeasurable M hM z hz
  refine ⟨g, g1, g2.trans h1', g3, g4, fun k => (g5 k).trans ?_⟩
  filter_upwards [h2'] with x hx
  rw [hx]

/-- **Lemma 13.2(i), `C¹` part.** For `F ∈ C¹(D̄)`, `𝓡F` has a representative in `C¹(D̄)` which vanishes
on `∂D` and off `D̄`. -/
theorem sogreen_c1 (hF : ContDiffOn ℝ 1 F (closure (cube (0 : Vec d) 0))) :
    ∃ g : Vec d → ℝ, IsShellResponseC1 F g ∧ ∀ x ∉ cube (0 : Vec d) 0, g x = 0 := by
  rw [sofrac_cube_eq] at hF
  obtain ⟨C, -, hC⟩ := sogreen_core d
  obtain ⟨⟨M, hM⟩, -⟩ := sgweak_bounds hF
  obtain ⟨g, h1, h2, h3, -⟩ := hC F hF M hM
  refine ⟨g, ?_, by rwa [sofrac_cube_eq]⟩
  simp only [IsShellResponseC1, sofrac_cube_eq]
  exact ⟨h1, h2, fun x hx => h3 x fun h => hx (subset_closure h)⟩

/-- **Lemma 13.2(i), the bounds:** `‖∇𝓡F‖_∞ + ‖∇²𝓡F‖_{L²} ≤ C ‖∇·F‖_∞`, with `C` depending only on `d`. -/
theorem sogreen_bound (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → Vec d,
    ContDiffOn ℝ 1 F (closure (cube (0 : Vec d) 0)) → ∀ M : ℝ,
    (∀ x ∈ cube (0 : Vec d) 0, |∑ i, fderiv ℝ F x (basisVec i) i| ≤ M) →
    ∀ g : Vec d → ℝ, IsShellResponseC1 F g →
      (∀ x ∈ cube (0 : Vec d) 0, ‖fderiv ℝ g x‖ ≤ C * M) ∧
      ∃ H : Fin d → Fin d → Vec d → ℝ,
        (∀ i j, MemLp (H i j) 2 (volume.restrict (cube (0 : Vec d) 0))) ∧
        (∀ i j, HasWeakPartialDerivOn (cube (0 : Vec d) 0) j
          (fun x => fderiv ℝ g x (basisVec i)) (H i j)) ∧
        ∑ i, ∑ j, ∫ x in cube (0 : Vec d) 0, H i j x ^ 2 ≤ (C * M) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := sogreen_core d
  refine ⟨C + 1, by positivity, fun F hF M hM g hg => ?_⟩
  have hF' := hF
  rw [sofrac_cube_eq] at hF'
  have hM' : ∀ x ∈ openCube (0 : Vec d) 1, |∑ i, fderiv ℝ F x (basisVec i) i| ≤ M := by
    rwa [← sofrac_cube_eq]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0 (mem_univ_pi.2 fun _ => by norm_num))
  obtain ⟨g', h1, h2, h3, h4, h5⟩ := hC F hF' M hM'
  have hg' : IsShellResponseC1 F g' := by
    simp only [IsShellResponseC1, sofrac_cube_eq]
    exact ⟨h1, h2, fun x hx => h3 x fun h => hx (subset_closure h)⟩
  obtain rfl := hg.unique hg'
  rw [← sofrac_cube_eq] at h4 h5
  have hCM : C * M ≤ (C + 1) * M := by linarith
  refine ⟨fun x hx => (h4 x hx).trans hCM, ?_⟩
  obtain ⟨z, -, hz2, hz⟩ := sogreen_response hF'
  obtain ⟨H, hH1, hH2, hH3⟩ := sogreen_weak_h2 (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ F _)).aestronglyMeasurable hM z hz
  refine ⟨H, hH1, fun i j φ hφ hc hs => ?_, hH3.trans (pow_le_pow_left₀ hM0 (by nlinarith) 2)⟩
  refine Eq.trans (integral_congr_ae ?_) (hH2 i j φ hφ hc hs)
  filter_upwards [h5 i, hz2] with x hx hx'
  rw [hx, hx']

end IntermittentField
