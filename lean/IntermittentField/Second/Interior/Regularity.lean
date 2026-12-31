module

public import IntermittentField.Frozen.Defs.shellResponseC1
import IntermittentField.Second.C1.Basic
import IntermittentField.Second.Green.Main
import IntermittentField.Second.Green.Interior
import IntermittentField.Second.Green.Weak
import IntermittentField.Second.Frac.Energy
import IntermittentField.Second.H10.Weak
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Interior `C²` regularity and the classical weak equation of the shell responses

`sections/10-second.tex:69, 89`. Let `J` be a `C²` matrix field, `e` a vector and
`g = shellResponseC1 (J e)`, so that `-Δg = f` in `D` with `f = ∇·(J e) ∈ C¹`. Differentiating the
equation, `∂_a g` is a weak solution of `-Δ(∂_a g) = ∂_a f` whose weak gradient is the `a`-th row of
the `L²` Hessian of Lemma 13.2(i) (`sogreen_bound`). The interior `C¹` theorem of the odd-reflection
argument (`sgint_c1`) then gives `∂_a g ∈ C¹`, so `g ∈ C²(D)`. This replaces the paper's appeal to
`H³_loc` ([GT, Theorem 8.10]).
-/

public section

open MeasureTheory Homogenization Filter Topology Set Metric
open AnomalousScaling Matrix SpontaneousStochasticity
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ} [NeZero d] {J : Vec d → Mat d}

/-- The datum `J e` and its divergence `f = ∇·(J e)`: regularity, and the weak equation
`∫_D ∇g · ∇ψ = ∫_D f ψ` against `ψ ∈ C_c^∞(D)`. -/
private theorem srint_data (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    ContDiffOn ℝ 1 (fun x ↦ J x *ᵥ e) (closure (cube (0 : Vec d) 0)) ∧
      ContDiff ℝ 1 (fun x ↦ ∑ l, fderiv ℝ (fun y ↦ (J y *ᵥ e) l) x (Pi.single l 1)) ∧
      (∀ x, ∑ i, fderiv ℝ (fun y ↦ J y *ᵥ e) x (basisVec i) i =
        ∑ l, fderiv ℝ (fun y ↦ (J y *ᵥ e) l) x (Pi.single l 1)) ∧
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ cube (0 : Vec d) 0 →
        ∫ x in cube (0 : Vec d) 0,
            ∑ l, fderiv ℝ (shellResponseC1 fun y ↦ J y *ᵥ e) x (basisVec l) *
              fderiv ℝ ψ x (basisVec l) =
          ∫ x in cube (0 : Vec d) 0,
            (∑ l, fderiv ℝ (fun y ↦ (J y *ᵥ e) l) x (Pi.single l 1)) * ψ x := by
  have hF : ContDiff ℝ 2 (fun x ↦ J x *ᵥ e) := by
    let L : Mat d →ₗ[ℝ] Vec d := (Matrix.mulVecBilin ℝ ℝ).flip e
    exact (LinearMap.toContinuousLinearMap L).contDiff.comp hJ
  have hF1 : ContDiffOn ℝ 1 (fun x ↦ J x *ᵥ e) (closure (cube (0 : Vec d) 0)) :=
    (hF.of_le one_le_two).contDiffOn
  have hdiv (x : Vec d) : ∑ i, fderiv ℝ (fun y ↦ J y *ᵥ e) x (basisVec i) i =
      ∑ l, fderiv ℝ (fun y ↦ (J y *ᵥ e) l) x (Pi.single l 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hasFDerivAt_pi'.1 (hF.differentiable two_ne_zero x).hasFDerivAt i).fderiv]
    rfl
  refine ⟨hF1, ContDiff.sum fun l _ ↦ ((contDiff_pi.1 hF l).fderiv_right (m := 1)
    le_rfl).clm_apply contDiff_const, hdiv, fun ψ hψ hc hs ↦ ?_⟩
  have hDo := (cube_isDomain (0 : Vec d) 0).1
  rw [sofrac_cube_eq] at hF1
  have h := sgweak_form hF1 (H10Function.ofContDiff hDo hψ hc hs)
  simp only [hdiv] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [srone_grad_ae hJ e] with x hx
  rw [← hx]
  rfl

/-- The `L²` weak second derivatives of `g = shellResponseC1 (J e)` in `D`. -/
private theorem srint_weakHessian (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    ∃ H : Fin d → Fin d → Vec d → ℝ,
      (∀ i j, MemLp (H i j) 2 (volume.restrict (cube (0 : Vec d) 0))) ∧
      ∀ i j, HasWeakPartialDerivOn (cube (0 : Vec d) 0) j
        (fun x ↦ fderiv ℝ (shellResponseC1 fun y ↦ J y *ᵥ e) x (basisVec i)) (H i j) := by
  have hF := (srint_data hJ e).1
  have hF' := hF
  rw [sofrac_cube_eq] at hF'
  obtain ⟨⟨M, hM⟩, -⟩ := sgweak_bounds hF'
  rw [← sofrac_cube_eq] at hM
  obtain ⟨C, -, hC⟩ := sogreen_bound d
  obtain ⟨-, H, h1, h2, -⟩ := hC _ hF M hM _ (srone_spec hJ e)
  exact ⟨H, h1, h2⟩

/-- **Interior `C²` regularity** (the step `ψ_i ∈ H³_loc(D)` of `10-second.tex:89`): the shell
response `shellResponseC1 (J e)` of a `C²` matrix field `J` is `C²` in the open cube `D`. -/
theorem srint_contDiffOn (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    ContDiffOn ℝ 2 (shellResponseC1 fun y ↦ J y *ᵥ e) (cube (0 : Vec d) 0) := by
  have hDo := (cube_isDomain (0 : Vec d) 0).1
  obtain ⟨-, hf, -, hweak⟩ := srint_data hJ e
  set f : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ (J y *ᵥ e) l) x (Pi.single l 1) with hfdef
  obtain ⟨H, hH2, hH⟩ := srint_weakHessian hJ e
  set g := shellResponseC1 fun y ↦ J y *ᵥ e with hg
  have hs : IsShellResponseC1 (fun y ↦ J y *ᵥ e) g := srone_spec hJ e
  have hgD : ContDiffOn ℝ 1 g (cube (0 : Vec d) 0) := hs.1.mono subset_closure
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compare_cube_domain (0 : Vec d) 0).2.2.1.lt_top⟩
  have hwc (a : Fin d) : ContinuousOn (fun x ↦ fderiv ℝ g x (basisVec a)) (cube (0 : Vec d) 0) :=
    (hgD.continuousOn_fderiv_of_isOpen hDo le_rfl).clm_apply continuousOn_const
  have hwi (a : Fin d) : IntegrableOn (fun x ↦ fderiv ℝ g x (basisVec a))
      (cube (0 : Vec d) 0) := by
    have hae : (fun x ↦ shellResponseGrad (fun y ↦ J y *ᵥ e) x a)
        =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ fderiv ℝ g x (basisVec a) := by
      filter_upwards [srone_grad_ae hJ e] with x hx
      rw [← hx]
      rfl
    exact ((memLp_pi_iff.1 (sodir_memLp_grad (fun y ↦ J y *ᵥ e)) a).integrable
      one_le_two).congr hae
  have hmain : ∀ x₀ ∈ cube (0 : Vec d) 0, ∃ r > 0, ball x₀ r ⊆ cube (0 : Vec d) 0 ∧
      ∀ a, ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ g x (basisVec a)) (ball x₀ r) := by
    intro x₀ hx₀
    obtain ⟨ε, hε, hεD⟩ := nhds_basis_closedBall.mem_iff.1 (hDo.mem_nhds hx₀)
    have hrD : ball x₀ (ε / 3) ⊆ cube (0 : Vec d) 0 :=
      ((ball_subset_closedBall).trans (closedBall_subset_closedBall (by linarith))).trans hεD
    refine ⟨ε / 3, by positivity, hrD, fun a ↦ ?_⟩
    -- it suffices to find a `C¹` representative of `∂_a g` on the ball
    suffices h : ∃ h : Vec d → ℝ, ContDiffOn ℝ 1 h (ball x₀ (ε / 3)) ∧
        ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball x₀ (ε / 3) →
          h x = fderiv ℝ g x (basisVec a) by
      obtain ⟨h, hh, hae⟩ := h
      refine hh.congr (Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d))) ?_
        isOpen_ball ((hwc a).mono hrD) hh.continuousOn)
      refine (ae_restrict_iff' isOpen_ball.measurableSet).2 ?_
      filter_upwards [hae] with x hx hxb using (hx hxb).symm
    rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)).lt_or_eq with hd | hd
    · -- `d ≥ 2`: interior `C¹` regularity of `-Δ(∂_a g) = ∂_a f`
      have e0 : openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ)) = cube (0 : Vec d) 0 := by
        rw [zpow_zero, sofrac_cube_eq]
      set b : Vec d → ℝ := fun x ↦ fderiv ℝ f x (basisVec a) with hbdef
      have hbc : Continuous b := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hb : MemLp b ∞ (volume.restrict (cube (0 : Vec d) 0)) := by
        have hcpt : IsCompact (closure (cube (0 : Vec d) 0)) := by
          rw [sofrac_cube_eq, sgweak_closure]
          exact isCompact_univ_pi fun _ ↦ isCompact_Icc
        obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hbc.continuousOn
        exact memLp_top_of_bound hbc.aestronglyMeasurable B
          ((ae_restrict_iff' hDo.measurableSet).2
            (Eventually.of_forall fun x hx ↦ hB x (subset_closure hx)))
      have hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ cube (0 : Vec d) 0 →
          ∫ x in cube (0 : Vec d) 0, ∑ k, H a k x * euclideanCoordDeriv k φ x =
            ∫ x in cube (0 : Vec d) 0, b x * φ x := by
        intro φ hφ hc hsub
        have hd1 (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i φ) :=
          contDiff_euclideanCoordDeriv hφ i
        have hc1 (i : Fin d) : HasCompactSupport (euclideanCoordDeriv i φ) :=
          hasCompactSupport_euclideanCoordDeriv hc i
        have hs1 (i : Fin d) : tsupport (euclideanCoordDeriv i φ) ⊆ cube (0 : Vec d) 0 :=
          (tsupport_euclideanCoordDeriv_subset_tsupport i φ).trans hsub
        have hcomm (i j : Fin d) (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
            euclideanCoordDeriv i (euclideanCoordDeriv j ψ) =
              euclideanCoordDeriv j (euclideanCoordDeriv i ψ) := by
          funext x
          have h2 : ContDiffAt ℝ 2 ψ x := (contDiff_infty.1 hψ 2).contDiffAt
          have hd2 : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
            (h2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
          have e (v w : Vec d) : fderiv ℝ (fun y ↦ fderiv ℝ ψ y w) x v =
              fderiv ℝ (fderiv ℝ ψ) x v w := by
            rw [fderiv_clm_apply hd2 (differentiableAt_const w)]
            simp
          change fderiv ℝ (fun y ↦ fderiv ℝ ψ y (basisVec j)) x (basisVec i) =
            fderiv ℝ (fun y ↦ fderiv ℝ ψ y (basisVec i)) x (basisVec j)
          rw [e, e]
          exact (h2.isSymmSndFDerivAt (by simp)).eq _ _
        -- integrability of `∂_i g` against a derivative of a test function
        have hint (i : Fin d) (ψ : Vec d → ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
            Integrable (fun x ↦ fderiv ℝ g x (basisVec i) * ψ x)
              (volume.restrict (cube (0 : Vec d) 0)) := by
          obtain ⟨B, hB⟩ := hψ.bounded_above_of_compact_support hψc
          exact (hwi i).mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hB)
        have hibp (i : Fin d) (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
            (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ cube (0 : Vec d) 0) :=
          srh10_hasWeakPartialDerivOn hDo hgD i ψ hψ hψc hψs
        -- `∫ H_{ak} ∂_kφ = ∫ g ∂_a∂_k∂_kφ`
        have h1 (k : Fin d) : ∫ x in cube (0 : Vec d) 0, H a k x * euclideanCoordDeriv k φ x =
            ∫ x in cube (0 : Vec d) 0, g x *
              euclideanCoordDeriv a (euclideanCoordDeriv k (euclideanCoordDeriv k φ)) x := by
          have h := hH a k _ (hd1 k) (hc1 k) (hs1 k)
          have h' := hibp a _ (contDiff_euclideanCoordDeriv (hd1 k) k)
            (hasCompactSupport_euclideanCoordDeriv (hc1 k) k)
            ((tsupport_euclideanCoordDeriv_subset_tsupport k _).trans (hs1 k))
          unfold euclideanCoordDeriv at h h' ⊢
          linarith
        -- the equation tested with `∂_aφ`
        have h2 : ∫ x in cube (0 : Vec d) 0, f x * euclideanCoordDeriv a φ x =
            -∑ k, ∫ x in cube (0 : Vec d) 0, g x *
              euclideanCoordDeriv a (euclideanCoordDeriv k (euclideanCoordDeriv k φ)) x := by
          refine (hweak _ (hd1 a) (hc1 a) (hs1 a)).symm.trans ?_
          rw [integral_finsetSum _ fun k _ ↦ ?_, ← Finset.sum_neg_distrib]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h := hibp k _ (contDiff_euclideanCoordDeriv (hd1 a) k)
              (hasCompactSupport_euclideanCoordDeriv (hc1 a) k)
              ((tsupport_euclideanCoordDeriv_subset_tsupport k _).trans (hs1 a))
            have e : euclideanCoordDeriv k (euclideanCoordDeriv k (euclideanCoordDeriv a φ)) =
                euclideanCoordDeriv a (euclideanCoordDeriv k (euclideanCoordDeriv k φ)) := by
              rw [hcomm k a φ hφ, hcomm k a _ (hd1 k)]
            rw [← e]
            unfold euclideanCoordDeriv at h ⊢
            linarith
          · exact hint k _ (contDiff_euclideanCoordDeriv (hd1 a) k).continuous
              (hasCompactSupport_euclideanCoordDeriv (hc1 a) k)
        -- integration by parts for `f`
        have h3 : ∫ x in cube (0 : Vec d) 0, f x * euclideanCoordDeriv a φ x =
            -∫ x in cube (0 : Vec d) 0, b x * φ x :=
          srh10_hasWeakPartialDerivOn hDo hf.contDiffOn a φ hφ hc hsub
        have hHi (k : Fin d) : Integrable (fun x ↦ H a k x * euclideanCoordDeriv k φ x)
            (volume.restrict (cube (0 : Vec d) 0)) := by
          obtain ⟨B, hB⟩ := (hd1 k).continuous.bounded_above_of_compact_support (hc1 k)
          exact ((hH2 a k).integrable one_le_two).mul_bdd (hd1 k).continuous.aestronglyMeasurable
            (Eventually.of_forall hB)
        rw [integral_finsetSum _ fun k _ ↦ hHi k, Finset.sum_congr rfl fun k _ ↦ h1 k]
        linarith
      obtain ⟨h, hh, hae, -⟩ := sgint_c1 (d := d) hd (z := 0) (M := 0) (b := b)
        (w := fun x ↦ fderiv ℝ g x (basisVec a)) (G := H a) (e0 ▸ hb) (e0 ▸ hwi a)
        (fun k ↦ e0 ▸ (hH2 a k).integrable one_le_two)
        (fun φ hφ hc hsub k ↦ by rw [e0] at hsub ⊢; exact hH a k φ hφ hc hsub)
        (fun φ hφ hc hsub ↦ by rw [e0] at hsub ⊢; exact hdiv φ hφ hc hsub)
        (x₀ := x₀) (r := ε / 3) (δ := ε / 3) (by positivity) (by positivity)
        (by rw [e0]; exact (closedBall_subset_closedBall (by linarith)).trans hεD)
      exact ⟨h, hh, hae⟩
    · -- `d = 1`: the equation says that `∂_a g` has the weak derivative `-f`
      have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.2 hd.symm.le
      obtain ⟨h, hh, hae, -⟩ := sgc1_rep (d := d) hDo
        (w := fun x ↦ fderiv ℝ g x (basisVec a)) (g := fun _ x ↦ -f x)
        ((integrable_indicator_iff hDo.measurableSet).2 (hwi a)).locallyIntegrable
        (fun _ ↦ hf.continuous.neg.continuousOn)
        (fun φ hφ hc hsub k ↦ by
          obtain rfl : k = a := Subsingleton.elim _ _
          have h := hweak φ hφ hc hsub
          simp only [hfdef, euclideanCoordDeriv, neg_mul, integral_neg, neg_neg,
            Fintype.sum_subsingleton _ k] at h ⊢
          exact h)
        (x₀ := x₀) (r := ε / 3) (δ := ε / 3) (by positivity) (by positivity)
        ((closedBall_subset_closedBall (by linarith)).trans hεD)
      exact ⟨h, hh, hae⟩
  refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ ↦ ?_
  obtain ⟨r, hr, hrD, hC1⟩ := hmain x₀ hx₀
  refine ⟨ball x₀ r, isOpen_ball, mem_ball_self hr, ?_⟩
  rw [inter_eq_right.2 hrD, show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨(hgD.differentiableOn one_ne_zero).mono hrD, by simp, contDiffOn_clm_apply.2 fun v ↦ ?_⟩
  have hv : v = ∑ k, v k • basisVec k := by
    ext l; simp [basisVec, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_smul]
  exact ContDiffOn.sum fun k _ ↦ (hC1 k).const_smul (v k)

/-- **The weak equation with classical derivatives**: `∫ ∇v_e · ∇φ = ∫ (∇·(J e)) φ` for every `C¹`
function `φ` with compact support in `D`, where `v_e = shellResponseC1 (J e)`. -/
theorem srint_weak (hJ : ContDiff ℝ 2 J) (e : Vec d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ cube (0 : Vec d) 0) :
    ∫ x, ∑ l, fderiv ℝ (shellResponseC1 fun y ↦ J y *ᵥ e) x (Pi.single l 1) *
        fderiv ℝ φ x (Pi.single l 1) =
      ∫ x, (∑ l, fderiv ℝ (fun y ↦ (J y *ᵥ e) l) x (Pi.single l 1)) * φ x := by
  have hDo := (cube_isDomain (0 : Vec d) 0).1
  obtain ⟨-, hf, -, hweak⟩ := srint_data hJ e
  set f : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ (J y *ᵥ e) l) x (Pi.single l 1) with hfdef
  have h2 := srint_contDiffOn hJ e
  set g := shellResponseC1 fun y ↦ J y *ᵥ e with hg
  -- the first and second derivatives of `g` in `D`
  have hw (l : Fin d) : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ g x (basisVec l)) (cube (0 : Vec d) 0) :=
    (h2.fderiv_of_isOpen hDo (m := 1) le_rfl).clm_apply contDiffOn_const
  set Δ : Vec d → ℝ := fun x ↦
    ∑ l, fderiv ℝ (fun y ↦ fderiv ℝ g y (basisVec l)) x (basisVec l) with hΔ
  have hΔc : ContinuousOn Δ (cube (0 : Vec d) 0) :=
    continuousOn_finsetSum _ fun l _ ↦
      ((hw l).continuousOn_fderiv_of_isOpen hDo le_rfl).clm_apply continuousOn_const
  have hibp (ψ : Vec d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
      (hψs : tsupport ψ ⊆ cube (0 : Vec d) 0) :
      ∫ x, ∑ l, fderiv ℝ g x (basisVec l) * fderiv ℝ ψ x (basisVec l) = -∫ x, Δ x * ψ x := by
    have hψd (l : Fin d) : Integrable (fun x ↦ fderiv ℝ g x (basisVec l) *
        fderiv ℝ ψ x (basisVec l)) :=
      srh10_integrable_mul hDo (hw l).continuousOn
        ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        (hψc.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans hψs)
    have hΔψ (l : Fin d) : Integrable (fun x ↦
        fderiv ℝ (fun y ↦ fderiv ℝ g y (basisVec l)) x (basisVec l) * ψ x) :=
      srh10_integrable_mul hDo (((hw l).continuousOn_fderiv_of_isOpen hDo le_rfl).clm_apply continuousOn_const)
        hψ.continuous hψc hψs
    rw [integral_finsetSum _ fun l _ ↦ hψd l]
    simp only [hΔ, Finset.sum_mul]
    rw [integral_finsetSum _ fun l _ ↦ hΔψ l, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hΔψ l) (hψd l) (srh10_integrable_mul hDo (hw l).continuousOn hψ.continuous hψc hψs)
      (fun x hx ↦ ((hw l).contDiffAt (hDo.mem_nhds (hψs hx))).differentiableAt one_ne_zero)
      (fun x _ ↦ hψ.differentiable one_ne_zero x)
  -- the pointwise equation `-Δg = f` in `D`
  have hpt : EqOn (fun x ↦ -Δ x) f (cube (0 : Vec d) 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d))) ?_ hDo hΔc.neg
      hf.continuous.continuousOn
    have h0 : ∀ᵐ x, x ∈ cube (0 : Vec d) 0 → -Δ x - f x = 0 := by
      refine hDo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hΔc.neg.sub hf.continuous.continuousOn).locallyIntegrableOn hDo.measurableSet)
        fun ψ hψ hψc hψs ↦ ?_
      have e1 : ∫ x, ∑ l, fderiv ℝ g x (basisVec l) * fderiv ℝ ψ x (basisVec l) =
          ∫ x, f x * ψ x := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube (0 : Vec d) 0)
            fun x hx ↦ Finset.sum_eq_zero fun l _ ↦ by
              rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hψs h), _root_.zero_apply, mul_zero],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube (0 : Vec d) 0)
            (f := fun x ↦ f x * ψ x) fun x hx ↦ by
              rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h), mul_zero]]
        exact hweak ψ hψ hψc hψs
      have e2 := hibp ψ (hψ.of_le (by exact_mod_cast le_top)) hψc hψs
      have i1 : Integrable (fun x ↦ Δ x * ψ x) := srh10_integrable_mul hDo hΔc hψ.continuous hψc hψs
      have i2 : Integrable (fun x ↦ f x * ψ x) :=
        srh10_integrable_mul hDo hf.continuous.continuousOn hψ.continuous hψc hψs
      have i3 : Integrable (fun x ↦ -(Δ x * ψ x)) := i1.neg
      have e3 : (fun x ↦ ψ x • (-Δ x - f x)) = fun x ↦ -(Δ x * ψ x) - f x * ψ x := by
        funext x
        rw [smul_eq_mul]
        ring
      rw [e3, integral_sub i3 i2, integral_neg]
      linarith
    refine (ae_restrict_iff' hDo.measurableSet).2 ?_
    filter_upwards [h0] with x hx hxD using sub_eq_zero.1 (hx hxD)
  change ∫ x, ∑ l, fderiv ℝ g x (basisVec l) * fderiv ℝ φ x (basisVec l) = ∫ x, f x * φ x
  rw [hibp φ hφ hφc hφD, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport φ
  · change -(Δ x * φ x) = f x * φ x
    rw [← hpt (hφD hx), neg_mul]
  · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero, neg_zero]

/-- Every second derivative of `v_e = shellResponseC1 (J e)` is in `L²(D)` (Lemma 13.2(i)). -/
theorem srint_hessian_memLp (hJ : ContDiff ℝ 2 J) (e : Vec d) (a l : Fin d) :
    MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (shellResponseC1 fun z ↦ J z *ᵥ e) y
      (Pi.single a 1)) x (Pi.single l 1)) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  have hDo := (cube_isDomain (0 : Vec d) 0).1
  obtain ⟨H, hH2, hH⟩ := srint_weakHessian hJ e
  have h2 := srint_contDiffOn hJ e
  set g := shellResponseC1 fun y ↦ J y *ᵥ e with hg
  have hw : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ g x (basisVec a)) (cube (0 : Vec d) 0) :=
    (h2.fderiv_of_isOpen hDo (m := 1) le_rfl).clm_apply contDiffOn_const
  refine (hH2 a l).ae_eq (HasWeakPartialDerivOn.ae_eq hDo
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hH2 a l).locallyIntegrable one_le_two))
    (((hw.continuousOn_fderiv_of_isOpen hDo le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn hDo.measurableSet)
    (hH a l) (srh10_hasWeakPartialDerivOn hDo hw l))

end

end IntermittentField
