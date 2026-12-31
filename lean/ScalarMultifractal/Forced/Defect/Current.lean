module

public import SpontaneousStochasticity.Frozen.Defs.CurrentWithDivergence
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Cellprob.Factors
import ScalarMultifractal.Forced.Defect.Cost
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.Bounds
import ScalarMultifractal.Forced.Resolvent.Local
import SpontaneousStochasticity.Cellpair.NegativeGradient
import SpontaneousStochasticity.Coverage.Stationary.LocalCurrent
import SpontaneousStochasticity.Domain.ViscousEnergy
import SpontaneousStochasticity.Twoform.Flux

/-!
# The physical current of the viscous resolvent on a cube, and the negative norm of its gradient

`sections/14-forced.tex:47-51` (proof of Lemma 13.1(b)). On a bounded convex open set the viscous
resolvent has the current `𝐣 = (ν Id + k̂)∇u`, with `-∇·𝐣 = f - λu`. With the bound of the cost
factor this gives `‖1_Q ∇u‖_{H^{-θ}} ≤ C ‖f‖`, uniformly in `ν > 0`, for `θ > 5γ/8`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 TopologicalSpace
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
  SpontaneousStochasticity.Cellprob
open scoped ENNReal Distributions

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ}
  {ν : {v : ℝ // 0 < v}} {lam : ℝ}
  {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
  {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}

/-- The `L²` norm of the gradient of an `H¹(ℝ^d)` function whose gradient is the class `D`. -/
theorem norm_gradToHilbertVectorL2_eq {w : H1Function (Set.univ : Set (Vec d))}
    {D : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (h : w.grad = fun x ↦ WithLp.ofLp (D x)) :
    ‖w.gradToHilbertVectorL2‖ = ‖D‖ := by
  have hc := w.coeFn_gradToHilbertVectorL2
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hc, h]
  change (eLpNorm (fun x ↦ D x) 2 (volume.restrict Set.univ)).toReal = _
  rw [Measure.restrict_univ]

/-- The weighted energy, for an `H¹(ℝ^d)` function whose gradient is the class `D` and for `D`. -/
theorem integral_weighted_vecNormSq_grad_eq {w : H1Function (Set.univ : Set (Vec d))}
    {D : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (h : w.grad = fun x ↦ WithLp.ofLp (D x))
    (χ : Vec d → ℝ) (c : ℝ) :
    ∫ x in Set.univ, χ x * c * vecNormSq (w.grad x) = ∫ x, χ x * (c * ‖D x‖ ^ 2) := by
  rw [setIntegral_univ, h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hx : vecNormSq (WithLp.ofLp (D x)) = ‖D x‖ ^ 2 := (HilbertVec.norm_sq_ofVec _).symm
  dsimp only
  rw [hx, mul_assoc]

/-- A function with closed support in a cube `□_M` has compact support. -/
theorem hasCompactSupport_of_tsupport_subset_triadicCube {χ : Vec d → ℝ} {M : ℕ+}
    (hs : tsupport χ ⊆ (triadicCube d M : Set (Vec d))) : HasCompactSupport χ :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ)
    ((Bornology.IsBounded.pi fun _ ↦ Metric.isBounded_Ioo _ _).subset hs)

/-- The current `(ν Id + k̂)∇u` of the viscous resolvent on a bounded convex open set `W`. Its
negative divergence is `f - λu`. -/
theorem exists_current_viscousResolvent (hd : 2 ≤ d) (hlam : 0 < lam)
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) (W : Opens (Vec d))
    (hW : IsOpenBoundedConvexDomain (W : Set (Vec d))) :
    ∃ J : CurrentWithDivergence W,
      (∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.1 x =
        HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x)
          (WithLp.ofLp (u.2 x)))) ∧
      (∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.2 x = f x - lam * u.1 x) ∧ ‖J.1.2‖ ≤
        2 * ‖f‖ := by
  obtain ⟨v, J, -, hvg, hJ, hJn⟩ := Coverage.stationary_local_current hd hlam hu W hW
  have hflux : ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.1 x =
      HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp (u.2 x)))
        := by
    filter_upwards [hJ] with x hx
    rw [hx, hvg, Twoform.twoform_matVecMul_viscous]
    rfl
  refine ⟨J, hflux, ?_, hJn⟩
  have hμ : volume.restrict (W : Set (Vec d)) ≤ volume.restrict (Set.univ : Set (Vec d)) :=
    Measure.restrict_mono (Set.subset_univ _) le_rfl
  have hs : MemLp (fun x ↦ f x - lam * u.1 x) 2 (volume.restrict (W : Set (Vec d))) :=
    ((Lp.memLp f).sub ((Lp.memLp u.1).const_mul lam)).mono_measure hμ
  have h2 := (Lp.memLp J.1.2).sub hs
  refine (ae_restrict_iff' W.isOpen.measurableSet).2
    ((W.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_of_locallyIntegrable_restrict (h2.locallyIntegrable (by norm_num)))
    fun φ hφ hc hsub ↦ ?_).mono fun x hx hxW ↦ sub_eq_zero.1 (hx hxW))
  have hφ2 : MemLp φ 2 (volume.restrict (W : Set (Vec d))) :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have h3 := viscousResolvent_weak_h10 hu hW (H10Function.ofContDiff W.isOpen hφ hc hsub)
  have h4 : (∫ x in (W : Set (Vec d)), J.1.2 x * φ x) =
    ∫ x in (W : Set (Vec d)), (f x - lam * u.1 x) * φ x := by
    refine (J.2 ⟨φ, hφ, hc, hsub⟩).symm.trans (Eq.trans (integral_congr_ae ?_) h3)
    filter_upwards [hflux] with x hx
    rw [hx]
    rfl
  have h5 : ∫ x, φ x • (J.1.2 - fun x ↦ f x - lam * u.1 x : Vec d → ℝ) x =
      ∫ x in (W : Set (Vec d)), (J.1.2 x * φ x - (f x - lam * u.1 x) * φ x) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (W : Set (Vec d))) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h), zero_smul]]
    exact integral_congr_ae (.of_forall fun x ↦ by simp only [Pi.sub_apply, smul_eq_mul]; ring)
  exact h5.trans ((integral_sub ((Lp.memLp J.1.2).integrable_mul hφ2) (hs.integrable_mul hφ2)).trans
    (sub_eq_zero.2 h4))

/-- **The negative norm of the gradient**, `14-forced.tex:51`: if the cost factor of `Q` is at most
`K`, every component of `1_Q ∇u` has `H^{-θ}` norm at most `C ‖f‖`, with `C` independent of the
sample, `ν` and `f`. The discount is `1`. -/
theorem exists_gradient_negativeSobolev_le [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (Q : Homogenization.TriadicCube d) {θ : ℝ} (hθ : 5 * γ / 8 < θ) (hθ' : θ < 1) {K : ℝ≥0∞}
    (hK : K < ⊤) :
    ∃ C : ℝ, ∀ (j : OmegaReg d γ) (ν : {v : ℝ // 0 < v})
      (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      isWholeSpaceWeakResolvent hγ j ν 1 f u → cellCostFactor hγ j Q ν (γ / 4) ≤ K →
      ∀ i, HasSobolevNormLE (-θ) ((openCubeSet Q).indicator fun x ↦ WithLp.ofLp (u.2 x) i)
        (C * ‖f‖) := by
  obtain ⟨B, hB, hcell⟩ := exists_cell_bound_of_cellCostFactor_le (d := d) (γ := γ) hK
  obtain ⟨A, hA, hA'⟩ := Cellpair.exists_cellpair_gradient_negative_sobolev_le Q (a := γ + γ / 4)
    (θ := θ)
    (by linarith only [hγ.1]) (by linarith only [hγ.2]) (by linarith only [hθ]) hθ'
  refine ⟨A * (Real.sqrt B + 2 * B), fun j ν f u hu hc i ↦ ?_⟩
  obtain ⟨w, -, hwg⟩ := exists_h1Function_viscousResolvent hu
  let D := cubeDomain Q
  obtain ⟨J, hJ, -, hJn⟩ := exists_current_viscousResolvent hd one_pos hu ⟨D, D.isOpen⟩ D.isDomain
  have hJ' : ∀ᵐ x ∂volume.restrict (D : Set (Vec d)), J.1.1 x =
      HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (w.grad x)) := by
    rw [hwg]; exact hJ
  have hE :=
    (Domain.domain_physical_current_energy hγ j ν D (Set.subset_univ _) w J hJ' D subset_rfl).2.2
  rw [norm_gradToHilbertVectorL2_eq hwg, hwg] at hE
  have hE2 := (viscousResolvent_bounds hd hγ j ν one_pos f u hu).2.1
  obtain ⟨V, hV⟩ : ∃ V : H1Function (openCubeSet Q), V.grad = fun x ↦ WithLp.ofLp (u.2 x) :=
    ⟨w.restrict D.isOpen (Set.subset_univ _), hwg⟩
  obtain ⟨c, hc1, hc2⟩ := hA' hγ j ν false hB (hcell hγ j Q ν _ hc) V J
  rw [hV] at hc1 hc2
  have hdiv : Real.sqrt (∫ x in openCubeSet Q, J.1.2 x ^ 2) = ‖J.1.2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg J.1.2), ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, ← pow_two]
    rfl
  have hci : c i ≤ A * (Real.sqrt B + 2 * B) * ‖f‖ := by
    calc c i ≤ Real.sqrt (∑ i, c i ^ 2) := Real.le_sqrt_of_sq_le
          (Finset.single_le_sum (f := fun i ↦ c i ^ 2) (fun k _ ↦ sq_nonneg (c k))
            (Finset.mem_univ i))
      _ ≤ _ := hc2
      _ ≤ A * (Real.sqrt B * ‖f‖ + B * (2 * ‖f‖)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_iff.2 ⟨norm_nonneg _, hE.trans ?_⟩) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (hdiv.le.trans hJn) (zero_le_one.trans hB))) hA
          linarith only [hE2, sq_nonneg ‖f‖]
      _ = _ := by ring
  obtain ⟨a, b, ha, hb, hn⟩ := hc1 i
  exact ⟨a, b, ha, hb, hn.trans hci⟩

end ScalarMultifractal.Forced
