module

public import SpontaneousStochasticity.Interfaces.Energyform
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import ScalarMultifractal.Forced.Limit.Path
import ScalarMultifractal.Forced.Limit.Version
import ScalarMultifractal.Forced.Resolvent.Basic
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1
import SpontaneousStochasticity.Energyform.LaplacePairing
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable

/-!
# Measurability in the sample of the viscous resolvents

`sections/14-forced.tex:37` (Lemma 13.1(a), used in the proof of (b)): at fixed `ν > 0`, `λ > 0` and
`f ∈ L²`, the resolvent and its gradient are strongly measurable functions of the regular sample
with values in `L²`. They have jointly measurable versions, and the local dissipation `∫ χ ν|∇θ^ν|²`
is a random variable.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Set
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces
  SpontaneousStochasticity.Interfaces.Energyform
open SpontaneousStochasticity.Energyform
open scoped BoundedContinuousFunction Topology Distributions

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32} {ν : {v : ℝ // 0 < v}} {lam : ℝ}

/-- Measurability of the resolvent if the load is bounded and continuous, from the path formula. -/
private theorem value_of_bounded (hd : 2 ≤ d) (hlam : 0 < lam) (g : Vec d →ᵇ ℝ)
    {f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))} (hg : ⇑g =ᵐ[volume] ⇑f)
    {u : OmegaReg d γ → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hu : ∀ j, isWholeSpaceWeakResolvent hγ j ν lam f (u j)) : StronglyMeasurable fun j ↦
      (u j).1 := by
  obtain ⟨G, hG, hGL⟩ := exists_continuous_pathLaplace ⟨lam, hlam⟩ g
  have hm : Measurable fun q : OmegaReg d γ × Vec d ↦
    G (Viscous.livePathLawFor hd hγ q.1 ν q.2) := by
    let : MeasurableSpace (PathLaw d) := borel _
    have : BorelSpace (PathLaw d) := ⟨rfl⟩
    exact hG.measurable.comp (Viscous.measurable_uncurry_viscousPathLaw hd hγ ν)
  refine stronglyMeasurable_of_dense_inner denseRange_energyform_testL2 ?_
  rintro _ ⟨φ, rfl⟩
  have he (j : OmegaReg d γ) : inner ℝ (u j).1 (energyform_testL2 φ) =
      ∫ x, φ x * G (Viscous.livePathLawFor hd hγ j ν x) := by
    obtain ⟨S, hS⟩ := ((Invariance.dissInvarianceIiStmt_holds.2 d hd γ hγ).1 j ν).exists
    obtain ⟨K, hK⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hγ j ν).1
    rw [viscousResolvent_eq_resolvent hd hlam (hu j) S hS,
      energyform_resolvent_path_pairing _ hK.1 S hS ⟨lam, hlam⟩ g f hg]
    simp only [hGL]
  simp only [he]
  exact ((φ.continuous.measurable.comp measurable_snd).mul
    hm).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of the resolvent for every load in `L²`, by approximation of the load. -/
private theorem value_of_L2 (hd : 2 ≤ d) (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))}
    {u : OmegaReg d γ → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hu : ∀ j, isWholeSpaceWeakResolvent hγ j ν lam f (u j)) : StronglyMeasurable fun j ↦
      (u j).1 := by
  obtain ⟨s, hs, hsf⟩ := mem_closure_iff_seq_limit.1 (denseRange_energyform_testL2 f)
  choose φ hφ using hs
  choose w hw using fun n j ↦ (existsUnique_viscousResolvent hd hγ j ν hlam (s n)).exists
  refine stronglyMeasurable_of_tendsto atTop (f := fun n j ↦ (w n j).1) (fun n ↦ ?_)
    (tendsto_pi_nhds.2 fun j ↦ ?_)
  · obtain ⟨C, hC⟩ := (φ n).continuous.bounded_above_of_compact_support (φ n).hasCompactSupport
    refine value_of_bounded hd hlam (.ofNormedAddCommGroup (φ n) (φ n).continuous C hC)
      (f := s n) ?_ (hw n)
    have h : ⇑(energyform_testL2 (φ n)) =ᵐ[volume.restrict univ] ⇑(φ n) := MemLp.coeFn_toLp _
    rw [hφ n] at h
    have h' : ⇑(s n) =ᵐ[volume] ⇑(φ n) := by simpa only [Measure.restrict_univ] using h
    exact h'.symm
  · have hle (n : ℕ) : ‖(w n j).1 - (u j).1‖ ≤ lam⁻¹ * ‖s n - f‖ := by
      have h := viscousResolvent_norm_le hd hlam (viscousResolvent_sub (hw n j) (hu j))
      rwa [Prod.fst_sub] at h
    have h0 : Tendsto (fun n ↦ lam⁻¹ * ‖s n - f‖) atTop (𝓝 0) := by
      have h := (tendsto_iff_norm_sub_tendsto_zero.1 hsf).const_mul lam⁻¹
      rwa [mul_zero] at h
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hle h0)

/-- The pairing of a weak gradient with a smooth compactly supported field is a pairing of the
function. -/
private theorem exists_gradient_pairing {g : Vec d → EuclideanSpace ℝ (Fin d)}
    (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) g) {v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hvg : ⇑v =ᵐ[volume] g) :
    ∃ h : Fin d → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))),
      ∀ (a : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))))
        (b : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
        HasWeakGradientOn univ (⇑a) (fun x ↦ WithLp.ofLp (b x)) → inner ℝ b v =
          ∑ i, -inner ℝ a (h i) := by
  have hgi (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ g x i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hgs
  have hgic (i : Fin d) : HasCompactSupport fun x ↦ g x i :=
    hgc.comp_left (g := fun y : EuclideanSpace ℝ (Fin d) ↦ y i) rfl
  have hD (i : Fin d) : MemLp (fun x ↦ fderiv ℝ (fun x ↦ g x i) x (basisVec i)) 2
      (volume.restrict (univ : Set (Vec d))) :=
    (((hgi i).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hgic i).fderiv_apply (𝕜 := ℝ) _)
  refine ⟨fun i ↦ (hD i).toLp, fun a b hab ↦ ?_⟩
  have hint (i : Fin d) : Integrable fun x ↦ b x i * g x i := by
    have hb : MemLp (fun x ↦ b x i) 2 volume :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' (Lp.memLp b)
    have hg : MemLp (fun x ↦ g x i) 2 volume :=
      (hgi i).continuous.memLp_of_hasCompactSupport (hgic i)
    exact hb.integrable_mul hg
  have h0 : inner ℝ b v = ∫ x, ∑ i, b x i * g x i := by
    rw [L2.inner_def]
    refine integral_congr_ae (hvg.mono fun x hx ↦ ?_)
    simp only [hx, PiLp.inner_apply, Real.inner_apply]
  rw [h0, integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq : inner ℝ a (hD i).toLp = ∫ x in univ, a x * fderiv ℝ (fun x ↦ g x i) x (basisVec i) := by
    rw [scalarInner_eq_integral]
    exact integral_congr_ae ((hD i).coeFn_toLp.mono fun x hx ↦ congrArg (a x * ·) hx)
  rw [hq, hab i _ (hgi i) (hgic i) (subset_univ _), neg_neg, setIntegral_univ]

/-- At fixed `ν`, `λ` and `f ∈ L²` the viscous resolvent and its gradient are strongly measurable in
the sample. -/
theorem stronglyMeasurable_viscousResolvent (hd : 2 ≤ d) (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))}
    {u : OmegaReg d γ → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hu : ∀ j, isWholeSpaceWeakResolvent hγ j ν lam f (u j)) :
    StronglyMeasurable (fun j ↦ (u j).1) ∧ StronglyMeasurable fun j ↦ (u j).2 := by
  have h1 := value_of_L2 hd hlam hu
  refine ⟨h1, stronglyMeasurable_of_dense_inner (Lp.dense_hasCompactSupport_contDiff
    (F := EuclideanSpace ℝ (Fin d)) (μ := (volume : Measure (Vec d))) (p := 2) (by norm_num)) ?_⟩
  rintro v ⟨g, hvg, hgc, hgs⟩
  obtain ⟨h, hh⟩ := exists_gradient_pairing hgc hgs hvg
  simp only [fun j ↦ hh _ _ (hu j).1]
  exact Finset.measurable_fun_sum _ fun i _ ↦ (h1.inner stronglyMeasurable_const).measurable.neg

/-- At fixed `ν`, `λ` and `f ∈ L²` the viscous resolvent and its gradient have versions that are
jointly measurable in the sample and the point. -/
theorem exists_measurable_viscousResolvent (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v})
    (hlam : 0 < lam) (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) :
    ∃ (w : OmegaReg d γ × Vec d → ℝ) (g : OmegaReg d γ × Vec d → EuclideanSpace ℝ (Fin d)),
      Measurable w ∧ Measurable g ∧ ∀ j u, isWholeSpaceWeakResolvent hγ j ν lam f u →
        (u.1 =ᵐ[volume] fun x ↦ w (j, x)) ∧ u.2 =ᵐ[volume] fun x ↦ g (j, x) := by
  choose u hu huu using fun j ↦ existsUnique_viscousResolvent hd hγ j ν hlam f
  obtain ⟨h1, h2⟩ := stronglyMeasurable_viscousResolvent hd hlam hu
  obtain ⟨w, hw, hwe⟩ := exists_measurable_version h1
  obtain ⟨g, hg, hge⟩ := exists_measurable_version h2
  refine ⟨w, g, hw, hg, fun j v hv ↦ ?_⟩
  rw [huu j v hv]
  exact ⟨by simpa only [Measure.restrict_univ] using hwe j, hge j⟩

/-- **Lemma 13.1(a), measurability.** The viscous resolvent has a jointly measurable version, and
the local dissipation `∫ χ ν|∇θ^ν|²` is a measurable function of the sample. -/
theorem measurable_viscousResolvent_dissipation (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    (∃ w : OmegaReg d γ × Vec d → ℝ, Measurable w ∧
      ∀ j u, isWholeSpaceWeakResolvent hγ j ν lam f u → u.1 =ᵐ[volume] fun x ↦ w (j, x)) ∧
    ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∃ D : OmegaReg d γ → ℝ, Measurable D ∧ ∀ j u, isWholeSpaceWeakResolvent hγ j ν lam f u →
        D j = ∫ x, χ x * (ν.1 * ‖u.2 x‖ ^ 2) := by
  obtain ⟨w, g, hw, hg, h⟩ := exists_measurable_viscousResolvent hd hγ ν hlam f
  refine ⟨⟨w, hw, fun j u hu ↦ (h j u hu).1⟩, fun χ hχ _ ↦
    ⟨fun j ↦ ∫ x, χ x * (ν.1 * ‖g (j, x)‖ ^ 2), ?_, fun j u hu ↦ ?_⟩⟩
  · exact ((hχ.continuous.measurable.comp measurable_snd).mul
      ((hg.norm.pow_const 2).const_mul ν.1)).stronglyMeasurable.integral_prod_right'.measurable
  · refine integral_congr_ae ((h j u hu).2.mono fun x hx ↦ ?_)
    simp only [hx]

end ScalarMultifractal.Forced
