module

public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Interfaces.Energyform
import LagrangianIntermittency.InviscidRes.Semigroup.Main
import ScalarMultifractal.Forced.Limit.Path
import ScalarMultifractal.Forced.Resolvent.Basic
import SpontaneousStochasticity.Coverage.Stationary.Limit
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1
import SpontaneousStochasticity.Killedgraph.Kernel
import SpontaneousStochasticity.PathModulus.ViscousContinuity

/-!
# The viscous resolvents converge locally uniformly

`sections/14-forced.tex:37, 45`, Lemma 13.1(a): almost surely, for every `λ > 0` and `f ∈ C₀ ∩ L²`,
the resolvents `θ^ν` and `θ` have continuous versions bounded by `λ⁻¹ ‖f‖_∞`, and `θ^ν → θ` locally
uniformly and in `L²` as `ν ↓ 0`. The versions are `x ↦ E^x_ν Θ` and `x ↦ E^x Θ` of `(e.fo.repr)`.
The convergence of the mean gradients on cubes is `tendsto_cubeFaceGrad`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Set MarkovProcess MarkovProcess.Semigroup
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces
  SpontaneousStochasticity.Interfaces.Energyform
open SpontaneousStochasticity.Energyform LagrangianIntermittency LagrangianIntermittency.InviscidRes
open scoped BoundedContinuousFunction Topology

namespace ScalarMultifractal.Forced

/-- **Lemma 13.1(a).** Almost surely, for all `λ > 0` and `f ∈ C₀ ∩ L²`, the inviscid resolvent `θ`
and the viscous resolvents `θ^ν = v ν` have continuous versions bounded by `λ⁻¹ sup |f|`, and
`θ^ν → θ` locally uniformly and in `L²` as `ν ↓ 0`. -/
theorem ae_tendstoLocallyUniformly_viscousResolvent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∃ hω : ω ∈ OmegaReg d γ,
      ∀ (lam : ℝ), 0 < lam → ∀ (f : Vec d → ℝ), Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume,
      ∃ (θ : Vec d → ℝ) (v : ℝ → Vec d → ℝ), Continuous θ ∧
        θ =ᵐ[volume] (inviscidResolvent hd hγ ω ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ) ∧
        (∀ x, |θ x| ≤ lam⁻¹ * ⨆ y, |f y|) ∧
        (∀ ν : {v : ℝ // 0 < v}, Continuous (v ν) ∧ (∀ x, |v ν x| ≤ lam⁻¹ * ⨆ y, |f y|) ∧
          ∀ u, isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) u →
            u.1 =ᵐ[volume] v ν) ∧
        TendstoLocallyUniformly v θ (𝓝[>] 0) ∧
        Tendsto (fun ν ↦ eLpNorm (v ν - θ) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  classical
  obtain ⟨γ0, h0, h1, h⟩ := lrsemi_event d hd cstar hcstar
  refine ⟨γ0, h0, h1, fun γ hγ hle P hP ↦ ?_⟩
  obtain ⟨A, hA, -, hmeas, hP1, hlim⟩ := h γ hγ hle P hP
  filter_upwards [ae_iff.2 ((prob_compl_eq_zero_iff hmeas).2 hP1)] with ω hω
  refine ⟨hA hω, fun lam hlam f hfc hf0 hf ↦ ?_⟩
  let j : OmegaReg d γ := ⟨ω, hA hω⟩
  let L := inviscidDiffusion hd hγ ω
  let Lν := Viscous.livePathLawFor hd hγ j
  let shift : PositiveShift := ⟨lam, hlam⟩
  let F : Vec d →ᵇ ℝ := (⟨⟨f, hfc⟩, hf0⟩ : ZeroAtInftyContinuousMap (Vec d) ℝ).toBCF
  let f2 := MemLp.toLp f (hf.restrict univ)
  have hFf : ⇑F =ᵐ[volume] ⇑f2 := by
    have h : f =ᵐ[volume] ⇑f2 := by
      simpa only [Measure.restrict_univ] using (MemLp.coeFn_toLp (hf.restrict univ)).symm
    exact h
  have hnorm : ‖F‖ = ⨆ y, |f y| := F.norm_eq_iSup_norm
  have hsel : Markov.selectedCompactUniform hd hγ j L := hlim.2.2.2 ⟨ω, hω⟩
  have hLm : Measurable L :=
    Killedgraph.measurable_killedgraph_selectedLaw hd hγ (lrsemi_isSelectedPathLaw hd hγ hsel)
  obtain ⟨S, hS⟩ :=
    ((Invariance.dissInvarianceIiStmt_holds.2 d hd γ hγ).2 P A hA _ hlim ⟨ω, hω⟩).exists
  choose V hV using fun ν ↦ ((Invariance.dissInvarianceIiStmt_holds.2 d hd γ hγ).1 j ν).exists
  obtain ⟨G, hG, hGL⟩ := exists_continuous_pathLaplace shift F
  have hLc : Continuous L := continuous_of_selectedCompactUniform hd hγ hsel
  have hLνc (ν) : Continuous (Lν ν) := PathModulus.viscousPathLawFor_continuous hd hγ j ν
  have hbd (Q : Vec d → PathLaw d) (x : Vec d) : |G (Q x)| ≤ lam⁻¹ * ⨆ y, |f y| := by
    rw [← hGL, ← hnorm]
    exact norm_energyform_pathLaplace_le Q ⊤ shift F x
  have hθ : S.resolvent shift f2 =ᵐ[volume] fun x ↦ G (L x) :=
    (resolvent_ae_eq_pathLaplace hLm S hS shift F f2 hFf).trans (.of_eq (funext (hGL L)))
  have hv (ν) : (V ν).resolvent shift f2 =ᵐ[volume] fun x ↦ G (Lν ν x) := by
    obtain ⟨K, hK⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hγ j ν).1
    exact (resolvent_ae_eq_pathLaplace hK.1 (V ν) (hV ν) shift F f2 hFf).trans
      (.of_eq (funext (hGL (Lν ν))))
  let v : ℝ → Vec d → ℝ := fun ν x ↦ if hν : 0 < ν then G (Lν ⟨ν, hν⟩ x) else 0
  have hvν (ν : {v : ℝ // 0 < v}) : v ν = fun x ↦ G (Lν ν x) := funext fun x ↦ dite_eq_left ν.2
  have hmap : map Subtype.val (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] 0)) =
    𝓝[>] (0 : ℝ) :=
    map_comap_of_mem (Subtype.range_coe.symm ▸ self_mem_nhdsWithin)
  refine ⟨fun x ↦ G (L x), v, hG.comp hLc, ?_, hbd L, fun ν ↦ ⟨?_, ?_, fun u hu ↦ ?_⟩, ?_, ?_⟩
  · rw [(lrsemi_existsUnique hd hγ ⊤ S (fun g ↦ (hS g).1) lam hlam f2).2]
    exact hθ.symm
  · rw [hvν]
    exact hG.comp (hLνc ν)
  · rw [hvν]
    exact hbd (Lν ν)
  · rw [hvν, viscousResolvent_eq_resolvent hd hlam hu (V ν) (hV ν)]
    exact hv ν
  · have hT := tendstoLocallyUniformly_of_selectedCompactUniform hd hγ hsel hG
    intro s hs x
    obtain ⟨t, ht, hst⟩ := hT s hs x
    refine ⟨t, ht, ?_⟩
    rw [← hmap, eventually_map]
    filter_upwards [hst] with ν hν y hy
    rw [hvν]
    exact hν y hy
  · rw [← hmap, tendsto_map'_iff]
    have hT := tendsto_iff_norm_sub_tendsto_zero.1
      (Coverage.stationary_resolvent_tendsto hd hγ hlim ⟨ω, hω⟩ shift f2 S V hS hV)
    have hT' := (ENNReal.continuous_ofReal.tendsto 0).comp hT
    rw [ENNReal.ofReal_zero] at hT'
    refine hT'.congr fun ν ↦ ?_
    have hsub : ⇑((V ν).resolvent shift f2 - S.resolvent shift f2) =ᵐ[volume] v ν - fun x ↦
      G (L x) := by
      have h := Lp.coeFn_sub ((V ν).resolvent shift f2) (S.resolvent shift f2)
      simp only [Measure.restrict_univ] at h
      rw [hvν]
      exact h.trans ((hv ν).sub hθ)
    change ENNReal.ofReal ‖(V ν).resolvent shift f2 - S.resolvent shift f2‖ =
      eLpNorm (v ν - fun x ↦ G (L x)) 2 volume
    rw [ofReal_norm, Lp.enorm_def]
    simp only [Measure.restrict_univ]
    exact eLpNorm_congr_ae hsub

/-- Almost surely, for all `λ > 0` and `f ∈ C₀ ∩ L²`, the viscous resolvents converge in `L²` to the
inviscid resolvent along every sequence of viscosities which tends to zero. -/
theorem ae_tendsto_viscousResolvent_seq (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∃ hω : ω ∈ OmegaReg d γ, ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f →
      Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ (hf : MemLp f 2 volume) (ν : ℕ → {v : ℝ // 0 < v})
      (u : ℕ → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      Tendsto (fun n ↦ (ν n).1) atTop (𝓝 0) →
      (∀ n, isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ (ν n) lam (MemLp.toLp f (hf.restrict _)) (u n)) →
      Tendsto (fun n ↦ (u n).1) atTop
        (𝓝 (inviscidResolvent hd hγ ω ⊤ lam (MemLp.toLp f (hf.restrict _)))) := by
  obtain ⟨γ0, h0, h0', H⟩ := ae_tendstoLocallyUniformly_viscousResolvent d hd cstar hcstar
  refine ⟨γ0, h0, h0', fun γ hγ hle P hP ↦ ?_⟩
  filter_upwards [H γ hγ hle P hP] with ω ⟨hω, hlim⟩
  refine ⟨hω, fun lam hlam f hfc hf0 hf ν u hν hu ↦ ?_⟩
  obtain ⟨θ, v, -, hθ, -, hv, -, hL2⟩ := hlim lam hlam f hfc hf0 hf
  let Θ : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) :=
    inviscidResolvent hd hγ ω ⊤ lam (MemLp.toLp f (hf.restrict _))
  have hθ' : θ =ᵐ[volume] ⇑Θ := hθ
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ((hL2.comp (tendsto_nhdsWithin_iff.2
    ⟨hν, .of_forall fun n ↦ (ν n).2⟩)).congr fun n ↦ ?_)
  refine (eLpNorm_congr_ae (((hv (ν n)).2.2 (u n) (hu n)).symm.sub hθ')).trans ?_
  exact congrArg (fun μ : Measure (Vec d) ↦ eLpNorm (⇑(u n).1 - ⇑Θ) 2 μ) Measure.restrict_univ.symm

end ScalarMultifractal.Forced
