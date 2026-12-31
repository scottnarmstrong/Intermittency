module

public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import SpontaneousStochasticity.Cellprob.Factors
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import SpontaneousStochasticity.Interfaces.Energyform
import IntermittentField.Inviscid.Balance.Rigid.Const
import LagrangianIntermittency.Frozen.existsUnique_inviscidResolvent
import LagrangianIntermittency.Frozen.inviscidResolvent_eq
import LagrangianIntermittency.InviscidRes.Semigroup.Event
import ScalarMultifractal.Forced.Defect.Rigid
import ScalarMultifractal.Forced.Limit.Main
import SpontaneousStochasticity.Frozen.GeneratorDomainRegularity

/-!
# A load that is not constant dissipates

`sections/14-forced.tex:40,59`, Lemma 13.1(d). If the inviscid resolvent `θ` is constant on a
connected open set, then `Lθ = 0` there (SS Theorem 1.7), so `f = λθ - Lθ` is constant there. With
the zero gradient of `Rigid`, a load whose local dissipation tends to `0` is constant on every
connected component of `{χ > 0}`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Set
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
  SpontaneousStochasticity.Cellprob
open LagrangianIntermittency
open scoped ENNReal Topology

namespace ScalarMultifractal.Forced

/-- Almost surely, for all `λ > 0` and `f ∈ L²`: where the inviscid resolvent is constant, the load
is constant. -/
theorem ae_load_const_of_inviscidResolvent_const (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∀ lam : ℝ, 0 < lam → ∀ (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))))
      (U : Opens (Vec d)),
      IsConnected (U : Set (Vec d)) →
      (∃ a : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), inviscidResolvent hd hγ ω ⊤ lam f x = a) →
      ∃ b : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), f x = b := by
  obtain ⟨γ1, h1, h1', hA⟩ := InviscidRes.lrsemi_event d hd cstar hcstar
  obtain ⟨γ2, hB⟩ := generatorDomainRegularity d hd cstar hcstar
  obtain ⟨γ3, h3, -, hC⟩ := existsUnique_inviscidResolvent d hd cstar hcstar
  refine ⟨min γ1 (min γ2.1 γ3), lt_min h1 (lt_min γ2.2.1 h3), (min_le_left _ _).trans h1',
    fun γ hγ hle P hP ↦ ?_⟩
  obtain ⟨A, hAreg, -, -, -, hlim⟩ := hA γ hγ (hle.trans (min_le_left _ _)) P hP
  obtain ⟨B, hBA, -, hBm, hB1, hreg⟩ := hB γ
    ⟨hγ.1, hle.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ P hP
      (Viscous.livePathLawFor hd hγ)
    (fun j ν ↦ Viscous.livePathLawFor_isViscousPathFamily hd hγ j ν) A hAreg _ hlim
  filter_upwards [ae_iff.2 ((prob_compl_eq_zero_iff hBm).2 hB1),
    hC γ hγ (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) P hP] with ω hω hex lam hlam f
      U hU hconst
  have hex' := hex ⊤ (Or.inl rfl) lam hlam f
  obtain ⟨θ, hθ⟩ := hex'.exists
  rw [inviscidResolvent_eq hd hγ ω ⊤ lam f hex' hθ] at hconst
  have hv := (((hreg ω hω ⟨ω, hBA hω⟩ (Or.inl rfl)).2.2 ⊤ (Or.inl rfl) θ _ hθ).1 U le_top hU).2
    hconst
  obtain ⟨a, ha⟩ := hconst
  refine ⟨lam * a, ?_⟩
  have hμ : ae (volume.restrict (U : Set (Vec d))) ≤
    ae (volume.restrict ((⊤ : Opens (Vec d)) : Set (Vec d))) :=
    ae_mono (Measure.restrict_mono (subset_univ _) le_rfl)
  filter_upwards [hv, ha, (Lp.coeFn_sub (lam • θ) f).filter_mono hμ,
    (Lp.coeFn_smul lam θ).filter_mono hμ]
    with x h4 h5 h6 h7
  rw [h6, Pi.sub_apply, h7, Pi.smul_apply, h5, smul_eq_mul] at h4
  exact (sub_eq_zero.1 h4).symm

/-- **Lemma 13.1(d).** Almost surely, for all `λ > 0`, all loads `f ∈ C₀ ∩ L²` and all continuous
`χ ≥ 0` in a cube `□_M`: if `∫ χ ν_n |∇θ^{ν_n}|² → 0` along viscosities `ν_n → 0` with a bounded
cost factor on `□_M`, then `f` is constant on every connected component of `{χ > 0}`. -/
theorem ae_load_const_of_dissipation_zero (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∃ hω : ω ∈ OmegaReg d γ, ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f →
      Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ (hf : MemLp f 2 volume) (M : ℕ+) (χ : Vec d → ℝ),
        Continuous χ →
      tsupport χ ⊆ (triadicCube d M : Set (Vec d)) → (∀ x, 0 ≤ χ x) →
      ∀ (ν : ℕ → {v : ℝ // 0 < v}) (u : ℕ → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (K : ℝ≥0∞), K < ⊤ →
      Tendsto (fun n ↦ (ν n).1) atTop (𝓝 0) →
      (∀ n, isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ (ν n) lam (MemLp.toLp f (hf.restrict _)) (u n)) →
      (∀ n, cellCostFactor hγ ⟨ω, hω⟩ (originCube d (M : ℤ)) (ν n) (γ / 4) ≤ K) →
      Tendsto (fun n ↦ ∫ x, χ x * ((ν n).1 * ‖(u n).2 x‖ ^ 2)) atTop (𝓝 0) →
      ∀ x₀, 0 < χ x₀ → ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (connectedComponentIn {y | 0 < χ y} x₀),
        f y = c := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, h1', hA⟩ := ae_tendstoLocallyUniformly_viscousResolvent d hd cstar hcstar
  obtain ⟨γ2, h2, -, hB⟩ := ae_load_const_of_inviscidResolvent_const d hd cstar hcstar
  obtain ⟨γ3, h3, -, hC⟩ := ae_tendsto_viscousResolvent_seq d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), lt_min h1 (lt_min h2 h3), (min_le_left _ _).trans h1',
    fun γ hγ hle P hP ↦ ?_⟩
  simp only [le_min_iff] at hle
  filter_upwards [hA γ hγ hle.1 P hP, hB γ hγ hle.2.1 P hP, hC γ hγ hle.2.2 P hP] with ω ⟨hω, hlim⟩
    hconst ⟨_, hseq⟩
  refine ⟨hω, fun lam hlam f hfc hf0 hf M χ hχ hs h0 ν u K hK hν hu hc hz x₀ hx₀ ↦ ?_⟩
  obtain ⟨θ, -, hθc, hθ, -⟩ := hlim lam hlam f hfc hf0 hf
  set f2 := MemLp.toLp f (hf.restrict univ)
  let Θ : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) := inviscidResolvent hd hγ ω ⊤ lam f2
  have hθ' : θ =ᵐ[volume] ⇑Θ := hθ
  have hu2 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 Θ) := hseq lam hlam f hfc hf0 hf ν u hν hu
  let V : Set (Vec d) := {y | 0 < χ y}
  have hV : IsOpen V := isOpen_lt continuous_const hχ
  have hθV := IntermittentField.ivbal_const_of_weak_gradient hV hθc.continuousOn
    (fun i φ hφ hφc hφs ↦ by
    rw [← gradient_zero_of_dissipation_zero hd hγ ⟨ω, hω⟩ hlam f2 Θ M χ hχ hs h0 ν u hK hu hu2 hc hz
      φ hφ hφc hφs i]
    exact integral_congr_ae (hθ'.mono fun x hx ↦ by dsimp only; rw [hx])) x₀ hx₀
  let O : Opens (Vec d) := ⟨connectedComponentIn V x₀, hV.connectedComponentIn⟩
  have hO : IsConnected (O : Set (Vec d)) := isConnected_connectedComponentIn_iff.2 hx₀
  obtain ⟨b, hb⟩ := hconst lam hlam f2 O hO ⟨θ x₀, by
    filter_upwards [ae_restrict_of_ae hθ', ae_restrict_mem O.isOpen.measurableSet] with y h4 h5
    exact h4.symm.trans (hθV y h5)⟩
  refine ⟨b, ?_⟩
  have hff : f =ᵐ[volume.restrict (univ : Set (Vec d))] ⇑f2 := (MemLp.coeFn_toLp _).symm
  filter_upwards
    [hb, hff.filter_mono (ae_mono (Measure.restrict_mono (subset_univ (O : Set (Vec d))) le_rfl))]
    with y h4 h5
  exact h5.trans h4

end ScalarMultifractal.Forced
