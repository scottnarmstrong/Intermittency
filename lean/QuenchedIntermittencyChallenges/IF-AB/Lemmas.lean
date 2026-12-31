module
public import QuenchedIntermittencyChallenges.Shared.Vocabulary
public import QuenchedIntermittencyChallenges.«IF-AB».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.AS
public import QuenchedIntermittencyChallenges.Bridge.Cells
public import IntermittentField.Frozen.Defs.signedGradientPairing
public import IntermittentField.Frozen.Defs.sobolevPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar
import IntermittentField.Frozen.inviscid_selection
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Frozen.integral_inviscidCellMatrix
import IntermittentField.Frozen.inviscidSolution_scaling
import IntermittentField.Frozen.inviscidSolution_sobolev
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_ae_eq
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Frozen.signedGradient_rate
import IntermittentField.Frozen.signedGradient_curl_free
import IntermittentField.Frozen.integral_sobolevPairing_signedGradient
import IntermittentField.Frozen.sobolevNegNorm_signedGradient_eq_top
import IntermittentField.Frozen.energyMeasure_duchonRobert
import IntermittentField.Frozen.log_inviscidStructureFn_sub_le
import IntermittentField.Frozen.inviscidStructureFn_joining
import IntermittentField.Frozen.inviscidStructureFn_two
import IntermittentField.Frozen.exists_inviscidExponent
import IntermittentField.Frozen.dissipationMoment_exponent
import IntermittentField.Frozen.quenched_exponents
import IntermittentField.Frozen.dimension_energyMeasure
import IntermittentField.Frozen.inviscidSolution_eq
import AnomalousScaling.Block.Defect12.Indicator
import IntermittentField.Signed.Flux.Ae
import IntermittentField.Signed.Flux.Cutoff
import IntermittentField.Inviscid.Balance.Lp.Div

/-! Proofs and transport lemmas for the standalone Challenge. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Pointwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace IFAB

open Bridge

theorem latticePt_eq (n : ℤ) (z : Fin d → ℤ) :
    latticePt n z = AnomalousScaling.latticePt n z := by
  rfl

theorem blockLength_eq : AnomalousScaling.blockLength = blockLength := rfl

theorem growthExponent_eq : AnomalousScaling.growthExponent = growthExponent := rfl

theorem vnorm_eq : @Homogenization.Book.Ch02.vecNorm d = @vnorm d := rfl

theorem matVecMul_eq (A : Mat d) (v : Vec d) :
    Homogenization.matVecMul A v = A *ᵥ v := rfl

theorem testMatrix_eq : @MatrixChaos.testMatrix d = @testMatrix d := rfl

theorem isSobolevPairing_eq :
    @IntermittentField.IsSobolevPairing d = @IsSobolevPairing d := rfl

theorem avg_eq_cellAvg (n k : ℤ) (f : (Fin d → ℤ) → ℝ) :
    avg (cells d n k) f = AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n k)
      (fun z ↦ f z) := by
  rw [cells_eq, avg, AnomalousScaling.cellAvg, Nat.card_coe_set_eq, finsum_set_coe_eq_finsum_mem]

theorem dilate_eq (γ : ℝ) (k : ℤ) (ω : Env d) :
    envEquiv (shellDilate γ k ω) = SpontaneousStochasticity.Shell.dilate γ k (envEquiv ω) := by
  funext n
  ext x i j
  change shellDilate γ k ω n x i j = _
  rw [SpontaneousStochasticity.Shell.dilate_apply]
  rfl

theorem sobolevPairing_eq_lib (s : ℝ) (L : MatrixTest d → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Mat d) :
    sobolevPairing s L g = IntermittentField.sobolevPairing s L g := by
  rfl

section Transport

variable {P : Measure (Env d)} {γ cstar : ℝ}
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar)
    (hP : IsShellModel P γ cstar)

local notation "M₁" => toModel hd hγ hc one_pos hP

theorem sigma_eq (m : ℤ) (v : {v : ℝ // 0 < v}) :
    effectiveDiffusivity P v.1 m = AnomalousScaling.sigmaBar
      {M₁ with nu := v.1, nu_pos := v.2} m :=
  effectiveDiffusivity_eq hd hγ hc v.2 hP m

private theorem inviscid_exists_transfer [NeZero d]
    (hA : ∀ᵐ ω ∂(M₁).P.toMeasure, ∀ (m : ℤ) (ξ : Vec d),
      ∃! u, IntermittentField.IsInviscidLimit m ξ ω u) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u := by
  filter_upwards [ae_isInviscidLimit_iff hd hγ hc hP, ae_of_lib hd hγ hc one_pos hP hA]
    with ω hω hAω m ξ
  exact (existsUnique_congr (hω m ξ)).mpr (hAω m ξ)

private theorem inviscid_eq_at [NeZero d] {ω : Env d}
    (hω : ∀ (m : ℤ) (ξ : Vec d) (u : Vec d → ℝ),
      IsInviscidLimit m ξ ω u ↔ IntermittentField.IsInviscidLimit m ξ (envEquiv ω) u)
    {m : ℤ} {ξ : Vec d} (hex : ∃! u, IntermittentField.IsInviscidLimit m ξ (envEquiv ω) u) :
    inviscidSolution m ξ ω = IntermittentField.inviscidSolution m ξ (envEquiv ω) := by
  have he : IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) :=
    Classical.epsilon_spec ⟨hex.choose, (hω m ξ _).2 hex.choose_spec.1⟩
  exact (IntermittentField.inviscidSolution_eq ((hω m ξ _).1 he)).symm

theorem ae_inviscidSolution [NeZero d]
    (hA : ∀ᵐ ω ∂(M₁).P.toMeasure, ∀ (m : ℤ) (ξ : Vec d),
      ∃! u, IntermittentField.IsInviscidLimit m ξ ω u) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d),
      inviscidSolution m ξ ω = IntermittentField.inviscidSolution m ξ (envEquiv ω) := by
  filter_upwards [ae_isInviscidLimit_iff hd hγ hc hP, ae_of_lib hd hγ hc one_pos hP hA]
    with ω hω hAω m ξ
  exact inviscid_eq_at hω (hAω m ξ)

theorem signed_eq_at [NeZero d] {ω : Env d}
    (hω : ∀ (m : ℤ) (ξ : Vec d),
      inviscidSolution m ξ ω = IntermittentField.inviscidSolution m ξ (envEquiv ω)) :
    signedGradientPairing ω = IntermittentField.signedGradientPairing (envEquiv ω) := by
  funext Φ
  simp only [signedGradientPairing, IntermittentField.signedGradientPairing, hω, cube_eq]
  rfl

theorem inviscidStructure_eq [NeZero d]
    (hA : ∀ᵐ ω ∂(M₁).P.toMeasure, ∀ (m : ℤ) (ξ : Vec d),
      ∃! u, IntermittentField.IsInviscidLimit m ξ ω u)
    (e : Vec d) (p : ℝ) (N : ℤ) (hN : 2 ≤ N) :
    inviscidStructureFn P e p N = IntermittentField.inviscidStructureFn M₁ e p N hN := by
  unfold inviscidStructureFn IntermittentField.inviscidStructureFn
  have hmap : (M₁).P.toMeasure = P.map envEquiv := rfl
  rw [hmap, lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [ae_inviscidCellMatrix hd hγ hc one_pos hP hA] with ω hω
  simp only [avg_eq_cellAvg, hω, latticePt_eq]
  rfl

private theorem positiveSolution_eq_at [NeZero d] {ω : Env d} (v : {v : ℝ // 0 < v})
    (m : ℤ) (ξ : Vec d)
    (ha : (AnomalousScaling.coeffField v.1 m (envEquiv ω) : Vec d → Mat d) = coeffField v.1 m ω) :
    let U := AnomalousScaling.cube (0 : Vec d) m
    let hU := AnomalousScaling.cube_isDomain (0 : Vec d) m
    let a := AnomalousScaling.coeffField v.1 m (envEquiv ω)
    let hEll := AnomalousScaling.coeffField_isUniformlyElliptic v.2 m (envEquiv ω) hU.2.1
    let s := solution (cube 0 m) (coeffField v.1 m ω) ξ
    (s.1 =ᵐ[volume.restrict (cube 0 m)] AnomalousScaling.TwoLevel.solutionFun U hU a hEll ξ 0) ∧
    (s.2 =ᵐ[volume.restrict (cube 0 m)] AnomalousScaling.solutionGrad U hU a hEll ξ 0) := by
  dsimp only
  rw [cube_eq, ← ha]
  have hU := AnomalousScaling.cube_isDomain (0 : Vec d) m
  have hEll := AnomalousScaling.coeffField_isUniformlyElliptic v.2 m (envEquiv ω) hU.2.1
  exact IsSolution.ae_eq hU hEll (isSolution_solution hU hEll ξ)

private theorem cell_eq_at [NeZero d] {ω : Env d} (v : {v : ℝ // 0 < v})
    (m : ℤ) (Q : Set (Vec d)) (hQ : Q ⊆ cube 0 m)
    (ha : (AnomalousScaling.coeffField v.1 m (envEquiv ω) : Vec d → Mat d) = coeffField v.1 m ω) :
    cellMatrix v.1 m Q ω = IntermittentField.cubeMatrix v.2 m 0 Q (envEquiv ω) := by
  ext i k
  have he := (positiveSolution_eq_at v m (Pi.single k 1) ha).2
  have hgrad := he.filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))
  refine (average_congr (hgrad.mono fun x hx ↦ congrFun hx i)).trans ?_
  rw [setAverage_eq]
  rfl

theorem energy_eq_at [NeZero d] {ω : Env d} (v : {v : ℝ // 0 < v})
    (Q : Set (Vec d)) (hg : gradMatrix v.1 0 ω =ᵐ[volume.restrict Q]
      IntermittentField.gradMatrix v.2 0 (envEquiv ω)) :
    (v.1 / effectiveDiffusivity P v.1 0) • (Matrix.of fun a b ↦
      ∫ x in Q, ((gradMatrix v.1 0 ω x)ᵀ * gradMatrix v.1 0 ω x) a b) =
    (v.1 / AnomalousScaling.sigmaBar {M₁ with nu := v.1, nu_pos := v.2} 0) • (Matrix.of fun a b ↦
      ∫ x in Q, ((IntermittentField.gradMatrix v.2 0 (envEquiv ω) x)ᵀ *
        IntermittentField.gradMatrix v.2 0 (envEquiv ω) x) a b) := by
  rw [sigma_eq hd hγ hc hP]
  congr 1
  ext a b
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [hx]

end Transport

-- Use the same product σ-algebra on coordinate vectors as the standalone targets.
attribute [-instance] Homogenization.instMeasurableSpaceVec

/-- The positive-viscosity effective diffusivity is uniquely specified by the mean energy limit. -/
theorem existsUnique_effectiveDiffusivity_proof (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar)
    (ν : ℝ) (hν : 0 < ν) (m : ℤ) : ∃! s, IsEffectiveDiffusivity P ν m s := by
  let : NeZero d := ⟨by omega⟩
  let e : Vec d := Pi.single 0 1
  have he : vnorm e = 1 := by
    change ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1
    simp
  have h := isEffectiveDiffusivity_sigmaBar hd hγ hcstar hν hP m
  refine ⟨_, h, fun y hy ↦ ?_⟩
  have heq := congrArg ENNReal.toReal (tendsto_nhds_unique (hy.2 e he) (h.2 e he))
  simpa only [ENNReal.toReal_ofReal hy.1.le, ENNReal.toReal_ofReal h.1.le] using heq

/-- The dual pairing has a unique value whenever the approximating sequences give a limit. -/
theorem sobolevPairing_wellPosed_proof (s : ℝ) (L : MatrixTest d → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Mat d) (h : ∃ c, IsSobolevPairing s L g c) :
    IsSobolevPairing s L g (sobolevPairing s L g) ∧ ∀ c, IsSobolevPairing s L g c →
      c = sobolevPairing s L g := by
  classical
  have hs : IsSobolevPairing s L g (sobolevPairing s L g) := by
    rw [sobolevPairing, dite_eq_left h]
    exact h.choose_spec
  refine ⟨hs, fun c hc ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hc.1
  exact tendsto_nhds_unique (hc.2 φ hφ) (hs.2 φ hφ)

/-- t.A(a): two continuous, affinely extended inviscid limits agree everywhere. -/
theorem isInviscidLimit_unique_proof {m : ℤ} {ξ : Vec d} {ω : Env d} {u v : Vec d → ℝ}
    (hu : IsInviscidLimit m ξ ω u) (hv : IsInviscidLimit m ξ ω v) : u = v := by
  obtain ⟨huc, huo, hul⟩ := hu
  obtain ⟨hvc, hvo, hvl⟩ := hv
  set μ := volume.restrict (cube (0 : Vec d) m)
  have h0 : eLpNorm (u - v) ⊤ μ = 0 := by
    refine le_antisymm (ge_of_tendsto (by simpa using hvl.add hul) (Eventually.of_forall
      fun ν ↦ ?_)) bot_le
    refine le_trans (le_of_eq (congrArg (eLpNorm · ⊤ μ) ?_)) (eLpNorm_sub_le le_top)
    funext x
    simp only [Pi.sub_apply]
    ring
  have hae : (u - v) =ᵐ[μ] (0 : Vec d → ℝ) := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 h0
  have hop : IsOpen (cube (0 : Vec d) m) := by
    rw [cube_eq, AnomalousScaling.Block.blk_cube_eq_ball]
    exact Metric.isOpen_ball
  have hon := Measure.eqOn_open_of_ae_eq hae hop
    (huc.sub hvc).continuousOn continuousOn_const
  funext x
  by_cases hx : x ∈ cube 0 m
  · exact sub_eq_zero.1 (hon hx)
  · rw [huo x hx, hvo x hx]

/-- t.A(a): the chosen inviscid solution equals any inviscid limit. -/
theorem inviscidSolution_eq_proof {m : ℤ} {ξ : Vec d} {ω : Env d} {u : Vec d → ℝ}
    (hu : IsInviscidLimit m ξ ω u) : inviscidSolution m ξ ω = u := by
  exact isInviscidLimit_unique_proof (Classical.epsilon_spec ⟨u, hu⟩) hu

/-- t.A(a): the continuous inviscid limit exists uniquely almost surely. -/
theorem existsUnique_isInviscidLimit_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, h⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  refine ⟨min a (1 / 4), lt_min ha (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγa P hP hR
  have hb : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγa.trans (min_le_right _ _)⟩
  exact inviscid_exists_transfer hd hb hcstar.1 hP
    (h γ hγ (hγa.trans (min_le_left _ _)) _
      (isShellModel_toModel hd hb hcstar.1 one_pos hP)
      (isRotationInvariant_toModel hd hb hcstar.1 one_pos hP hR))

/-- t.A, opening assertion: the positive inviscid diffusivity limit. -/
theorem existsUnique_tendsto_sigmaBar_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ m : ℤ, ∃! s : ℝ, 0 < s ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ effectiveDiffusivity P ν.1 m)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 s) := by
  obtain ⟨a, ha, h⟩ := IntermittentField.existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min a (1 / 4), lt_min ha (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγa P hP hR m
  have hb : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγa.trans (min_le_right _ _)⟩
  simp only [sigma_eq hd hb hcstar.1 hP]
  exact h γ hγ (hγa.trans (min_le_left _ _)) _
    (isShellModel_toModel hd hb hcstar.1 one_pos hP)
    (isRotationInvariant_toModel hd hb hcstar.1 one_pos hP hR) m

/-- t.A(a), (e.A.pair) and (e.A.osc): selection rates, Hölder regularity and slope linearity. -/
theorem inviscid_selection_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∃ α κ₀ κ' C : ℝ, (3 / 4 ≤ α ∧ α < 1) ∧ (0 < κ₀ ∧ κ₀ < 1) ∧ (0 < κ' ∧ κ' < 1) ∧
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        effectiveDiffusivity P ν.1 m) (comap Subtype.val (𝓝[>] 0))
          (𝓝 (s₀ m))) →
      let u := fun (ν : {v : ℝ // 0 < v}) (m : ℤ) (ξ : Vec d) (ω : Env d) ↦
        (solution (cube 0 m) (coeffField ν.1 m ω) ξ).1
      (∀ (m : ℤ) (ξ : Vec d) (μ ν : {v : ℝ // 0 < v}), μ.1 ≤ ν.1 → ν.1 ≤ s₀ m →
        ∫⁻ ω, eLpNorm (fun x ↦ u ν m ξ ω x - u μ m ξ ω x) ⊤ (volume.restrict (cube 0 m))
          ∂P ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ m * vnorm ξ * (ν.1 / s₀ m) ^ κ₀)) ∧
      (∀ (m : ℤ) (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ m → ∀ p : ℝ, 1 ≤ p →
        (∫⁻ ω, (⨆ (t : {v : ℝ // 0 < v}) (t' : {v : ℝ // 0 < v}) (_ : t.1 ≤ ν.1 ∧ t'.1 ≤ ν.1),
          eLpNorm (fun x ↦ u t m ξ ω x - u t' m ξ ω x) ⊤ (volume.restrict (cube 0 m))) ^ p
            ∂P) ^ (1 / p) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ m * vnorm ξ * (ν.1 / s₀ m) ^ (κ' / p))) ∧
      (∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d),
        IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) ∧
        ∃ K : ℝ, ∀ x ∈ closure (cube 0 m), ∀ y ∈ closure (cube 0 m),
          |inviscidSolution m ξ ω x - inviscidSolution m ξ ω y| ≤ K * ‖x - y‖ ^ α) ∧
      (∀ᵐ ω ∂P, ∀ (m : ℤ) (a b : ℝ) (ξ η : Vec d),
        inviscidSolution m (a • ξ + b • η) ω =
          a • inviscidSolution m ξ ω + b • inviscidSolution m η ω) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, hb, h⟩ := IntermittentField.inviscid_selection d hd cstar hcstar
  refine ⟨min (min a b) (1 / 4), lt_min (lt_min ha hb) (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγb
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  obtain ⟨α, k, k', C, hα, hk, hk', h⟩ := h γ hγ (hab.trans (min_le_right _ _))
  refine ⟨α, k, k', C, hα, hk, hk', ?_⟩
  intro P hP hR s₀ hσ

  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr

  simp only [sigma_eq hd hg hcstar.1 hP] at hσ
  obtain ⟨hp, ho, hH, hl⟩ := h M hm hr s₀ hσ
  have hmap : M.P.toMeasure = P.map envEquiv := rfl
  have hI := ae_inviscidSolution hd hg hcstar.1 hP hA
  have hdist : ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d) (v w : {v : ℝ // 0 < v}),
      eLpNorm (fun x ↦ (solution (cube 0 m) (coeffField v.1 m ω) ξ).1 x -
        (solution (cube 0 m) (coeffField w.1 m ω) ξ).1 x) ⊤ (volume.restrict (cube 0 m)) =
      eLpNorm (fun x ↦
        AnomalousScaling.TwoLevel.solutionFun _ (AnomalousScaling.cube_isDomain 0 m)
          (AnomalousScaling.coeffField v.1 m (envEquiv ω))
          (AnomalousScaling.coeffField_isUniformlyElliptic v.2 m (envEquiv ω)
            (AnomalousScaling.cube_isDomain (0 : Vec d) m).2.1) ξ 0 x -
        AnomalousScaling.TwoLevel.solutionFun _ (AnomalousScaling.cube_isDomain 0 m)
          (AnomalousScaling.coeffField w.1 m (envEquiv ω))
          (AnomalousScaling.coeffField_isUniformlyElliptic w.2 m (envEquiv ω)
            (AnomalousScaling.cube_isDomain (0 : Vec d) m).2.1) ξ 0 x)
        ⊤ (volume.restrict (AnomalousScaling.cube 0 m)) := by
    filter_upwards [ae_coeffField hd hg hcstar.1 hP] with ω hω m ξ v w
    have hv := (positiveSolution_eq_at v m ξ (funext (hω v.1 m))).1
    have hw := (positiveSolution_eq_at w m ξ (funext (hω w.1 m))).1
    have hvol : volume.restrict (AnomalousScaling.cube (0 : Vec d) m) =
        volume.restrict (cube (0 : Vec d) m) := by rw [cube_eq]
    rw [hvol]
    exact eLpNorm_congr_ae (hv.sub hw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m ξ μ ν hμ hν
    have H := hp m ξ μ ν hμ hν
    rw [hmap, lintegral_map_equiv] at H
    exact (le_of_eq (lintegral_congr_ae (hdist.mono fun ω hω ↦ hω m ξ ν μ))).trans H
  · intro m ξ ν hν p hp
    have H := ho m ξ ν hν p hp
    rw [hmap, lintegral_map_equiv] at H
    refine (le_of_eq ?_).trans H
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hdist] with ω hω
    simp only [hω m ξ]
  · filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hH, hI,
      ae_isInviscidLimit_iff hd hg hcstar.1 hP] with ω hω hu hiff m ξ
    rw [hu]
    exact ⟨(hiff m ξ _).2 (hω m ξ).1, by simpa only [cube_eq] using (hω m ξ).2⟩
  · filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hl, hI] with ω hω hu m A B ξ η
    simpa only [hu] using hω m A B ξ η

/-- t.A(b), (e.A.cells): almost-sure and moment convergence of the cells. -/
theorem tendsto_cubeMatrix_inviscidCellMatrix_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ (m n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 m →
        (∀ᵐ ω ∂P, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          cellMatrix ν.1 m (cube (latticePt n y) n) ω) (comap Subtype.val (𝓝[>] 0))
            (𝓝 (inviscidCellMatrix m (latticePt n y) n ω))) ∧
        ∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
          ENNReal.ofReal (opNorm
            (cellMatrix ν.1 m (cube (latticePt n y) n) ω -
              inviscidCellMatrix m (latticePt n y) n ω) ^ p) ∂P)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, hb, h⟩ := IntermittentField.tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨min (min a b) (1 / 4), lt_min (lt_min ha hb) (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγb P hP hR
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr
  have hlib := h γ hγ (hab.trans (min_le_right _ _)) M hm hr

  intro m n y hQ
  have hcub := hlib m n y (by simpa only [cube_eq, latticePt_eq] using hQ)
  have hi := ae_inviscidCellMatrix hd hg hcstar.1 one_pos hP hA
  refine ⟨?_, fun p hp ↦ ?_⟩
  · filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hcub.1, hi,
      ae_coeffField hd hg hcstar.1 hP] with ω hω hI hC
    rw [hI, latticePt_eq]
    convert hω using 1
    funext v
    simpa only [cube_eq, latticePt_eq] using cell_eq_at v m _ hQ (funext (hC v.1 m))
  · have hmap : M.P.toMeasure = P.map envEquiv := rfl
    convert hcub.2 p hp using 1
    funext v
    rw [hmap, lintegral_map_equiv]
    apply lintegral_congr_ae
    filter_upwards [hi, ae_cellMatrix hd hg hcstar.1 v.2 hP]
      with ω hI hC
    rw [hI, hC m _ hQ, cube_eq, latticePt_eq]
    rfl

end IFAB
end
end IntermittencyChallenge
end
