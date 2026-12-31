module
public import QuenchedIntermittencyChallenges.Shared.Vocabulary
public import QuenchedIntermittencyChallenges.«IF-AB».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.AS
public import QuenchedIntermittencyChallenges.Bridge.Cells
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

public import QuenchedIntermittencyChallenges.«IF-AB».Lemmas

/-! # Solution for *Quenched intermittency*, Theorems 3.1 and 3.4

The AS solution supplies the shell-model existence, shell summability and Dirichlet
well-posedness targets. The remaining targets use the IntermittentField exports.
-/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Pointwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

/-- Isotropic models satisfying Definition 2.1 exist for sufficiently small positive `cstar`.
The shell assumptions are Assumptions 2.1 and 2.2 of [AZ]. -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  exact Bridge.exists_isShellModel d hd

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  exact Bridge.ae_summable hd hγ hcstar hP

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- Almost surely, for every `ν > 0` and `m`, the Dirichlet problem for `𝐚_m` in a bounded open set
has a solution `(u, ∇u)`, unique up to null sets. -/
theorem solution_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  exact Bridge.dirichlet_wellPosed hd hγ hcstar hP


open Bridge IFAB

-- Match the coordinate product σ-algebra of the standalone statements.
attribute [-instance] Homogenization.instMeasurableSpaceVec

/-- The positive-viscosity effective diffusivity is uniquely specified by the mean energy limit. -/
theorem existsUnique_effectiveDiffusivity : type_of% @existsUnique_effectiveDiffusivity_proof := @existsUnique_effectiveDiffusivity_proof

/-- The dual pairing has a unique value whenever the approximating sequences give a limit. -/
theorem sobolevPairing_wellPosed : type_of% @sobolevPairing_wellPosed_proof := @sobolevPairing_wellPosed_proof

/-- Uniqueness of the continuous inviscid limit, including its values off the open cube. -/
theorem isInviscidLimit_unique : type_of% @isInviscidLimit_unique_proof := @isInviscidLimit_unique_proof

/-- t.A(a): the chosen inviscid solution equals any inviscid limit. -/
theorem inviscidSolution_eq : type_of% @inviscidSolution_eq_proof := @inviscidSolution_eq_proof

/-- t.A(a): the continuous inviscid limit exists uniquely almost surely. -/
theorem existsUnique_isInviscidLimit : type_of% @existsUnique_isInviscidLimit_proof := @existsUnique_isInviscidLimit_proof

/-- t.A, opening assertion: the positive inviscid diffusivity limit. -/
theorem existsUnique_tendsto_sigmaBar : type_of% @existsUnique_tendsto_sigmaBar_proof := @existsUnique_tendsto_sigmaBar_proof

/-- t.A(a), (e.A.pair) and (e.A.osc): selection rates, Hölder regularity and slope linearity. -/
theorem inviscid_selection : type_of% @inviscid_selection_proof := @inviscid_selection_proof

/-- t.A(b), (e.A.cells): almost-sure and moment convergence of the cells. -/
theorem tendsto_cubeMatrix_inviscidCellMatrix : type_of% @tendsto_cubeMatrix_inviscidCellMatrix_proof := @tendsto_cubeMatrix_inviscidCellMatrix_proof

/-- t.A(b): the mean matrix at the central ninth and its normalization. -/
theorem integral_inviscidCellMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      C * Real.sqrt γ ≤ 1 / 4 ∧
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∃ b : ℝ, |b - 1| ≤ C * Real.sqrt γ ∧ ∀ i j : Fin d,
        Integrable (fun ω ↦ inviscidCellMatrix 0 0 (-2) ω i j) P ∧
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂P = b * (1 : Mat d) i j := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨C, b, hC, hb, h⟩ := IntermittentField.integral_inviscidCellMatrix d hd cstar hcstar
  refine ⟨C, min (min a b) (1 / 4), hC, lt_min (lt_min ha hb) (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγb
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  obtain ⟨hsmall, h⟩ := h γ hγ (hab.trans (min_le_right _ _))
  refine ⟨hsmall, ?_⟩
  intro P hP hR
  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr
  obtain ⟨b', hb', hbval⟩ := h M hm hr
  refine ⟨b', hb', fun i j ↦ ?_⟩
  have hmap : M.P.toMeasure = P.map envEquiv := rfl
  have he := (ae_inviscidCellMatrix hd hg hcstar.1 one_pos hP hA).mono
    fun ω hω ↦ congrFun (congrFun (hω 0 (-2) 0) i) j
  obtain ⟨hi, hmean⟩ := hbval i j
  rw [hmap, integral_map_equiv] at hmean
  rw [hmap, integrable_map_equiv] at hi
  have he' : (fun ω ↦ inviscidCellMatrix 0 0 (-2) ω i j) =ᵐ[P]
      (fun ω ↦ IntermittentField.inviscidCellMatrix 0 0 (-2) (envEquiv ω) i j) := he
  exact ⟨hi.congr he'.symm, (integral_congr_ae he').trans hmean⟩

/-- t.A(b), (e.A.scaling): exact dilation of the inviscid field and its law. -/
theorem inviscidSolution_scaling (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      (∀ k : ℤ, MeasurePreserving (shellDilate γ k) P
        P) ∧
      ∀ᵐ ω ∂P, ∀ (m k : ℤ) (ξ : Vec d), ∀ y ∈ closure (cube 0 m),
        ((3 : ℝ) ^ k)⁻¹ * inviscidSolution (m + k) ξ ω ((3 : ℝ) ^ k • y) =
          inviscidSolution m ξ (shellDilate γ k ω) y := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, hb, h⟩ := IntermittentField.inviscidSolution_scaling d hd cstar hcstar
  refine ⟨min (min a b) (1 / 4), lt_min (lt_min ha hb) (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγb P hP hR
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr
  have hlib := h γ hγ (hab.trans (min_le_right _ _)) M hm hr

  have hmP : MeasurePreserving (envEquiv : Env d ≃ᵐ _) P M.P.toMeasure :=
    ⟨envEquiv.measurable, rfl⟩
  have hback : MeasurePreserving (envEquiv.symm : _ ≃ᵐ Env d) M.P.toMeasure P :=
    hmP.symm envEquiv
  have hk (k : ℤ) : MeasurePreserving (shellDilate γ k) P P := by
    convert hback.comp ((hlib.1 k).comp hmP) using 1
    ext ω
    simp only [Function.comp_apply, ← dilate_eq, MeasurableEquiv.symm_apply_apply]
  refine ⟨hk, ?_⟩
  have he := ae_inviscidSolution hd hg hcstar.1 hP hA
  have he' : ∀ᵐ ω ∂P, ∀ k : ℤ, ∀ m ξ, inviscidSolution m ξ (shellDilate γ k ω) =
      IntermittentField.inviscidSolution m ξ (envEquiv (shellDilate γ k ω)) :=
    ae_all_iff.2 fun k ↦ (hk k).quasiMeasurePreserving.ae he
  filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hlib.2, he, he'] with ω hω hu hdil m k ξ y hy
  rw [hu, hdil, dilate_eq]
  exact hω m k ξ y (by simpa only [cube_eq] using hy)

/-- t.A(c): subcritical Sobolev membership and critical local nonmembership. -/
theorem inviscidSolution_sobolev (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d),
        (∀ r : ℝ, r < 1 - γ / 2 → ∃ (f : Vec d → ℝ) (C : ℝ),
          HasSobolevNormLE r f C ∧
          f =ᵐ[volume.restrict (cube 0 m)] inviscidSolution m ξ ω) ∧
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)) ⊆ cube 0 m →
          IsConnected (V : Set (Vec d)) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) →
          ¬ MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, hb, h⟩ := IntermittentField.inviscidSolution_sobolev d hd cstar hcstar
  refine ⟨min (min a b) (1 / 4), lt_min (lt_min ha hb) (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγb P hP hR
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr
  have hlib := h γ hγ (hab.trans (min_le_right _ _)) M hm hr

  filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hlib,
    ae_inviscidSolution hd hg hcstar.1 hP hA] with ω hω heq m ξ
  simpa only [heq, cube_eq, HasSobolevNormLE, MemLocalSobolev,
    SpontaneousStochasticity.HasSobolevNormLE, SpontaneousStochasticity.MemLocalSobolev] using hω m ξ

/-- t.A(d), (e.A.measure), and Definition 3.2: energy measures and their dilation. -/
theorem exists_isEnergyMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      (∀ m : ℤ, ∃ μ, IsEnergyMeasure P m μ) ∧
      ∀ (μ₀ : Env d → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure P 0 μ₀ →
      ∀ (m : ℤ) (μ : Env d → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure P m μ →
        ∀ᵐ ω ∂P, ∀ E : Set (Vec d), MeasurableSet E → E ⊆ closure (cube 0 0) →
          μ ω ((3 : ℝ) ^ m • E) =
            (3 : ℝ) ^ ((d : ℤ) * m) • μ₀ (shellDilate γ m ω) E := by
  obtain ⟨a, ha, h⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨min a (1 / 4), lt_min ha (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγa P hP hR
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγa.trans (min_le_right _ _)⟩
  have hlib := h γ hγ (hγa.trans (min_le_left _ _)) _
    (isShellModel_toModel hd hg hcstar.1 one_pos hP)
    (isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR)
  have he := isEnergyMeasure_iff hd hg hcstar.1 one_pos hP
  refine ⟨fun m ↦ ?_, ?_⟩
  · obtain ⟨μ, hμ⟩ := hlib.1 m
    refine ⟨fun ω ↦ μ (envEquiv ω), (he m _).2 ?_⟩
    simpa only [MeasurableEquiv.apply_symm_apply] using hμ
  · intro μ₀ hμ₀ m μ hμ
    filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP (hlib.2 _ ((he 0 _).1 hμ₀)
      m _ ((he m _).1 hμ))] with ω hω E hE hsub
    simpa only [← dilate_eq, MeasurableEquiv.symm_apply_apply] using
      hω E hE (by simpa only [cube_eq] using hsub)

/-- t.A(d), (e.A.measure): almost-sure uniqueness of the energy measure. -/
theorem isEnergyMeasure_ae_eq (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) (m : ℤ)
    {μ μ' : Env d → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure P m μ) (hμ' : IsEnergyMeasure P m μ') :
    ∀ᵐ ω ∂P, μ ω = μ' ω := by
  exact (ae_of_lib hd hγ hcstar one_pos hP
    (IntermittentField.isEnergyMeasure_ae_eq (toModel hd hγ hcstar one_pos hP) m
      ((isEnergyMeasure_iff hd hγ hcstar one_pos hP m μ).1 hμ)
      ((isEnergyMeasure_iff hd hγ hcstar one_pos hP m μ').1 hμ'))).mono fun ω hω ↦ by
    simpa only [MeasurableEquiv.symm_apply_apply] using hω

/-- t.A(d), (e.A.measure) and (e.A.mean): cube limits, positivity and the mean. -/
theorem isEnergyMeasure_properties (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ μ : Env d → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure P 0 μ →
      (∀ᵐ ω ∂P, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) ∧
      (∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ closure (cube 0 0) →
        (∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
          ENNReal.ofReal (opNorm
            ((ν.1 / effectiveDiffusivity P ν.1 0) • (Matrix.of fun a b ↦
                ∫ x in Metric.ball c r,
                  ((gradMatrix ν.1 0 ω x).transpose * gradMatrix ν.1 0 ω x) a b) -
              μ ω (Metric.ball c r)) ^ p) ∂P)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) ∧
        ∀ᵐ ω ∂P, μ ω (frontier (Metric.ball c r)) = 0) ∧
      (∀ᵐ ω ∂P, ∀ V : Set (Vec d), IsOpen V → IsConnected V → V ⊆ cube 0 0 →
        ∀ ξ : Vec d, (¬ ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a) →
          0 < ξ ⬝ᵥ (μ ω V) *ᵥ ξ) ∧
      (∀ᵐ ω ∂P, (μ ω (cube 0 0)).PosDef) ∧
      ∃ δ : ℝ, |δ| ≤ C * Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ) ∧ ∀ a b : Fin d,
        Integrable (fun ω ↦ μ ω (cube 0 0) a b) P ∧
        ∫ ω, μ ω (cube 0 0) a b ∂P = (1 + δ) * (1 : Mat d) a b := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨C, b, hC, hb, h⟩ := IntermittentField.isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨C, min (min a b) (1 / 4), hC, lt_min (lt_min ha hb) (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγb P hP hR
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr
  have hlib := h γ hγ (hab.trans (min_le_right _ _)) M hm hr

  intro μ hμ
  have hm' := (isEnergyMeasure_iff hd hg hcstar.1 one_pos hP 0 μ).1 hμ
  obtain ⟨hpos, hball, hopen, hdef, δ, hδ, hmean⟩ := hlib _ hm'
  have hmap : M.P.toMeasure = P.map envEquiv := rfl
  refine ⟨?_, ?_, ?_, ?_, δ, hδ, ?_⟩
  · simpa only [MeasurableEquiv.symm_apply_apply] using ae_of_lib hd hg hcstar.1 one_pos hP hpos
  · intro c r hr hQ
    obtain ⟨hlim, hfront⟩ := hball c r hr (by simpa only [cube_eq, latticePt_eq] using hQ)
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · convert hlim p hp using 1
      funext v
      rw [hmap, lintegral_map_equiv]
      apply lintegral_congr_ae
      filter_upwards [ae_gradMatrix hd hg hcstar.1 v.2 hP] with ω hω
      have hsub : Metric.ball c r ⊆ cube (0 : Vec d) 0 := by
        rw [cube_eq, AnomalousScaling.Block.blk_cube_eq_ball] at hQ ⊢
        have hRad : ((3 : ℝ) ^ (0 : ℤ) / 2) ≠ 0 := by norm_num
        rw [closure_ball _ hRad] at hQ
        simpa only [Metric.isOpen_ball.interior_eq, interior_closedBall' _ _] using interior_mono hQ
      have hres := Measure.restrict_mono (μ := volume) hsub le_rfl
      rw [energy_eq_at hd hg hcstar.1 hP v _ ((hω 0).filter_mono (ae_mono hres)),
        MeasurableEquiv.symm_apply_apply]
      rfl
    · simpa only [MeasurableEquiv.symm_apply_apply] using ae_of_lib hd hg hcstar.1 one_pos hP hfront
  · filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hopen,
      ae_inviscidSolution hd hg hcstar.1 hP hA] with ω hω hu V hV hcon hsub ξ hn
    rw [hu] at hn
    simpa only [MeasurableEquiv.symm_apply_apply, Homogenization.vecDot, Homogenization.matVecMul,
      dotProduct, Matrix.mulVec] using
      hω V hV hcon (by simpa only [cube_eq] using hsub) ξ hn
  · simpa only [MeasurableEquiv.symm_apply_apply, ← cube_eq] using
      ae_of_lib hd hg hcstar.1 one_pos hP hdef
  · intro a b
    obtain ⟨hi, hI⟩ := hmean a b
    rw [hmap, integrable_map_equiv] at hi
    rw [hmap, integral_map_equiv] at hI
    change Integrable (fun ω : Env d ↦ μ (envEquiv.symm (envEquiv ω))
      (AnomalousScaling.cube 0 0) a b) P at hi
    exact ⟨by simpa only [MeasurableEquiv.symm_apply_apply, ← cube_eq] using hi,
      by simpa only [MeasurableEquiv.symm_apply_apply, ← cube_eq] using hI⟩

/-- t.A(c), (e.A.signed): convergence of the signed gradient in the dual Sobolev norm. -/
theorem signedGradient_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ s : ℝ, γ / 2 < s → ∀ p : ℝ, 1 ≤ p → ∃ c C : ℝ, 0 < c ∧
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ s₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        effectiveDiffusivity P ν.1 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 s₀) →
      ∀ ν : {v : ℝ // 0 < v}, ν.1 ≤ s₀ →
        (∫⁻ ω, sobolevNegNorm s (fun Φ ↦
            funPairing (testMatrix Φ)
              (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.1 0 ω) (WithLp.ofLp x)) -
            signedGradientPairing ω (testMatrix Φ)) ^ p ∂P) ^ (1 / p) ≤
          ENNReal.ofReal (C * (ν.1 / s₀) ^ c) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, hb, h⟩ := IntermittentField.signedGradient_rate d hd cstar hcstar
  refine ⟨min (min a b) (1 / 4), lt_min (lt_min ha hb) (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγb s hs p hp
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  obtain ⟨c, C, hc, h⟩ := h γ hγ (hab.trans (min_le_right _ _)) s hs p hp
  refine ⟨c, C, hc, ?_⟩
  intro P hP hR s₀ hσ v hv

  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr

  simp only [sigma_eq hd hg hcstar.1 hP] at hσ
  have hmap : M.P.toMeasure = P.map envEquiv := rfl
  have H := h M hm hr s₀ hσ v hv
  rw [hmap, lintegral_map_equiv] at H
  refine le_trans (le_of_eq ?_) H
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_inviscidSolution hd hg hcstar.1 hP hA,
    ae_gradMatrix hd hg hcstar.1 v.2 hP] with ω hsol hgrad
  rw [signed_eq_at hsol]
  congr 2
  funext Φ
  congr 1
  unfold funPairing MatrixChaos.funPairing
  apply integral_congr_ae
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin d)
  have hgrad' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      (WithLp.ofLp x : Vec d) ∈ cube (0 : Vec d) 0 →
        gradMatrix v.1 0 ω (WithLp.ofLp x) = IntermittentField.gradMatrix v.2 0 (envEquiv ω) (WithLp.ofLp x) := by
    have hopen : IsOpen (cube (0 : Vec d) 0) := by
      rw [cube_eq]
      exact (AnomalousScaling.cube_isDomain 0 0).1
    exact hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' hopen.measurableSet).1 (hgrad 0))
  filter_upwards [hgrad'] with x hx
  rw [← cube_eq]
  by_cases hx' : (WithLp.ofLp x : Vec d) ∈ cube (0 : Vec d) 0
  · simp only [Set.indicator_of_mem hx', hx hx']
    rfl
  · simp only [Set.indicator_of_notMem hx']
    rfl

/-- t.A(c): the columns of the signed gradient are curl-free. -/
theorem signedGradient_curl_free (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ᵐ ω ∂P, ∀ (k i j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
        signedGradientPairing ω (fun x ↦ Matrix.single i k (fderiv ℝ φ x (EuclideanSpace.single j 1))) =
          signedGradientPairing ω (fun x ↦ Matrix.single j k (fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  refine ⟨min a (1 / 4), lt_min ha (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγa P hP hR
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγa.trans (min_le_right _ _)⟩
  have hA := hf γ hγ (hγa.trans (min_le_left _ _)) _
    (isShellModel_toModel hd hg hcstar.1 one_pos hP)
    (isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR)
  filter_upwards [ae_inviscidSolution hd hg hcstar.1 hP hA] with ω hω k i j φ hφ hφc hφD
  rw [signed_eq_at hω]
  exact IntermittentField.signedGradient_curl_free _ k i j φ hφ hφc
    (by simpa only [cube_eq] using hφD)

/-- t.A(c): the mean normalized signed gradient paired with the central ninth. -/
theorem integral_sobolevPairing_signedGradient (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∃ b : ℝ, (∀ i j : Fin d,
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂P = b * (1 : Mat d) i j) ∧
      ∀ s : ℝ, γ / 2 < s → s < 1 / 2 →
        let pairing : Env d → Fin d → Fin d → ℝ := fun ω i k ↦
          sobolevPairing s (fun Φ ↦ signedGradientPairing ω (testMatrix Φ))
            (fun x ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
              (fun _ ↦ Matrix.single i k (1 : ℝ)) x)
        (∀ᵐ ω ∂P, ∀ i k, IsSobolevPairing s
          (fun Φ ↦ signedGradientPairing ω (testMatrix Φ))
          (fun x ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
            (fun _ ↦ Matrix.single i k (1 : ℝ)) x) (pairing ω i k)) ∧
        ∀ i k, Integrable (fun ω ↦ pairing ω i k) P ∧
          ∫ ω, b⁻¹ * pairing ω i k ∂P =
            (volume (cube (0 : Vec d) (-2))).toReal * (1 : Mat d) i k := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, hb, h⟩ := IntermittentField.integral_sobolevPairing_signedGradient d hd cstar hcstar
  refine ⟨min (min a b) (1 / 4), lt_min (lt_min ha hb) (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγb P hP hR
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr
  have hlib := h γ hγ (hab.trans (min_le_right _ _)) M hm hr

  let f : Env d → ℝ → Fin d → Fin d → ℝ := fun ω s i k ↦
    sobolevPairing s (fun Φ ↦ signedGradientPairing ω (testMatrix Φ))
      (fun x ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
        (fun _ ↦ Matrix.single i k (1 : ℝ)) x)
  obtain ⟨b, hb, h⟩ := hlib
  have hmap : M.P.toMeasure = P.map envEquiv := rfl
  have he := ae_inviscidCellMatrix hd hg hcstar.1 one_pos hP hA
  have hsigned := ae_inviscidSolution hd hg hcstar.1 hP hA
  refine ⟨b, ?_, ?_⟩
  · intro i j
    rw [← hb i j, hmap, integral_map_equiv]
    exact integral_congr_ae (he.mono fun ω hω ↦ congrFun (congrFun (hω 0 (-2) 0) i) j)
  · intro s hs hs'
    obtain ⟨hpair, hmean⟩ := h s hs hs'
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hpair, hsigned] with ω hω hS i k
      have h := hω i k
      simp only [testMatrix_eq, isSobolevPairing_eq] at h
      simpa only [signed_eq_at hS, sobolevPairing_eq_lib, cube_eq] using h
    · intro i k
      obtain ⟨hi, hI⟩ := hmean i k
      rw [hmap, integrable_map_equiv] at hi
      rw [hmap, integral_map_equiv] at hI
      have hF : (fun ω ↦ f ω s i k) =ᵐ[P] _ := hsigned.mono fun ω hω ↦ by
        simp only [f, signed_eq_at hω, sobolevPairing_eq_lib, cube_eq]
        rfl
      refine ⟨hi.congr hF.symm, ?_⟩
      simp only [testMatrix_eq, ← cube_eq] at hI
      rw [← cube_eq] at hF
      exact (integral_congr_ae (hF.mono fun ω hω ↦ congrArg (b⁻¹ * ·) hω)).trans hI

/-- t.A(c): the critical negative Sobolev norm of each nonzero loading is infinite. -/
theorem sobolevNegNorm_signedGradient_eq_top (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ᵐ ω ∂P, ∀ ξ : Vec d, ξ ≠ 0 →
        sobolevNegNorm (γ / 2) (fun Φ ↦ signedGradientPairing ω
          (fun x ↦ Matrix.vecMulVec (testMatrix Φ x *ᵥ ξ) ξ)) = ⊤ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, hb, h⟩ := IntermittentField.sobolevNegNorm_signedGradient_eq_top d hd cstar hcstar
  refine ⟨min (min a b) (1 / 4), lt_min (lt_min ha hb) (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγb P hP hR
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr
  have hlib := h γ hγ (hab.trans (min_le_right _ _)) M hm hr

  filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hlib,
    ae_inviscidSolution hd hg hcstar.1 hP hA] with ω hω heq ξ hξ
  rw [signed_eq_at heq]
  exact hω ξ hξ

/-- t.A(d), (e.A.DR): divergence-free flux, the energy defect and its commutator limit. -/
theorem energyMeasure_duchonRobert (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ σ₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        effectiveDiffusivity P ν.1 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀) →
      ∀ μ : Env d → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure P 0 μ →
      ∀ ρ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → (∀ x, ρ (-x) = ρ x) →
        (∀ x, 0 ≤ ρ x) → (∫ x, ρ x) = 1 → tsupport ρ ⊆ Metric.ball 0 1 →
      ∀ᵐ ω ∂P,
        let L := fun Φ ↦ signedGradientPairing ω (testMatrix Φ)
        let u : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun a x ↦
          inviscidSolution 0 (Pi.single a 1) ω (WithLp.ofLp x)
        let k : EuclideanSpace ℝ (Fin d) → Mat d := fun x ↦
          coeffField 0 0 ω (WithLp.ofLp x)
        let g : Fin d → (EuclideanSpace ℝ (Fin d) → Vec d) → EuclideanSpace ℝ (Fin d) → Mat d :=
          fun a ψ x ↦ Matrix.of fun l c ↦ if c = a then ((k x).transpose *ᵥ ψ x) l else 0
        let j : Fin d → (EuclideanSpace ℝ (Fin d) → Vec d) → ℝ := fun a ψ ↦
          sobolevPairing (3 / 4 * γ) L (g a ψ)
        let ρε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε z ↦ ε⁻¹ ^ d * ρ (ε⁻¹ • z)
        let Sε : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun ε a x ↦
          ∫ y, ρε ε (x - y) * u a y
        let gradSε : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → Vec d := fun ε a x l ↦
          fderiv ℝ (Sε ε a) x (EuclideanSpace.single l 1)
        let comm : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → Vec d := fun ε a x l ↦
          j a (fun y ↦ ρε ε (x - y) • Pi.single l 1) - (k x *ᵥ gradSε ε a x) l
        ∀ χ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          tsupport χ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
        let gradχ : EuclideanSpace ℝ (Fin d) → Vec d := fun x l ↦
          fderiv ℝ χ x (EuclideanSpace.single l 1)
        (∀ a : Fin d, IsSobolevPairing (3 / 4 * γ) L (g a gradχ) 0) ∧
        ∀ a b : Fin d,
          (IsSobolevPairing (3 / 4 * γ) L (g a fun x ↦ u b x • gradχ x)
              (j a fun x ↦ u b x • gradχ x) ∧
            IsSobolevPairing (3 / 4 * γ) L (g b fun x ↦ u a x • gradχ x)
              (j b fun x ↦ u a x • gradχ x)) ∧
          (∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ tsupport χ, ∀ c l : Fin d,
            IsSobolevPairing (3 / 4 * γ) L (g c fun y ↦ ρε ε (x - y) • Pi.single l 1)
              (j c fun y ↦ ρε ε (x - y) • Pi.single l 1)) ∧
          σ₀ * (∫ᵛ x, χ (WithLp.toLp 2 x) ∂• μ ω) a b =
            -(1 / 2) * (j a (fun x ↦ u b x • gradχ x) + j b (fun x ↦ u a x • gradχ x)) ∧
          Tendsto (fun ε ↦ (1 / 2) * ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0,
              χ x * (comm ε a x ⬝ᵥ gradSε ε b x + comm ε b x ⬝ᵥ gradSε ε a x))
            (𝓝[>] 0) (𝓝 (σ₀ * (∫ᵛ x, χ (WithLp.toLp 2 x) ∂• μ ω) a b)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, hb, hDR⟩ := IntermittentField.energyMeasure_duchonRobert d hd cstar hcstar
  obtain ⟨c, hc, hcUpper, hFlux⟩ := IntermittentField.sgflux_ae d hd cstar hcstar
  obtain ⟨f, hfpos, hPos⟩ := IntermittentField.sgflux_sigma_pos d hd cstar hcstar
  refine ⟨min (min a b) (min c f), lt_min (lt_min ha hb) (lt_min hc hfpos), ?_, ?_⟩
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (hcUpper.trans (by norm_num)))
  intro γ hγ hγb P hP hR σ₀ hσ μ hμ ρ hρ heven hnonneg hnorm hsupp
  simp only [le_min_iff] at hγb
  have hsmall := hγb.2.1.trans hcUpper
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (by norm_num)⟩
  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ hγb.1.1 M hm hr
  have hm' := (isEnergyMeasure_iff hd hg hcstar.1 one_pos hP 0 μ).1 hμ
  simp only [sigma_eq hd hg hcstar.1 hP] at hσ
  let σ : {v : ℝ // 0 < v} := ⟨σ₀, hPos γ hγ hγb.2.2 M hm hr σ₀ hσ⟩
  have h := hDR γ hγ hγb.1.2 M hm hr σ₀ hσ _ hm' ρ hρ heven hnonneg hnorm hsupp
  have hF := hFlux γ hγ hγb.2.1 M hm hr σ hσ
  filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP h,
    ae_of_lib hd hg hcstar.1 one_pos hP hF, ae_inviscidSolution hd hg hcstar.1 hP hA,
    ae_coeffField hd hg hcstar.1 hP] with ω hω hflux hsol hcoeff
  dsimp only at hω ⊢
  simp only [signed_eq_at hsol, hsol, ← hcoeff, sobolevPairing_eq_lib, cube_eq]
  intro χ hχ hχc hχD
  refine ⟨fun i ↦ ?_, hω χ hχ hχc hχD⟩
  let gradχ : EuclideanSpace ℝ (Fin d) → Vec d := fun x j ↦
    fderiv ℝ χ x (EuclideanSpace.single j 1)
  have ht := IntermittentField.sgflux_ivposTest hχ hχc hχD
  have hgrad : IntermittentField.sgfluxVec gradχ =
      fun x j ↦ fderiv ℝ (fun y : Vec d ↦ χ (WithLp.toLp 2 y)) x (Homogenization.basisVec j) := by
    funext x j
    exact (IntermittentField.sgflux_fderiv_toLp χ (hχ.differentiable (by simp)) x j).symm
  have hadm : IntermittentField.ivbalAdmissible γ (IntermittentField.sgfluxVec gradχ) := by
    rw [hgrad]
    exact IntermittentField.ivbal_grad_admissible γ ht.1 ht.2.1 ht.2.2
  have hzero : IntermittentField.ivbalFlux γ σ (envEquiv ω) (Pi.single i 1)
      (IntermittentField.sgfluxVec gradχ) = 0 := by
    rw [hgrad]
    exact IntermittentField.ivbal_div_free M ⟨hγ, hsmall⟩ σ hflux.1 _ ht.1 ht.2.1 ht.2.2
  have hp := hflux.2 i gradχ hadm
  rw [hzero] at hp
  exact hp

/-- t.B(a), (e.B.moments): the logarithmic moment estimate. -/
theorem log_inviscidStructureFn_sub_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ γB ≤ 1 / 4 ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      4 ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ e' : Vec d, vnorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ (N : ℤ), 2 ≤ N →
        0 < inviscidStructureFn P e' p N ∧ inviscidStructureFn P e' p N < ⊤ ∧
        |Real.log (inviscidStructureFn P e' p N).toReal -
            γ * growthExponent d p * (N - 2) * Real.log 3| ≤
          C * p * Real.sqrt γ + C / blockLength κ γ * γ * growthExponent d p * (N - 2) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, crg, C, hb, hcrg, hC, h⟩ := IntermittentField.log_inviscidStructureFn_sub_le d hd cstar hcstar κ hκ
  refine ⟨min (min a b) (1 / 4), crg, C, lt_min (lt_min ha hb) (by norm_num),
    min_le_right _ _, hcrg, hC, ?_⟩
  intro γ hγ hγb
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  have hlib := h γ hγ (hab.trans (min_le_right _ _))

  refine ⟨hlib.1, ?_⟩
  intro P hP hR e he p hp hp' N hN

  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr

  have hS (e : Vec d) (p : ℝ) (N : ℤ) (hN : 2 ≤ N) :
      IntermittentField.inviscidStructureFn M e p N hN = inviscidStructureFn P e p N :=
    (inviscidStructure_eq hd hg hcstar.1 hP hA e p N hN).symm

  simpa only [hS, blockLength_eq, growthExponent_eq] using
    hlib.2 M hm hr e he p hp hp' N hN

/-- t.B(b), (e.B.joining): the one-sided joining estimate. -/
theorem inviscidStructureFn_joining (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg : ℝ, 0 < γB ∧ γB ≤ 1 / 4 ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      4 ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∃ Cpγ : ℝ, 0 < Cpγ ∧
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ e' : Vec d, vnorm e' = 1 →
      ∀ (N₁ N₂ : ℤ), 2 ≤ N₁ → 2 ≤ N₂ →
        inviscidStructureFn P e' p (N₁ + N₂) ≤
          ENNReal.ofReal (Cpγ * ((N₁ + N₂ : ℝ) + 3) ^ (p * (40 + d + γ))) *
            inviscidStructureFn P e' p N₁ * inviscidStructureFn P e' p N₂ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, crg, hb, hcrg, h⟩ := IntermittentField.inviscidStructureFn_joining d hd cstar hcstar κ hκ
  refine ⟨min (min a b) (1 / 4), crg, lt_min (lt_min ha hb) (by norm_num),
    min_le_right _ _, hcrg, ?_⟩
  intro γ hγ hγb
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  have hlib := h γ hγ (hab.trans (min_le_right _ _))

  refine ⟨hlib.1, ?_⟩
  intro p hp hp'
  obtain ⟨Cp, hCp, h⟩ := hlib.2 p hp hp'
  refine ⟨Cp, hCp, ?_⟩
  intro P hP hR e he N₁ N₂ h₁ h₂

  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr

  have hS (e : Vec d) (p : ℝ) (N : ℤ) (hN : 2 ≤ N) :
      IntermittentField.inviscidStructureFn M e p N hN = inviscidStructureFn P e p N :=
    (inviscidStructure_eq hd hg hcstar.1 hP hA e p N hN).symm

  simpa only [hS] using h M hm hr e he N₁ N₂ h₁ h₂

/-- t.B(c), (e.B.second): the second moment and its exact exponent. -/
theorem inviscidStructureFn_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γB : ℝ, 0 < γB ∧ γB ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∃ cγ Cγ : ℝ, 0 < cγ ∧ 0 < Cγ ∧
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ e' : Vec d, vnorm e' = 1 →
        (∀ (N : ℤ), 2 ≤ N →
          ENNReal.ofReal (cγ * ((N : ℝ) + 2) ^ (-Cγ) * (3 : ℝ) ^ (γ * N)) ≤
              inviscidStructureFn P e' 2 N ∧
            inviscidStructureFn P e' 2 N ≤
              ENNReal.ofReal (Cγ * ((N : ℝ) + 2) ^ Cγ * (3 : ℝ) ^ (γ * N))) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn P e' 2 (k + 2)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 γ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, hb, h⟩ := IntermittentField.inviscidStructureFn_two d hd cstar hcstar
  refine ⟨min (min a b) (1 / 4), lt_min (lt_min ha hb) (by norm_num),
    min_le_right _ _, ?_⟩
  intro γ hγ hγb
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  have hlib := h γ hγ (hab.trans (min_le_right _ _))

  obtain ⟨c, C, hc, hC, h⟩ := hlib
  refine ⟨c, C, hc, hC, ?_⟩
  intro P hP hR e he

  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr

  have hS (e : Vec d) (p : ℝ) (N : ℤ) (hN : 2 ≤ N) :
      IntermittentField.inviscidStructureFn M e p N hN = inviscidStructureFn P e p N :=
    (inviscidStructure_eq hd hg hcstar.1 hP hA e p N hN).symm

  simpa only [hS] using h M hm hr e he

/-- t.B(b), (e.B.xi) and (e.B.bounds): existence, convexity and bounds for the exponents. -/
theorem exists_inviscidExponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ γB ≤ 1 / 4 ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∃ Cpγ : ℝ → ℝ,
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∃ ξ : ℝ → ℝ,
        (∀ e' : Vec d, vnorm e' = 1 → ∀ p : ℝ, 2 ≤ p → p ≤ pstar →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn P e' p (k + 2)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξ p)) ∧
          ∀ (N : ℤ), 2 ≤ N →
            N * ξ p * Real.log 3 - Cpγ p * Real.log (N + 2) ≤
              Real.log (inviscidStructureFn P e' p N).toReal) ∧
        ConvexOn ℝ (Set.Icc 2 pstar) ξ ∧
        MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 pstar) ∧
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar →
          max (p * γ / 2) (γ * growthExponent d p * (1 - C / h)) ≤ ξ p ∧
          ξ p ≤ γ * growthExponent d p * (1 + C / h)) ∧
        ∀ x : ℝ, 0 < x → x ≤ h ^ (-(1 / 2 : ℝ)) →
          ξ (2 + x) - γ * growthExponent d (2 + x) ≤ C * γ * x * h ^ (-(1 / 2 : ℝ)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, crg, C, hb, hcrg, hC, h⟩ := IntermittentField.exists_inviscidExponent d hd cstar hcstar κ hκ
  refine ⟨min (min a b) (1 / 4), crg, C, lt_min (lt_min ha hb) (by norm_num),
    min_le_right _ _, hcrg, hC, ?_⟩
  intro γ hγ hγb
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  have hlib := h γ hγ (hab.trans (min_le_right _ _))

  obtain ⟨h4, Cp, h⟩ := hlib
  refine ⟨h4, Cp, ?_⟩
  intro P hP hR

  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr

  have hS (e : Vec d) (p : ℝ) (N : ℤ) (hN : 2 ≤ N) :
      IntermittentField.inviscidStructureFn M e p N hN = inviscidStructureFn P e p N :=
    (inviscidStructure_eq hd hg hcstar.1 hP hA e p N hN).symm

  simpa only [hS, blockLength_eq, growthExponent_eq, vnorm_eq] using h M hm hr

/-- t.B(d), (e.B.dissipation) and (e.B.mu): the dissipation moments and exponents. -/
theorem dissipationMoment_exponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ γB ≤ 1 / 4 ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∃ Cpγ : ℝ → ℝ,
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ μ : Env d → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure P 0 μ →
      ∀ e' : Vec d, vnorm e' = 1 →
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ (N : ℤ), 2 ≤ N →
          0 < dissipationMoment P μ q N ∧ dissipationMoment P μ q N < ⊤ ∧
          |Real.log (dissipationMoment P μ q N).toReal -
              Real.log (inviscidStructureFn P e' (2 * q) N).toReal + γ * q * N * Real.log 3| ≤
            Cpγ (2 * q) * Real.log (N + 2)) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∃ μq : ℝ,
          Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment P μ q (k + 2)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 μq) ∧
          Tendsto (fun k : ℕ ↦
            Real.logb 3 (inviscidStructureFn P e' (2 * q) (k + 2)).toReal /
              ((k : ℝ) + 2)) atTop (𝓝 (μq + γ * q)) ∧
          |μq - 2 * γ * q * (q - 1) / (d + 2)| ≤ C / h * γ * growthExponent d (2 * q)) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment P μ 1 (k + 2)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 0) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, crg, C, hb, hcrg, hC, h⟩ := IntermittentField.dissipationMoment_exponent d hd cstar hcstar κ hκ
  refine ⟨min (min a b) (1 / 4), crg, C, lt_min (lt_min ha hb) (by norm_num),
    min_le_right _ _, hcrg, hC, ?_⟩
  intro γ hγ hγb
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  have hlib := h γ hγ (hab.trans (min_le_right _ _))

  obtain ⟨h4, Cp, h⟩ := hlib
  refine ⟨h4, Cp, ?_⟩
  intro P hP hR μ hμ e he

  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr

  have hS (e : Vec d) (p : ℝ) (N : ℤ) (hN : 2 ≤ N) :
      IntermittentField.inviscidStructureFn M e p N hN = inviscidStructureFn P e p N :=
    (inviscidStructure_eq hd hg hcstar.1 hP hA e p N hN).symm

  have hD (q : ℝ) (N : ℤ) (hN : 2 ≤ N) :
      IntermittentField.dissipationMoment M (fun ω ↦ μ (envEquiv.symm ω)) q N hN =
        dissipationMoment P μ q N :=
    (dissipationMoment_eq hd hg hcstar.1 one_pos hP μ q N hN).symm

  have hμ' := (isEnergyMeasure_iff hd hg hcstar.1 one_pos hP 0 μ).1 hμ
  simpa only [hS, hD, blockLength_eq, growthExponent_eq] using h M hm hr _ hμ' e he

/-- t.B(e), (e.B.quenched) and (e.B.unrotated): almost-sure bounds and the order-two limit. -/
theorem quenched_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg : ℝ, 0 < γB ∧ γB ≤ 1 / 4 ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ μ : Env d → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure P 0 μ →
      ∀ e' : Vec d, vnorm e' = 1 →
      let B : ℕ → (Fin d → ℤ) → Env d → Mat d := fun N y ω ↦
        inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω
      ∃ ξ μq : ℝ → ℝ,
      (∀ p : ℝ, 2 ≤ p → p ≤ pstar →
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn P e' p (k + 2)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 (ξ p))) ∧
      (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 →
        Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment P μ q (k + 2)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 (μq q))) ∧
      (∀ᵐ ω ∂P,
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          avg (cells d (-(N : ℤ)) (-2)) (fun y ↦ ((B N y ω)ᵀ * B N y ω).trace ^ (p / 2)) ≤
            (3 : ℝ) ^ (N * (ξ p + ε))) ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          avg (cells d (-(N : ℤ)) (-2)) (fun y ↦
            Matrix.trace
              (((volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal)⁻¹ •
              μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ q) ≤
            (3 : ℝ) ^ (N * (μq q + ε))) ∧
      ∀ᵐ ω ∂P, ∀ v : Vec d, vnorm v = 1 →
        Tendsto (fun N : ℕ ↦ Real.logb 3 (avg (cells d (-(N : ℤ)) 0) fun y ↦
          vnorm (B N y ω *ᵥ v) ^ 2) / N) atTop (𝓝 γ) ∧
        (0 < v ⬝ᵥ (μ ω (cube 0 (-2))) *ᵥ v →
          Tendsto (fun N : ℕ ↦ Real.logb 3 (avg (cells d (-(N : ℤ)) (-2)) fun y ↦
            vnorm (B N y ω *ᵥ v) ^ 2) / N) atTop (𝓝 γ)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, crg, hb, hcrg, h⟩ := IntermittentField.quenched_exponents d hd cstar hcstar κ hκ
  refine ⟨min (min a b) (1 / 4), crg, lt_min (lt_min ha hb) (by norm_num),
    min_le_right _ _, hcrg, ?_⟩
  intro γ hγ hγb
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  have hlib := h γ hγ (hab.trans (min_le_right _ _))

  refine ⟨hlib.1, ?_⟩
  intro P hP hR μ hμ e he

  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr

  have hS (e : Vec d) (p : ℝ) (N : ℤ) (hN : 2 ≤ N) :
      IntermittentField.inviscidStructureFn M e p N hN = inviscidStructureFn P e p N :=
    (inviscidStructure_eq hd hg hcstar.1 hP hA e p N hN).symm

  have hD (q : ℝ) (N : ℤ) (hN : 2 ≤ N) :
      IntermittentField.dissipationMoment M (fun ω ↦ μ (envEquiv.symm ω)) q N hN =
        dissipationMoment P μ q N :=
    (dissipationMoment_eq hd hg hcstar.1 one_pos hP μ q N hN).symm

  have hμ' := (isEnergyMeasure_iff hd hg hcstar.1 one_pos hP 0 μ).1 hμ
  obtain ⟨ξ, q, hξ, hq, hu, hv⟩ := hlib.2 M hm hr _ hμ' e he
  refine ⟨ξ, q, ?_, ?_, ?_, ?_⟩
  · simpa only [hS, blockLength_eq] using hξ
  · simpa only [hD, blockLength_eq] using hq
  · filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hu,
      ae_inviscidCellMatrix hd hg hcstar.1 one_pos hP hA] with ω hω hi
    simpa only [avg_eq_cellAvg, hi, cube_eq, latticePt_eq, AnomalousScaling.matInner, Homogenization.matTranspose, blockLength, AnomalousScaling.blockLength,
      MeasurableEquiv.symm_apply_apply] using hω
  · filter_upwards [ae_of_lib hd hg hcstar.1 one_pos hP hv,
      ae_inviscidCellMatrix hd hg hcstar.1 one_pos hP hA] with ω hω hi
    simp only [vnorm_eq, matVecMul_eq, Homogenization.vecDot] at hω
    simpa only [avg_eq_cellAvg, hi, cube_eq, latticePt_eq, MeasurableEquiv.symm_apply_apply,
      dotProduct] using hω

/-- t.B(f): the atomless energy measure, its finite Riesz energy and dimension bound. -/
theorem dimension_energyMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ γB ≤ 1 / 4 ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ μ : Env d → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure P 0 μ →
      ∀ e' : Vec d, vnorm e' = 1 →
      ∀ ξ₄ : ℝ, Tendsto (fun k : ℕ ↦
        Real.logb 3 (inviscidStructureFn P e' 4 (k + 2)).toReal / ((k : ℝ) + 2))
          atTop (𝓝 ξ₄) →
      let δ : ℝ := d + 2 * γ - ξ₄
      d - 4 * γ / (d + 2) - C * γ / blockLength κ γ ≤ δ ∧
      ∀ᵐ ω ∂P,
        let τ : Measure (Vec d) := (SignedMeasure.totalVariation ((μ ω).mapRange
          (Matrix.traceAddMonoidHom (Fin d) ℝ) continuous_id.matrix_trace)).restrict
            (closure (cube 0 (-2)))
        (∀ x : Vec d, τ {x} = 0) ∧
        (∀ α : ℝ, 0 < α → α < δ →
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (vnorm (x - y)) ^ (-α) ∂τ ∂τ < ⊤) ∧
        ∀ E : Set (Vec d), MeasurableSet E → 0 < τ E → ENNReal.ofReal δ ≤ dimH E := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, hf⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨b, crg, C, hb, hcrg, hC, h⟩ := IntermittentField.dimension_energyMeasure d hd cstar hcstar κ hκ
  refine ⟨min (min a b) (1 / 4), crg, C, lt_min (lt_min ha hb) (by norm_num),
    min_le_right _ _, hcrg, hC, ?_⟩
  intro γ hγ hγb
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγb.trans (min_le_right _ _)⟩
  have hab := hγb.trans (min_le_left _ _)
  have hlib := h γ hγ (hab.trans (min_le_right _ _))

  refine ⟨hlib.1, ?_⟩
  intro P hP hR μ hμ e he x hx

  let M := toModel hd hg hcstar.1 one_pos hP
  have hm := isShellModel_toModel hd hg hcstar.1 one_pos hP
  have hr := isRotationInvariant_toModel hd hg hcstar.1 one_pos hP hR
  have hA := hf γ hγ (hab.trans (min_le_left _ _)) M hm hr

  have hS (e : Vec d) (p : ℝ) (N : ℤ) (hN : 2 ≤ N) :
      IntermittentField.inviscidStructureFn M e p N hN = inviscidStructureFn P e p N :=
    (inviscidStructure_eq hd hg hcstar.1 hP hA e p N hN).symm

  have hμ' := (isEnergyMeasure_iff hd hg hcstar.1 one_pos hP 0 μ).1 hμ
  have hx' : Tendsto (fun k : ℕ ↦ Real.logb 3
      (IntermittentField.inviscidStructureFn M e 4 (k + 2) (by omega)).toReal /
      ((k : ℝ) + 2)) atTop (𝓝 x) := by
    simpa only [hS] using hx
  obtain ⟨hδ, hdim⟩ := hlib.2 M hm hr _ hμ' e he x hx'
  refine ⟨hδ, (ae_of_lib hd hg hcstar.1 one_pos hP hdim).mono fun ω hω ↦ ?_⟩
  dsimp only at hω ⊢
  simp only [MeasurableEquiv.symm_apply_apply, ← cube_eq] at hω
  obtain ⟨hn, hE, hd⟩ := hω
  refine ⟨hn, fun α ha hα ↦ ?_, hd⟩
  have he (x y : Vec d) : Homogenization.Book.Ch02.vecNorm (x - y) = vnorm (x - y) := rfl
  simpa only [he] using hE α ha hα

end
end IntermittencyChallenge
end
