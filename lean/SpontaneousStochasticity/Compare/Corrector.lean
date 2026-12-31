module

public import SpontaneousStochasticity.Compare.CoefficientOperator
public import SpontaneousStochasticity.Grad.PotentialSpace

/-! # The two signed comparison correctors at the reference viscosity -/

public section

namespace SpontaneousStochasticity.Compare

open Grad Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The load ±B_tr e as an equivalence class on the shell law. -/
@[expose] noncomputable def comparisonCorrectorLoad
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) (sign : ℝ) (e : Vec d) :
    ShellGradientL2 P :=
  sign • shellBoundedCoefficientOperator K (Lp.const 2 P.toMeasure (HilbertVec.ofVec e))

/-- The signed corrector equation on the full potential space has a unique solution. -/
theorem existsUnique_comparisonCorrector (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1) (e : Vec d) :
    let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
    ∃! F, IsComparisonSolution K sign (comparisonCorrectorLoad K sign e) F := by
  intro K
  obtain ⟨F, hF, _, hu⟩ :=
    existsUnique_clippedUpperBlock_solution_two hP nu m h h0 hd hcont hpsi hzero sign hs
      (comparisonCorrectorLoad K sign e)
  exact ⟨F, hF, hu⟩

/-- The unique signed potential correction of slope e. -/
noncomputable def comparisonCorrector (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1) (e : Vec d) :
    ShellGradientL2 P :=
  Classical.choose (existsUnique_comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e).exists

theorem comparisonCorrector_spec (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1) (e : Vec d) :
    let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
    IsComparisonSolution K sign (comparisonCorrectorLoad K sign e)
      (comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e) :=
  Classical.choose_spec (existsUnique_comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e).exists

/-- The signed stationary gradient is the sum of its slope and correction. -/
@[expose] noncomputable def comparisonGradient (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1) (e : Vec d) :
    ShellGradientL2 P :=
  Lp.const 2 P.toMeasure (HilbertVec.ofVec e) +
    comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e

private theorem comparison_ae_const_add (e : Vec d) (F : ShellGradientL2 P) :
    (⇑(Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F) : ShellSequence d → HilbertVec d)
      =ᵐ[P.toMeasure] fun j => HilbertVec.ofVec e + F j := by
  filter_upwards [Lp.coeFn_add (Lp.const 2 P.toMeasure (HilbertVec.ofVec e)) F,
    Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)] with j h₁ h₂
  rw [h₁, Pi.add_apply, h₂]
  rfl

theorem ae_comparisonCorrectorLoad
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) (sign : ℝ) (e : Vec d) :
    (⇑(comparisonCorrectorLoad K sign e) : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun j => sign • K j (HilbertVec.ofVec e) := by
  let e₀ : ShellGradientL2 P := Lp.const 2 P.toMeasure (HilbertVec.ofVec e)
  filter_upwards [Lp.coeFn_smul sign (shellBoundedCoefficientOperator K e₀),
    ae_shellBoundedCoefficientOperator_apply K e₀,
    Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)] with j h₁ h₂ h₃
  change (sign • shellBoundedCoefficientOperator K e₀ : ShellGradientL2 P) j = _
  rw [h₁, Pi.smul_apply, h₂]
  exact congrArg (fun x => sign • K j x) h₃

private theorem comparison_flux_mem_orthogonal (hP : ShellLaw d gamma cstar P)
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) (sign : ℝ) (e : Vec d)
    {F : ShellGradientL2 P} (hF : IsComparisonSolution K sign (comparisonCorrectorLoad K sign e) F) :
    let G := Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F
    G + sign • shellBoundedCoefficientOperator K G ∈
      (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ := by
  let S := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let e₀ : ShellGradientL2 P := Lp.const 2 P.toMeasure (HilbertVec.ofVec e)
  have he₀ : e₀ ∈ Sᗮ := by
    refine (Submodule.mem_orthogonal' _ _).mpr fun V hV => ?_
    have hi := (Lp.memLp V).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [L2.inner_def]
    calc
      _ = ∫ j, ⟪HilbertVec.ofVec e, V j⟫_ℝ ∂P.toMeasure :=
        integral_congr_ae ((Lp.coeFn_const (p := 2) (μ := P.toMeasure)
          (c := HilbertVec.ofVec e)).mono fun j hj => congrArg (fun x => ⟪x, V j⟫_ℝ) hj)
      _ = 0 := by
        rw [integral_inner hi, integral_eq_zero_of_mem_shellPotentialSpace hP hV, inner_zero_right]
  have hflux := Sᗮ.add_mem he₀ hF.2
  change e₀ + F + sign • shellBoundedCoefficientOperator K (e₀ + F) ∈ Sᗮ
  rw [map_add, smul_add]
  convert hflux using 1
  unfold comparisonCorrectorLoad
  abel

private theorem comparison_flux_ae (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (e : Vec d) (F : ShellGradientL2 P) :
    let κ := clippedUpperBlock P hP nu m h h0 hd psi
    let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
    let G := Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F
    (⇑(G + sign • shellBoundedCoefficientOperator K G) : ShellSequence d → HilbertVec d)
      =ᵐ[P.toMeasure] shellSkewFlux 1 (fun j x => sign • κ j x)
        (fun j => HilbertVec.ofVec e + F j) := by
  intro κ K G
  let M := shellBoundedCoefficientOperator K
  filter_upwards [Lp.coeFn_add G (sign • M G), Lp.coeFn_smul sign (M G),
    ae_shellBoundedCoefficientOperator_apply K G, comparison_ae_const_add e F,
    ae_clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero] with j h₁ h₂ h₃ h₄ h₅
  change (G + sign • M G : ShellGradientL2 P) j = _
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃]
  change G j = _ at h₄
  change K j = shellSkewOperator κ j at h₅
  rw [h₄, h₅, shellSkewFlux, one_smul]
  congr 1
  unfold shellSkewOperator
  rw [matToHilbertOperator_apply, matToHilbertOperator_apply,
    HilbertVec.applyMat_apply, HilbertVec.applyMat_apply, smul_matVecMul]
  exact (map_smul (HilbertVec.ofVecL d) sign _).symm

/-- At the reference diffusivity the constructed potential correction is
the stationary gradient perturbation in the source sense. -/
theorem comparisonCorrector_isShellStationaryGradient (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1) (e : Vec d) :
    let s := (effectiveDiffusivity P hP m nu : ℝ)
    IsShellStationaryGradient P
      (fun j => s • (1 : Mat d) + (s * sign) • clippedUpperBlock P hP nu m h h0 hd psi j 0)
      e (comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e) := by
  intro s
  let F := comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e
  let G := Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F
  let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
  let J := G + sign • shellBoundedCoefficientOperator K G
  let κ := clippedUpperBlock P hP nu m h h0 hd psi
  have hF := comparisonCorrector_spec hP nu m h h0 hd hcont hpsi hzero sign hs e
  refine ⟨hF.1, ?_⟩
  intro g hg ⟨B, hB⟩ φ hφ hc
  let V := (memLp_shellSmoothedGradient (P := P) hg hB (hφ.of_le (by simp)) hc).toLp
    (shellSmoothedGradient g φ)
  have hV : V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ :=
    mem_shellPotentialSpace_generator hg hB hφ hc
  have hJ := comparison_flux_mem_orthogonal hP K sign e hF
  have hz : ⟪J, V⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).mp hJ V hV
  rw [L2.inner_def] at hz
  calc
    _ = ∫ j, s * ⟪J j, V j⟫_ℝ ∂P.toMeasure := by
      apply integral_congr_ae
      filter_upwards [comparison_flux_ae hP nu m h h0 hd hcont hpsi hzero sign e F,
        MemLp.coeFn_toLp (memLp_shellSmoothedGradient (P := P) hg hB (hφ.of_le (by simp)) hc)]
        with j hJ' hV'
      change J j = shellSkewFlux 1 (fun j x => sign • κ j x)
        (fun j => HilbertVec.ofVec e + F j) j at hJ'
      change V j = shellSmoothedGradient g φ j at hV'
      rw [hJ', hV', HilbertVec.inner_def, shellSkewFlux_toVec]
      change vecDot (matVecMul (s • (1 : Mat d) + (s * sign) • κ j 0) (e + (F j).toVec))
        (shellSmoothedGradient g φ j).toVec = _
      rw [show (HilbertVec.ofVec e + F j).toVec = e + (F j).toVec from rfl, one_smul]
      rw [← smul_smul, ← smul_add, smul_matVecMul, vecDot_smul_left]
    _ = 0 := by rw [integral_const_mul, hz, mul_zero]

end SpontaneousStochasticity.Compare
