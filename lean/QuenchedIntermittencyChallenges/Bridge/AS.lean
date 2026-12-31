module
public import QuenchedIntermittencyChallenges.Bridge.Projection
public import QuenchedIntermittencyChallenges.Bridge.Dirichlet
public import QuenchedIntermittencyChallenges.Bridge.Exist

/-! # Transport of AZ structure functions and the Dirichlet solution to compact vocabulary -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

variable {P : Measure (Env d)} {γ cstar ν : ℝ}

theorem isRotationInvariant_toModel (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar)
    (hν : 0 < ν) (hP : IsShellModel P γ cstar) (hR : IsRotationInvariant P) :
    AnomalousScaling.IsRotationInvariant (toModel hd hγ hc hν hP) := by
  intro R hO
  have h0 : Measurable fun ω : Env d ↦ shellEquiv (ω 0) :=
    shellEquiv.measurable.comp (measurable_pi_apply 0)
  have hm : Measurable (AnomalousScaling.conjShell (Homogenization.matTranspose R)) :=
    measurable_conjShell_transpose R
  have hz := toMeasure_shellMarginalLaw hP 0
  refine (congrArg (Measure.map _) hz).trans (Eq.trans ?_ hz.symm)
  rw [Measure.map_map hm h0]
  refine law_eq (hm.comp h0) h0 (Eq.trans ?_ (hR R hO))
  rfl

/-! ### B4. The coefficient field -/

/-- An almost sure statement on the library's sample space, on the compact one. -/
theorem ae_of_lib (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) {p : (ℤ → ShellField d) → Prop}
    (h : ∀ᵐ ω ∂(toModel hd hγ hc hν hP).P.toMeasure, p ω) : ∀ᵐ ω ∂P, p (envEquiv ω) :=
  ae_of_ae_map envEquiv.measurable.aemeasurable h

open Algsuperdiff.Section3

/-- Almost surely, for all `m` and `x`, the series of the shells converges (entrywise). -/
theorem ae_summable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar)
    (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  filter_upwards [ae_of_lib hd hγ hc one_pos hP (Cutoff.ae_lowerTailGood _)] with ω hω m x
  exact Pi.summable.2 fun i ↦ Pi.summable.2 fun k ↦
    summable_entry ⟨envEquiv ω, hω⟩ m x i k

/-- Almost surely, the compact coefficient fields are the library's. -/
theorem ae_coeffField (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar)
    (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (x : Vec d),
      AnomalousScaling.coeffField ν m (envEquiv ω) x = coeffField ν m ω x := by
  filter_upwards [ae_of_lib hd hγ hc one_pos hP (Cutoff.ae_lowerTailGood _)] with ω hω ν m x
  have hs : Summable fun r : ℕ ↦ ω (m - r) x := Pi.summable.2 fun i ↦ Pi.summable.2 fun k ↦
    summable_entry ⟨envEquiv ω, hω⟩ m x i k
  unfold AnomalousScaling.coeffField
  rw [dite_eq_left hω, Cutoff.coefficientCutoff_apply, coeffField]
  congr 1
  ext i k
  rw [Cutoff.cutoff_apply_entry]
  have h1 := (Pi.hasSum.1 (Pi.hasSum.1 hs.hasSum i) k).tsum_eq
  exact h1

/-- The chosen compact solution is a solution. -/
theorem isSolution_solution [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : Vec d → Mat d}
    (ha : AnomalousScaling.IsUniformlyElliptic U a) (ξ : Vec d) :
    IsSolution U a ξ (solution U a ξ) :=
  Classical.epsilon_spec (p := IsSolution U a ξ) ⟨_, isSolution_lib hU ha ξ⟩

/-! ### B6. The observables -/

private theorem rotCell_subset {n m : ℤ} (hm : n + 2 ≤ m)
    {z : Fin d → ℤ} (hz : z ∈ cells d n (m - 2)) (R : Mat d) :
    rotCube R (latticePt n z) n ⊆ rotCube R 0 m := by
  have hscale : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (m - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hpow : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2) * 9 := by
    calc
      (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2 + 2 : ℤ) := by rw [sub_add_cancel]
      _ = (3 : ℝ) ^ (m - 2) * 9 := by
        rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (m - 2) := zpow_pos (by norm_num) _
  apply Set.image_mono
  intro y hy i
  have hyi : |y i - latticePt n z i| < (3 : ℝ) ^ n / 2 := hy i
  have hzi : |latticePt n z i - (0 : Vec d) i| < (3 : ℝ) ^ (m - 2) / 2 := hz i
  calc
    |y i - (0 : Vec d) i| ≤ |y i - latticePt n z i| + |latticePt n z i - (0 : Vec d) i| :=
      abs_sub_le _ _ _
    _ < (3 : ℝ) ^ m / 2 := by rw [hpow]; linarith

/-- Almost surely, the compact solutions in the rotated cubes are the library's, up to null sets. -/
theorem ae_solution [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (e : Vec d) (m : ℤ) (R : Matrix.orthogonalGroup (Fin d) ℝ),
      (solution (rotCube R.1 0 m) (coeffField ν m ω) e).1
          =ᵐ[volume.restrict (AnomalousScaling.rotCube R.1 0 m)]
        AnomalousScaling.TwoLevel.solutionFun (AnomalousScaling.rotCube R.1 0 m)
          (AnomalousScaling.rotCube_isDomain R.2 0 m) (AnomalousScaling.coeffField ν m (envEquiv ω))
          (AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω)
            (AnomalousScaling.rotCube_isDomain R.2 0 m).2.1) e 0 ∧
      (solution (rotCube R.1 0 m) (coeffField ν m ω) e).2
          =ᵐ[volume.restrict (AnomalousScaling.rotCube R.1 0 m)]
        AnomalousScaling.solutionGrad (AnomalousScaling.rotCube R.1 0 m)
          (AnomalousScaling.rotCube_isDomain R.2 0 m) (AnomalousScaling.coeffField ν m (envEquiv ω))
          (AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω)
            (AnomalousScaling.rotCube_isDomain R.2 0 m).2.1) e 0 := by
  filter_upwards [ae_coeffField hd hγ hc hP] with ω hω e m R
  let U := AnomalousScaling.rotCube R.1 0 m
  let a := AnomalousScaling.coeffField ν m (envEquiv ω)
  let s := solution (rotCube R.1 0 m) (coeffField ν m ω) e
  have hU := AnomalousScaling.rotCube_isDomain R.2 0 m
  have ha := AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω) hU.2.1
  have hfield : (a : Vec d → Mat d) = coeffField ν m ω := funext (hω ν m)
  have hdomain : rotCube R.1 0 m = U := rotCube_eq R.1 0 m
  have ha' : AnomalousScaling.IsUniformlyElliptic (rotCube R.1 0 m) (coeffField ν m ω) := by
    rw [hdomain, ← hfield]
    exact ha
  have hs : IsSolution U a e s := by
    rw [hfield, ← hdomain]
    exact isSolution_solution (by simpa only [hdomain] using hU) ha' e
  exact Bridge.IsSolution.ae_eq hU ha hs

/-- Almost surely, the averages over the cells agree. (For `m < n + 2` the cells need not lie in
`R□_m`, where the representatives of `∇u` are compared, and the claim is false.) -/
theorem ae_cellMoment (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ) (R : Matrix.orthogonalGroup (Fin d) ℝ),
      n + 2 ≤ m → (avg (cells d n (m - 2)) fun z ↦
        |(R.1 *ᵥ e') ⬝ᵥ fun i ↦ ⨍ x in rotCube R.1 (latticePt n z) n,
          (solution (rotCube R.1 0 m) (coeffField ν m ω) e).2 x i| ^ p) =
        AnomalousScaling.cellMoment (toModel hd hγ hc hν hP) n e e' p m R (envEquiv ω) := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [ae_solution hd hγ hc hν hP] with ω hω n e e' p m R hm
  have hgrad := (hω e m R).2
  unfold avg AnomalousScaling.cellMoment
  rw [← cells_eq]
  congr 1
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  have hsub : rotCube R.1 (latticePt n z) n ⊆ AnomalousScaling.rotCube R.1 0 m := by
    rw [← rotCube_eq R.1 0 m]
    exact rotCell_subset hm hz R.1
  have hcell := hgrad.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hmean :
      (fun i ↦ ⨍ x in rotCube R.1 (latticePt n z) n,
        (solution (rotCube R.1 0 m) (coeffField ν m ω) e).2 x i) =
        Homogenization.volumeAverageVec (AnomalousScaling.rotCube R.1 (latticePt n z) n)
          (AnomalousScaling.solutionGrad (AnomalousScaling.rotCube R.1 0 m)
            (AnomalousScaling.rotCube_isDomain R.2 0 m) (AnomalousScaling.coeffField ν m (envEquiv ω))
            (AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω)
              (AnomalousScaling.rotCube_isDomain R.2 0 m).2.1) e 0) := by
    funext i
    refine (average_congr (hcell.mono fun x hx ↦ congrFun hx i)).trans ?_
    rw [setAverage_eq, rotCube_eq]
    rfl
  rw [hmean]
  rfl

/-- Almost surely, all the observables `S_{m,R}(p)` agree. -/
theorem ae_rotStructure (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ) (R : Matrix.orthogonalGroup (Fin d) ℝ),
      n + 2 ≤ m → rotStructure ν n e e' p m R ω =
        AnomalousScaling.rotStructure (toModel hd hγ hc hν hP) n e e' p m R (envEquiv ω) := by
  filter_upwards [ae_cellMoment hd hγ hc hν hP] with ω hω n e e' p m R hm
  unfold rotStructure AnomalousScaling.rotStructure
  rw [hω n e e' p m R hm, normalization_eq]

theorem ae_sampleStructure (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ), n + 2 ≤ m →
      sampleStructure ν n e e' p m ω =
        AnomalousScaling.sampleStructure (toModel hd hγ hc hν hP) n e e' p m (envEquiv ω) := by
  filter_upwards [ae_rotStructure hd hγ hc hν hP] with ω h n e e' p m hm
  unfold sampleStructure AnomalousScaling.sampleStructure
  rw [haarO_eq]
  exact lintegral_congr fun R ↦ by rw [h _ _ _ _ _ _ hm]

theorem structureFunction_eq (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) {n m : ℤ} (hm : n + 2 ≤ m) (e e' : Vec d) (p : ℝ) :
    structureFunction P ν n e e' p m =
      AnomalousScaling.structureFunction (toModel hd hγ hc hν hP) n e e' p m := by
  have hlib : ∀ ω, AnomalousScaling.sampleStructure (toModel hd hγ hc hν hP) n e e' p m ω =
      ENNReal.ofReal (AnomalousScaling.normalization e' p)⁻¹ * ∫⁻ R, ENNReal.ofReal
        (AnomalousScaling.cellMoment (toModel hd hγ hc hν hP) n e e' p m R ω)
          ∂AnomalousScaling.haarO d := fun ω ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun R ↦ ?_
    rw [← ENNReal.ofReal_mul]
    · rfl
    · exact inv_nonneg.2 (mul_nonneg (integral_nonneg fun _ ↦ by positivity)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have hmap : (toModel hd hγ hc hν hP).P.toMeasure = P.map envEquiv := rfl
  unfold structureFunction AnomalousScaling.structureFunction
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmap, lintegral_map_equiv]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_sampleStructure hd hγ hc hν hP] with ω h
  rw [h n e e' p m hm, hlib]


/-- Almost surely, for every `ν > 0` and `m`, the Dirichlet problem for `𝐚_m` in a bounded open set
has a solution `(u, ∇u)`, unique up to null sets. -/
theorem dirichlet_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [ae_coeffField hd hγ hcstar hP] with ω hω ν m U ξ hν h1 h2 h3
  have ha : AnomalousScaling.IsUniformlyElliptic U (coeffField ν m ω) := by
    have h := AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω) h2
    rwa [show (⇑(AnomalousScaling.coeffField ν m (envEquiv ω)) : Vec d → Mat d) =
      coeffField ν m ω from funext (hω ν m)] at h
  have hs := isSolution_solution ⟨h1, h2, h3⟩ ha ξ
  have hs' := Bridge.IsSolution.ae_eq ⟨h1, h2, h3⟩ ha hs
  exact ⟨hs, fun s h ↦
    have h' := Bridge.IsSolution.ae_eq ⟨h1, h2, h3⟩ ha h
    ⟨h'.1.trans hs'.1.symm, h'.2.trans hs'.2.symm⟩⟩

end Bridge
end
end IntermittencyChallenge
end
