module
public import QuenchedIntermittencyChallenges.AS.Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Sigma
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import LagrangianIntermittency.Frozen.Defs.dissipation
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Model.Core.Facts

/-! # Cell matrices, energies and the inviscid limit -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section

namespace Bridge

open Homogenization (volumeAverage volumeAverageMat)
open AnomalousScaling (cube_isDomain coeffField_isUniformlyElliptic)

variable {d : ℕ} {P : Measure (Env d)} {γ cstar ν : ℝ}

/-- Compare both representatives on the compact cube after identifying the coefficients. -/
private theorem solution_components_ae [NeZero d] {ω : Env d} {v : ℝ} (hv : 0 < v)
    (m : ℤ) (ξ : Vec d)
    (ha : (AnomalousScaling.coeffField v m (envEquiv ω) : Vec d → Mat d) = coeffField v m ω) :
    let U := AnomalousScaling.cube (0 : Vec d) m
    let hU := cube_isDomain (0 : Vec d) m
    let a := AnomalousScaling.coeffField v m (envEquiv ω)
    let hEll := coeffField_isUniformlyElliptic hv m (envEquiv ω) hU.2.1
    let s := solution (cube 0 m) (coeffField v m ω) ξ
    (s.1 =ᵐ[volume.restrict (cube 0 m)] AnomalousScaling.TwoLevel.solutionFun U hU a hEll ξ 0) ∧
    (s.2 =ᵐ[volume.restrict (cube 0 m)] AnomalousScaling.solutionGrad U hU a hEll ξ 0) := by
  dsimp only
  rw [cube_eq, ← ha]
  have hU := cube_isDomain (0 : Vec d) m
  have hEll := coeffField_isUniformlyElliptic hv m (envEquiv ω) hU.2.1
  exact IsSolution.ae_eq hU hEll (isSolution_solution hU hEll ξ)

private theorem average_eq_volumeAverage (Q : Set (Vec d)) (f : Vec d → ℝ) :
    (⨍ x in Q, f x) = volumeAverage Q f := by
  rw [setAverage_eq]
  rfl

private theorem avg_eq_cellAvg (n k : ℤ) (f : (Fin d → ℤ) → ℝ) :
    avg (cells d n k) f = AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n k)
      (fun z ↦ f z) := by
  rw [cells_eq, avg, AnomalousScaling.cellAvg, Nat.card_coe_set_eq, finsum_set_coe_eq_finsum_mem]

/-- Restricting the right-hand limit at zero to the positive subtype preserves convergence. -/
private theorem tendsto_positive_iff {α : Type*} {f : ℝ → α}
    {g : {v : ℝ // 0 < v} → α} {l : Filter α} (h : ∀ v, f v.1 = g v) :
    Tendsto f (𝓝[>] 0) l ↔ Tendsto g (comap Subtype.val (𝓝[>] 0)) l := by
  have hm : map (Subtype.val : {v : ℝ // 0 < v} → ℝ)
      (comap Subtype.val (𝓝[>] 0)) = 𝓝[>] 0 := by
    apply map_comap_of_mem
    rw [Subtype.range_val_subtype]
    exact self_mem_nhdsWithin
  have hg : g = f ∘ Subtype.val := funext fun v ↦ (h v).symm
  rw [hg, ← tendsto_map'_iff, hm]

section
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

/-! ### C2. Gradients, cell matrices, energies -/

theorem ae_gradMatrix [NeZero d] : ∀ᵐ ω ∂P, ∀ m : ℤ, gradMatrix ν m ω =ᵐ[volume.restrict (cube 0 m)]
    IntermittentField.gradMatrix hν m (envEquiv ω) := by
  filter_upwards [ae_coeffField hd hγ hc hP] with ω hω m
  have h (k : Fin d) :=
    (solution_components_ae hν m (Pi.single k 1) (funext (hω ν m))).2
  filter_upwards [ae_all_iff.2 h] with x hx
  ext i k
  exact congrFun (hx k) i

theorem ae_cellMatrix [NeZero d] : ∀ᵐ ω ∂P, ∀ (m : ℤ) (Q : Set (Vec d)), Q ⊆ cube 0 m →
    cellMatrix ν m Q ω = IntermittentField.cubeMatrix hν m 0 Q (envEquiv ω) := by
  filter_upwards [ae_gradMatrix hd hγ hc hν hP] with ω hω m Q hQ
  have hgrad := (hω m).filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))
  ext i k
  refine (average_congr (hgrad.mono fun x hx ↦ congrFun (congrFun hx i) k)).trans ?_
  rw [average_eq_volumeAverage]
  rfl

theorem ae_energyTensor : ∀ᵐ ω ∂P, ∀ (m : ℤ) (Q : Set (Vec d)), Q ⊆ cube 0 m →
    energyTensor P ν m Q ω =
      IntermittentField.energyTensor (toModel hd hγ hc hν hP) m Q (envEquiv ω) := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [ae_gradMatrix hd hγ hc hν hP] with ω hω m Q hQ
  unfold energyTensor IntermittentField.energyTensor
  rw [effectiveDiffusivity_eq hd hγ hc hν hP]
  congr 1
  ext i k
  have hgrad := (hω m).filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))
  unfold volumeAverageMat
  rw [← average_eq_volumeAverage]
  apply average_congr
  filter_upwards [hgrad] with x hx
  rw [hx]
  rfl

theorem ae_dissipation : ∀ᵐ ω ∂P, ∀ (m : ℤ) (Q : Set (Vec d)) (ξ : Vec d), Q ⊆ cube 0 m →
    dissipation ν m Q ξ ω =
      LagrangianIntermittency.dissipation (toModel hd hγ hc hν hP) m Q ξ (envEquiv ω) := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [ae_coeffField hd hγ hc hP] with ω hω m Q ξ hQ
  have hgrad := (solution_components_ae hν m ξ (funext (hω ν m))).2
  have hQgrad := hgrad.filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))
  unfold dissipation LagrangianIntermittency.dissipation
  rw [← average_eq_volumeAverage]
  apply average_congr
  filter_upwards [hQgrad] with x hx
  rw [hx]
  congr 1
  exact Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq _

theorem structureFn_eq (e' : Vec d) (p : ℝ) (m n : ℤ) (hl : n + 2 ≤ m) : structureFn P ν e' p m n =
    IntermittentField.structureFn (toModel hd hγ hc hν hP) e' p m n hl := by
  have : NeZero d := ⟨by omega⟩
  have hmap : (toModel hd hγ hc hν hP).P.toMeasure = P.map envEquiv := rfl
  unfold structureFn IntermittentField.structureFn
  rw [hmap, lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [ae_cellMatrix hd hγ hc hν hP] with ω hω
  rw [avg_eq_cellAvg]
  congr 1
  unfold AnomalousScaling.cellAvg
  congr 1
  apply finsum_congr
  intro z
  dsimp only
  have hz : (z : Fin d → ℤ) - 0 ∈ AnomalousScaling.cellIndex d n (m - 2) := by
    simpa only [sub_zero] using z.2
  have hzero : (3 : ℝ) ^ n • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    ext i
    simp
  have hQ : cube (latticePt n z) n ⊆ cube (0 : Vec d) m := by
    rw [cube_eq, cube_eq, ← hzero]
    exact AnomalousScaling.cell_subset_cube hl hz
  rw [hω m _ hQ, cube_eq]
  -- The AZ characterization identifies each column by testing the corresponding basis vector.
  have hmat := (AnomalousScaling.eq_cellMatrix_iff hν hl hz (envEquiv ω) _).1 rfl
  have heq : IntermittentField.cubeMatrix hν m 0 (AnomalousScaling.cube (latticePt n z) n)
      (envEquiv ω) = AnomalousScaling.cellMatrix hν hl hz (envEquiv ω) := by
    ext i k
    have hk := hmat (Pi.single k 1)
    change AnomalousScaling.cellMatrix hν hl hz (envEquiv ω) *ᵥ Pi.single k 1 = _ at hk
    rw [Matrix.mulVec_single_one, hzero] at hk
    exact (congrFun hk i).symm
  rw [heq]
  rfl

omit hd hγ hc hν hP in
theorem height_eq (ν γ cstar : ℝ) {m l : ℤ} (hl : l ≤ m - 2) :
    height ν γ cstar m l = IntermittentField.height ν γ cstar m l := by
  unfold height IntermittentField.height AnomalousScaling.tau
  have hn : (0 : ℤ) ≤ m - l - 2 := by omega
  have hcast : ((m - l - 2).toNat : ℝ) = (m : ℝ) - l - 2 := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [hcast]
  rfl

/-! ### C3. The inviscid limit -/

omit hν in
theorem ae_isInviscidLimit_iff [NeZero d] : ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d) (u : Vec d → ℝ),
    IsInviscidLimit m ξ ω u ↔ IntermittentField.IsInviscidLimit m ξ (envEquiv ω) u := by
  filter_upwards [ae_coeffField hd hγ hc hP] with ω hω m ξ u
  unfold IsInviscidLimit IntermittentField.IsInviscidLimit
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [cube_eq]
    rfl
  · apply tendsto_positive_iff
    intro v
    have hμ : volume.restrict (cube (0 : Vec d) m) =
        volume.restrict (AnomalousScaling.cube (0 : Vec d) m) :=
      congrArg volume.restrict (cube_eq 0 m)
    rw [← hμ]
    apply eLpNorm_congr_ae
    filter_upwards [(solution_components_ae v.2 m ξ (funext (hω v.1 m))).1] with x hx
    rw [hx]

/-- The hypothesis is Theorem 3.1(a) (`existsUnique_isInviscidLimit`, `γ ≤ γ_A`). -/
theorem ae_inviscidCellMatrix [NeZero d] (hA : ∀ᵐ ω ∂(toModel hd hγ hc hν hP).P.toMeasure,
      ∀ (m : ℤ) (ξ : Vec d), ∃! u, IntermittentField.IsInviscidLimit m ξ ω u) :
    ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d),
      inviscidCellMatrix m c n ω = IntermittentField.inviscidCellMatrix m c n (envEquiv ω) := by
  filter_upwards [ae_isInviscidLimit_iff hd hγ hc hP, ae_of_lib hd hγ hc hν hP hA]
    with ω hω hAω m n c
  have hsol (ξ : Vec d) :
      inviscidSolution m ξ ω = IntermittentField.inviscidSolution m ξ (envEquiv ω) := by
    have hex := hAω m ξ
    have hε : IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) :=
      Classical.epsilon_spec ⟨Classical.choose hex,
        (hω m ξ _).2 (Classical.choose_spec hex).1⟩
    rw [IntermittentField.inviscidSolution, dite_eq_left hex]
    exact (Classical.choose_spec hex).2 _ ((hω m ξ _).1 hε)
  ext i k
  unfold inviscidCellMatrix IntermittentField.inviscidCellMatrix
  simp only [Matrix.of_apply, hsol, cube_eq, average_eq_volumeAverage]

theorem isEnergyMeasure_iff (m : ℤ) (μ : Env d → VectorMeasure (Vec d) (Mat d)) :
    IsEnergyMeasure P m μ ↔ IntermittentField.IsEnergyMeasure (toModel hd hγ hc hν hP) m
      (fun ω ↦ μ (envEquiv.symm ω)) := by
  have : NeZero d := ⟨by omega⟩
  have hmap : (toModel hd hγ hc hν hP).P.toMeasure = P.map envEquiv := rfl
  unfold IsEnergyMeasure IntermittentField.IsEnergyMeasure
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [cube_eq]
    constructor
    · intro h ω
      exact h (envEquiv.symm ω)
    · intro h ω E hE
      simpa only [MeasurableEquiv.symm_apply_apply] using h (envEquiv ω) E hE
  · constructor
    · intro h E hE
      exact (h E hE).comp envEquiv.symm.measurable
    · intro h E hE
      have hcomp : (fun ω : Env d ↦ μ (envEquiv.symm (envEquiv ω)) E) =
          fun ω ↦ μ ω E := funext fun ω ↦ by rw [MeasurableEquiv.symm_apply_apply]
      rw [← hcomp]
      exact (h E hE).comp envEquiv.measurable
  · rw [← cube_eq (0 : Vec d) m]
    refine forall_congr' fun f ↦ imp_congr_right fun _ ↦
      forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
    apply tendsto_positive_iff
    intro v
    rw [hmap, lintegral_map_equiv]
    apply lintegral_congr_ae
    filter_upwards [ae_gradMatrix hd hγ hc v.2 hP] with ω hω
    have hM : {toModel hd hγ hc hν hP with nu := v.1, nu_pos := v.2} =
        toModel hd hγ hc v.2 hP := rfl
    rw [MeasurableEquiv.symm_apply_apply, effectiveDiffusivity_eq hd hγ hc v.2 hP, hM]
    have hInt : (Matrix.of fun i k ↦
        ∫ x in cube 0 m, f x * ((gradMatrix v.1 m ω x)ᵀ * gradMatrix v.1 m ω x) i k) =
        Matrix.of fun i k ↦ ∫ x in cube 0 m, f x *
          ((IntermittentField.gradMatrix v.2 m (envEquiv ω) x)ᵀ *
            IntermittentField.gradMatrix v.2 m (envEquiv ω) x) i k := by
      ext i k
      apply integral_congr_ae
      filter_upwards [hω m] with x hx
      rw [hx]
    rw [hInt]
    rfl

theorem dissipationMoment_eq (μ : Env d → VectorMeasure (Vec d) (Mat d)) (q : ℝ) (N : ℤ)
    (hN : 2 ≤ N) : dissipationMoment P μ q N = IntermittentField.dissipationMoment
      (toModel hd hγ hc hν hP) (fun ω ↦ μ (envEquiv.symm ω)) q N hN := by
  have hmap : (toModel hd hγ hc hν hP).P.toMeasure = P.map envEquiv := rfl
  unfold dissipationMoment IntermittentField.dissipationMoment
  rw [hmap, lintegral_map_equiv]
  apply lintegral_congr
  intro ω
  rw [avg_eq_cellAvg]
  simp only [MeasurableEquiv.symm_apply_apply, cube_eq]
  rfl

end

/-- A nonnegative viscosity sequence has a subsequence that is strictly positive
throughout or zero throughout. -/
theorem exists_strictMono_viscosity_subseq (ν : ℕ → ℝ) (hν : ∀ N, 0 ≤ ν N) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ((∀ N, 0 < ν (k N)) ∨ ∀ N, ν (k N) = 0) := by
  obtain ⟨k, hk⟩ := Nat.exists_subseq_of_forall_mem_union
    (s := {v | 0 < v}) (t := {v | v = 0}) ν
    (fun N ↦ (eq_or_lt_of_le (hν N)).elim (fun h ↦ Or.inr h.symm) Or.inl)
  exact ⟨k, k.strictMono, hk⟩

end Bridge

end
end IntermittencyChallenge
end
