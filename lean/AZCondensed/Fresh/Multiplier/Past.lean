module

public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.sigmaLE
public import Homogenization.CoarseGraining.Definitions
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AZCondensed.Fresh.Multiplier.Conditional
import AZCondensed.Model.Law.Completion
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Metrizable.Basic

/-! The averaged fresh tensor is independent of the completed past. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Fresh.Multiplier

variable {d : ℕ}

private theorem freshTensor_congr_shells (M : ABKModel d) (z : Vec d) (m : ℤ)
    (g : ℕ) {ω ω' : ℤ → ShellField d}
    (h : ∀ k ∈ Finset.Ioc (m - (g : ℤ)) m, ω k = ω' k) :
    freshTensor M z m g ω = freshTensor M z m g ω' := by
  have he : ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω =
      ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω' := by
    apply ShellField.ext
    intro x
    simp only [ShellField.sum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ congrArg (fun j : ShellField d ↦ j x) (h k hk)
  have hsol (ξ : Vec d) :
      freshSolutionZeroTrace M z m g ω ξ = freshSolutionZeroTrace M z m g ω' ξ := by
    unfold freshSolutionZeroTrace
    dsimp only
    congr 1
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x ↦ congrArg (fun j : ShellField d ↦ matVecMul (j x) ξ) he
  funext x i j
  unfold freshTensor
  rw [hsol]

private theorem exists_measurable_fresh_version {V : Type*} [MeasurableSpace V]
    (M : ABKModel d) (L : ℤ) {X : (ℤ → ShellField d) → V}
    (hX : AEMeasurable X M.P.toMeasure)
    (hdep : ∀ ω ω', (∀ k : ℤ, L < k → ω k = ω' k) → X ω = X ω') :
    ∃ Y : (ℤ → ShellField d) → V,
      Measurable[Cutoff.shellIndexSigma (Set.Ioi L)] Y ∧ X =ᵐ[M.P.toMeasure] Y := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℤ ↦ ShellField d) (fun k ↦ L < k)
  let F (ω : ℤ → ShellField d) := (e ω).1
  let P (ω : ℤ → ShellField d) := (e ω).2
  let μ := M.P.toMeasure
  have hF : Measurable[Cutoff.shellIndexSigma (Set.Ioi L)] F := by
    let _ := Cutoff.shellIndexSigma (d := d) (Set.Ioi L)
    exact measurable_pi_iff.mpr fun k ↦ Cutoff.measurable_shellCoordinate_shellIndexSigma k.2
  have hP : Measurable[Cutoff.shellIndexSigma (Set.Iic L)] P := by
    let _ := Cutoff.shellIndexSigma (d := d) (Set.Iic L)
    exact measurable_pi_iff.mpr fun k ↦ Cutoff.measurable_shellCoordinate_shellIndexSigma
      (show (k : ℤ) ∈ Set.Iic L from le_of_not_gt k.2)
  have hFm : Measurable F := measurable_fst.comp e.measurable
  have hPm : Measurable P := measurable_snd.comp e.measurable
  have hFP := Cutoff.indepFun_of_measurable_shellIndexSigma_of_disjoint M
    (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_le_of_gt (show L < _ from h₁)) (show _ ≤ L from h₂)) hF hP
  have hmap : μ.map e = (μ.map F).prod (μ.map P) := hFP.map_prod_eq_prod_map_map
    hFm.aemeasurable hPm.aemeasurable
  have he : MeasurePreserving e μ ((μ.map F).prod (μ.map P)) := ⟨e.measurable, hmap⟩
  have hprod :
      (fun z ↦ X (e.symm z)) =ᵐ[(μ.map F).prod (μ.map P)]
        fun z ↦ hX.mk X (e.symm z) :=
    (he.symm e).quasiMeasurePreserving.ae_eq_comp hX.ae_eq_mk
  have hswap := (Measure.measurePreserving_swap (μ := μ.map P) (ν := μ.map F)).quasiMeasurePreserving.ae_eq_comp hprod
  obtain ⟨v, hv⟩ := (Measure.ae_ae_of_ae_prod hswap).exists
  let Y (ω : ℤ → ShellField d) := hX.mk X (e.symm (F ω, v))
  refine ⟨Y, (hX.measurable_mk.comp (e.symm.measurable.comp
    (measurable_id.prodMk measurable_const))).comp hF, ?_⟩
  filter_upwards [ae_eq_comp hFm.aemeasurable hv] with ω hω
  change X (e.symm (F ω, v)) = Y ω at hω
  refine (hdep ω (e.symm (F ω, v)) fun k hk ↦ ?_).trans hω
  have hpair := congrArg Prod.fst (e.apply_symm_apply (F ω, v))
  exact (congrFun hpair ⟨k, hk⟩).symm

section

variable
    (cstar : ℝ)
    (fresh_moments :
      ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
        NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
      (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
      ∀ q : ℝ, 1 ≤ q →
      let L : ℤ := m - g
      let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
        Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
      AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
        B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g))

include fresh_moments in
/-- Proposition 4.5 (fresh past independence). The averaged field depends on the shells above the past cutoff.
Its almost-everywhere measurable version gives independence on the completed probability space. -/
theorem exists_indep_average_fresh_tensor_sigmaLE_of_inputs
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube (0 : Vec d) m → 0 < volume U →
      (∀ x ∈ U, ∀ a ∈ frontier (cube (0 : Vec d) m),
        (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
      let X ω := volumeAverageMat U (freshTensor M 0 m g ω)
      Measurable (α := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure) X ∧
      Indep (sigmaLE M (m - g)) (MeasurableSpace.comap X inferInstance)
        M.P.toMeasure.completion := by
  obtain ⟨_, _, γ₀, _, _, hγ₀, hγ₀max, hm⟩ := fresh_moments
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro γ hγ hγmax M hM hR m g U hU hsub hvol hint X
  let L : ℤ := m - g
  let μ := M.P.toMeasure
  let _ : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hX : AEMeasurable X μ :=
    (hm γ hγ hγmax M hM hR 0 m g U hU hsub hvol hint 1 le_rfl).1.aemeasurable
  obtain ⟨Y, hY, hXY⟩ := exists_measurable_fresh_version M L hX (by
    intro ω ω' h
    exact congrArg (volumeAverageMat U) (freshTensor_congr_shells M 0 m g
      fun k hk ↦ h k (Finset.mem_Ioc.1 hk).1))
  have hind := Cutoff.indep_shellIndexSigma_of_disjoint M
    (I := Set.Iic L) (J := Set.Ioi L)
    (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_lt_of_ge (show _ ≤ L from h₁)) (show L < _ from h₂))
  have hcomp : Indep (sigmaLE M L) (MeasurableSpace.comap Y inferInstance) μ :=
    indep_of_indep_of_le_right (indep_ambientCompletion hind)
      (hY.comap_le.trans le_sup_left)
  have hYm := hY.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl
  have hYm' : Measurable (α := NullMeasurableSpace (ℤ → ShellField d) μ) Y :=
    hYm.mono (fun _ hs ↦ hs.nullMeasurableSet) le_rfl
  have hXm : Measurable (α := NullMeasurableSpace (ℤ → ShellField d) μ) X :=
    hYm'.congr_ae (show Y =ᵐ[μ.completion] X from hXY.symm)
  refine ⟨hXm, (Indep_iff _ _ _).2 fun s t hs ht ↦ ?_⟩
  obtain ⟨B, hB, rfl⟩ := ht
  have hpre : X ⁻¹' B =ᵐ[μ] Y ⁻¹' B := hXY.mono fun _ h ↦
    congrArg (fun A : Mat d ↦ A ∈ B) h
  have hinter : s ∩ X ⁻¹' B =ᵐ[μ] s ∩ Y ⁻¹' B :=
    Filter.EventuallyEqSet.inter Filter.EventuallyEq.rfl hpre
  change μ (s ∩ X ⁻¹' B) = μ s * μ (X ⁻¹' B)
  rw [measure_congr hinter, measure_congr hpre]
  exact (Indep_iff _ _ _).1 hcomp s (Y ⁻¹' B) hs ⟨B, hB, rfl⟩

private theorem sigmaLE_le_shellCompletion (M : ABKModel d) (L : ℤ) :
    sigmaLE M L ≤ (inferInstance :
      MeasurableSpace (NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure)) := by
  unfold sigmaLE
  exact sup_le ((Cutoff.shellIndexSigma_le_borel _).trans fun _ hs ↦ hs.nullMeasurableSet)
    (MeasurableSpace.generateFrom_le fun _ hs ↦ NullMeasurableSet.of_null hs)

include fresh_moments in
/-- Proposition 4.5 (conditional substitution). Conditioning the nonnegative fresh multiplier moment on the
completed past amounts to integrating against the fresh law with the loading fixed. -/
theorem condLExp_fresh_average_rpow_ae_eq_of_inputs
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ) (p : ℝ) (U : Set (Vec d)),
      2 ≤ p → NullMeasurableSet U volume → U ⊆ cube (0 : Vec d) m → 0 < volume U →
      (∀ x ∈ U, ∀ a ∈ frontier (cube (0 : Vec d) m),
        (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
      ∀ η : (ℤ → ShellField d) → Vec d, Measurable[sigmaLE M (m - g)] η →
      let X ω := volumeAverageMat U (freshTensor M 0 m g ω)
      let f (v : Vec d) (A : Mat d) :=
        ENNReal.ofReal (Book.Ch02.vecNorm (matVecMul (matTranspose (1 + A)) v) ^ p)
      condLExp (sigmaLE M (m - g)) M.P.toMeasure.completion
        (fun ω ↦ f (η ω) (X ω)) =ᵐ[M.P.toMeasure.completion]
        fun ω ↦ ∫⁻ y, f (η ω) (X y) ∂M.P.toMeasure.completion := by
  obtain ⟨γ₀, hγ₀, hγ₀max, hind⟩ :=
    exists_indep_average_fresh_tensor_sigmaLE_of_inputs cstar fresh_moments hcstar
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro γ hγ hγmax M hM hR m g p U hp hU hsub hvol hint η hη X f
  obtain ⟨hX, hI⟩ := hind γ hγ hγmax M hM hR m g U hU hsub hvol hint
  have hc : Continuous (fun z : Vec d × Mat d ↦
      matVecMul (matTranspose (1 + z.2)) z.1) :=
    ((continuous_const.add continuous_snd).matrix_transpose).matrix_mulVec continuous_fst
  have hf : Measurable (fun z : Vec d × Mat d ↦ f z.1 z.2) :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp
      (continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hc))).measurable.ennreal_ofReal
  let μ := M.P.toMeasure.completion
  have hμ : IsProbabilityMeasure μ :=
    ⟨show M.P.toMeasure Set.univ = 1 from measure_univ⟩
  exact @condLExp_comp_independent_ae_eq
    (NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure) (Mat d) (Vec d)
    inferInstance inferInstance inferInstance μ hμ (sigmaLE M (m - g))
    (sigmaLE_le_shellCompletion M (m - g)) X hX.aemeasurable η hη hI _ hf

end

end AZCondensed.Fresh.Multiplier
