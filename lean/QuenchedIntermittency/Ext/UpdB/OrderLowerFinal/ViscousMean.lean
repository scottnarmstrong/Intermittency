module

public import AnomalousScaling.Frozen.Defs.structureFunction
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.GoodCopy
public import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.CellPair
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.Leaf.Sample
import IntermittentField.Frozen.structureFn_eq_structureFunction
import IntermittentField.Genealogy.Descent.Average
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Centres
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.PairMean
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.RootMoments
import QuenchedIntermittency.Ext.Window.DirectionMoment
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Inviscid.Cells.Structure

/-!
# The inequality between the scales at positive viscosity

Section 11, Step 6h(5)–(6) (`12-order.tex:400–402`). `structureFn_le_of_pair_event`: on an event of the pair
with the bound (e.ord6.cell), the conditional means, the likelihood and the average over the centres bound
`𝒮_p(l; n)` by `𝒮_p(0; n)`, up to a small multiple of the running maximum.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Weighted
open IntermittentField QuenchedIntermittency.OrderBlock QuenchedIntermittency.OrderLowerCopy
open QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

/-- Absorption of the probability of the event. -/
private theorem absorb {x y z m β : ℝ≥0∞} (hβ : β ≤ m) (hm : m ≠ ∞) (h : x * m ≤ y + z * m) :
    β * x ≤ y + β * z := by
  rcases le_total x z with hxz | hxz
  · exact (mul_le_mul' le_rfl hxz).trans le_add_self
  by_cases hz : z = ∞
  · rw [hz, top_le_iff] at hxz
    rcases eq_or_ne β 0 with h0 | h0
    · simp [h0]
    · rw [hz, ENNReal.mul_top h0, add_top]; exact le_top
  have h1 : (x - z) * m ≤ y := by
    rw [ENNReal.sub_mul fun _ _ ↦ hm]
    exact tsub_le_iff_right.2 h
  calc β * x ≤ β * (x - z + z) := mul_le_mul' le_rfl le_tsub_add
    _ = β * (x - z) + β * z := mul_add ..
    _ ≤ y + β * z := add_le_add ((mul_comm β _).trans_le ((mul_le_mul' le_rfl hβ).trans h1)) le_rfl

variable {d : ℕ} [NeZero d]

/-- The three pure factors are measurable. -/
private theorem aemeasurable_factor (M : ABKModel d) (CX δcnt ε₀ : ℝ) (h : ℕ) (Tm : Finset ℤ) (l : ℤ)
    (s₀ rs : ℝ) (p : ℝ) (i : Fin 3) :
    AEMeasurable (fun ω ↦ (rootIndex i).eval
      (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h Tm (baseWindow d l) l)
      (rootError M.nu M.gamma (sigmaBar M) (baseWindow d l) l s₀ rs) ω ^ p) M.P.toMeasure := by
  have hc {f : (ℤ → ShellField d) → ℝ≥0∞} (hf : Measurable[completedSigma M] f) :
      AEMeasurable f M.P.toMeasure :=
    NullMeasurable.aemeasurable hf
  refine AEMeasurable.pow_const ?_ p
  fin_cases i
  · have h1 : Measurable[localSigma M (baseWindow d l) l]
        (rootError M.nu M.gamma (sigmaBar M) (baseWindow d l) l s₀ rs ((.plus, true), 0)) :=
      measurable_canonicalError M M.nu_pos M.gamma (baseWindow d l) (Annealed.sigmaBar M _).2 le_rfl _ _ _
    exact (hc (h1.mono (sigmaLE_le_completedSigma M _ _) le_rfl)).congr
      (.of_forall fun ω ↦ (rootIndex_eval_zero ..).symm)
  · exact (hc (measurable_leaf_countExp M CX δcnt ε₀ h Tm (baseWindow d l) l le_rfl)).congr
      (.of_forall fun ω ↦ (rootIndex_eval_one ..).symm)
  · exact aemeasurable_const.congr (.of_forall fun ω ↦ (rootIndex_eval_two ..).symm)

private theorem aemeasurable_maximal (M : ABKModel d) (Cδ : ℝ) {n l : ℤ} (hn : n + 2 ≤ l) {p : ℝ}
    (hp : 0 ≤ p) (a : Fin d) :
    AEMeasurable (fun ω ↦ maximalObservable (sigmaBar M) Cδ n (basisVec a) p (baseWindow d l)
      (coeffField M.nu l ω)) M.P.toMeasure :=
  (measurable_maximalObservable M.nu_pos (sigmaBar M) Cδ (basisVec a) hn hp
    (fun ω ↦ (continuous_coeffField M.nu l ω).matrix_elem) (fun ω ↦ coeffField_add_swap M.nu l ω)
    fun x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField M.nu l)).aemeasurable

private theorem aemeasurable_cells (M : ABKModel d) {n l : ℤ} (hn : n ≤ l - 2) (y : Vec d)
    (hy : cube 0 (l - 2) ⊆ cube y 0) (p : ℝ) (ζ : Vec d) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal (lowCellMoment M.nu_pos 0 y n p (cube 0 (l - 2)) ω ζ))
      M.P.toMeasure := by
  have hS : {z : Fin d → ℤ | latticePt n z ∈ cube (0 : Vec d) (l - 2)} = cellIndex d n (l - 2) := by
    ext z; exact ivcells_mem_cellIndex.symm
  have hc : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ζ) := by
    unfold vecNorm matVecMul
    fun_prop
  unfold lowCellMoment
  refine (gndesc_aemeasurable_cellAvg (hS ▸ finite_cellIndex d n (l - 2)) fun z ↦ ?_).ennreal_ofReal
  have hz : (z : Fin d → ℤ) ∈ cellIndex d n (l - 2) := hS ▸ z.2
  exact (hc.measurable.pow_const p).comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M 0 y
    (cube_isDomain _ n).1.measurableSet ((quenched_cells_subset hn hz).trans hy))

omit [NeZero d] in
/-- The small cubes for the centres in `□_{-2}`. -/
private theorem centre_cubes {k : ℤ} {u : Fin d → ℤ} (hu : latticePt k u ∈ cube (0 : Vec d) (-2)) :
    cube (0 : Vec d) (-1) ⊆ cube (-latticePt k u) 0 ∧ cube (-latticePt k u) 0 ⊆ cube 0 1 := by
  have h := mem_cube_iff_norm_sub_lt.1 hu
  rw [sub_zero] at h
  constructor <;> intro x hx <;> have h1 := mem_cube_iff_norm_sub_lt.1 hx <;>
    refine mem_cube_iff_norm_sub_lt.2 ?_
  · rw [sub_zero] at h1
    rw [sub_neg_eq_add]
    have h2 := norm_add_le x (latticePt k u)
    norm_num at h h1 ⊢
    linarith only [h, h1, h2]
  · rw [sub_neg_eq_add] at h1
    rw [sub_zero]
    have h2 := norm_sub_le (x + latticePt k u) (latticePt k u)
    rw [add_sub_cancel_right] at h2
    norm_num at h h1 ⊢
    linarith only [h, h1, h2]

omit [NeZero d] in
/-- The running maxima in the directions `e_a` and `e'`. -/
private theorem sup_direction_le (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) (hγ : γ ≤ 1 / 256)
    {p : ℝ} (hp : 2 ≤ p) (n l : ℤ) {e' u : Vec d} (he' : vecNorm e' = 1) (hu : vecNorm u = 1) :
    (Finset.Icc (n + 2) l).sup (structureFunction M n u u p) ≤
      ENNReal.ofReal ((d : ℝ) ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e' e' p) := by
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  refine Finset.sup_le fun k hk ↦ ?_
  have hk2 : n + 2 ≤ k := (Finset.mem_Icc.1 hk).1
  rw [← structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ0, hγ⟩ M hM hR n u u hu hu p hp k hk2]
  refine (qwindow_structureFn_direction_le_of_one_le hd hcstar M hM hR (one_le_two.trans hp) hk2 he'
    hu).trans (mul_le_mul' le_rfl ?_)
  rw [structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ0, hγ⟩ M hM hR n e' e' he' he' p hp k hk2]
  exact Finset.le_sup (f := structureFunction M n e' e' p) hk

/-- **The inequality at positive viscosity** (`12-order.tex:400–402`). -/
theorem structureFn_le_of_pair_event (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) (hγ : γ ≤ 1 / 256)
    {jd : ℕ} (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {n l : ℤ} (hn : n + 2 ≤ l)
    (hl : l + jd + 4 ≤ -1) {p : ℝ} (hp : 2 ≤ p) (r : ℕ) {I : Finset ℤ} (hI : ∀ k ∈ I, l < k)
    (K δch t : ℝ) {A : Set (ℤ → ShellField d)} (hA : MeasurableSet A)
    (hAL : A ⊆ likelihoodEvent M cstar r I K δch) {Cδ CX δcnt ε₀ s₀ rs : ℝ} {h : ℕ} {Tm : Finset ℤ}
    {Ψ : Fin 3 → Fin d → (ℤ → ShellField d) → ℝ≥0∞}
    (hΞ : ∀ i, Measurable[outsideSigma M (baseWindow d l)] fun ω ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω)
    {B b : Fin 3 → ℝ≥0∞}
    (hcond : ∀ i a, ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M (baseWindow d l)) (completedLaw M)
      (fun η ↦ (rootIndex i).eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h Tm (baseWindow d l) l)
          (rootError M.nu M.gamma (sigmaBar M) (baseWindow d l) l s₀ rs) η ^ p *
        maximalObservable (sigmaBar M) Cδ n (basisVec a) p (baseWindow d l) (coeffField M.nu l η)) ω ≤
      B i * (Finset.Icc (n + 2) l).sup (structureFunction M n (basisVec a) (basisVec a) p) * Ψ i a ω)
    (hsmall : (∑ i, b i * B i) * (100 * d ^ 2) * ENNReal.ofReal ((d : ℝ) ^ p) ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2))) {K₀ : ℝ≥0∞} {β : ℝ} :
    let μ := tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))
    let E := (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹'
      copyGoodEvent M jd l t fun i ω ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω :
        Set ((ℤ → ShellField d) × (ℤ → ShellField d)))
    let L := cgf (truncatedStrain (d := d) cstar r) (ShellField.zeroShellLaw M.P).toMeasure
    β ≤ μ.real E →
    (∀ y : Vec d, cube (0 : Vec d) (-1) ⊆ cube y 0 → cube y 0 ⊆ cube 0 1 → ∀ᵐ q ∂μ, q ∈ E →
      ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p (cube 0 (l - 2)) q.2
          (growthDirection M y (l + jd + 4) q.1)) ≤
        K₀ * ENNReal.ofReal (lowCellMoment M.nu_pos 0 y n p (cube 0 (l - 2)) q.2 (basisVec 0)) +
        ∑ i, b i * ((rootIndex i).eval
            (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h Tm (baseWindow d l) l)
            (rootError M.nu M.gamma (sigmaBar M) (baseWindow d l) l s₀ rs) q.2 ^ p *
              rootMaximal M Cδ n p l q.2)) →
    ∀ e' : Vec d, vecNorm e' = 1 →
    ENNReal.ofReal β * (ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * structureFn M e' p l n hn) ≤
      K₀ * ENNReal.ofReal (Real.exp ((K * deriv L K - L K + δch) * I.card)) *
          (ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * structureFn M e' p 0 n (by omega)) +
        ENNReal.ofReal β * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) *
          (Finset.Icc (n + 2) l).sup (structureFunction M n e' e' p)) := by
  intro μ E L hβ hpt e' he'
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have he (a : Fin d) : vecNorm (basisVec a : Vec d) = 1 := by
    simp [vecNorm, EuclideanSpace.norm_eq, basisVec_apply]
  have hsub (k : ℤ) (hk : k ≤ -1) (u : Fin d → ℤ) (hu : latticePt (l - 2) u ∈ cube (0 : Vec d) (-2)) :
      cube 0 k ⊆ cube (-latticePt (l - 2) u) 0 :=
    (TwoLevel.chainA_cube_subset _ hk).trans (centre_cubes hu).1
  obtain ⟨u, hu, hcent⟩ := exists_centre_lintegral_le hd hcstar M hM hR (n := n) (k := l - 2) (by omega)
    (by omega) (hsub _ (by omega)) p (basisVec 0)
  have hF := aemeasurable_cells M (n := n) (l := l) (by omega) _ (hsub _ (by omega) u hu) p (basisVec 0)
  have hprob : IsProbabilityMeasure (shellTilt M cstar r 0 I K) :=
    (shellTilt_spec cstar hcstar.1 M hM r 0 I K).1
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tiltCopyLaw M cstar r 0 K _ hI
  have hcond' := fun i a ↦ (hcond i a).mono fun ω hω ↦ hω.trans (mul_le_mul' (mul_le_mul' le_rfl
    (sup_direction_le hd hcstar M hM hR hγ hp n l he' (he a))) le_rfl)
  have h1 := tiltCopyLaw_mean_le_of_likelihood M cstar r K hcstar.1 hM hjd hI hA δch t hAL hΞ
    (measurable_growthDirection M (hsub (l + jd + 4) hl u hu)) (vecNorm_growthDirection M _ _)
    (measurable_lowCellMoment_root M hn p)
    (fun x hx ↦ structureFn_le_lintegral_lowCellMoment hd hcstar M hM hR hn hp he' hx) hF
    (aemeasurable_factor M CX δcnt ε₀ h Tm l s₀ rs p) (aemeasurable_maximal M Cδ hn hp0) hcond'
    (hpt _ (centre_cubes hu).1 (centre_cubes hu).2)
  have h3 := hcent.trans
    (lintegral_lowCellMoment_le_structureFn hd hcstar M hM hR (n := n) (l := 0) (by omega) hp he' (he 0))
  refine absorb ((ENNReal.ofReal_le_ofReal hβ).trans_eq (ofReal_measureReal (measure_ne_top μ E)))
    (measure_ne_top μ E) (h1.trans (add_le_add ?_ ?_))
  · rw [mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h3)
  · rw [← mul_assoc]
    exact mul_le_mul' (mul_le_mul' hsmall le_rfl) le_rfl

end QuenchedIntermittency.OrderLowerFinal
