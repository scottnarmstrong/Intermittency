module

public import MatrixChaos.Energy.Pair.Stretch
public import MatrixChaos.Separable.Restart.Independence
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import Mathlib.Probability.Independence.Integration

/-! # Decorrelation of the energy beyond the separation scale

The two fresh band matrices and the past are jointly independent. Removing the
two stretch factors in sequence leaves the pair expectation at the earlier time.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TopologicalSpace
open scoped NNReal

namespace MatrixChaos.Energy

open Separable

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The chosen fixed-point chaos matrix itself is measurable for the augmented past. -/
theorem measurable_energyPair_sepChaos_past (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) (s : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) :
    Measurable[augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s]
      (sepChaos hX β s z) := by
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨E, hE⟩ := exists_isJointVersion_sepChaos hd hS.le hΩ hne hk₀ hk₀1 hX β
  let 𝓕 := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hm := (stronglyMeasurable_sepChaos_filtration hX hk₀1 β hE.2 s z).measurable
  have he := measurable_sup_nullSets_of_ae_eq (show (𝓕 s) ≤ mΩ from
    (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))).le s)
    (sepChaos hX β s z).measurable hm (hE.2.2 s z).symm
  have hn : (𝓕 s) ⊔ MeasurableSpace.generateFrom {a | MeasurableSet a ∧ P a = 0} = (𝓕 s) := by
    change (_ ⊔ _) ⊔ _ = _ ⊔ _
    rw [sup_assoc, sup_idem]
  rwa [hn] at he

/-- The normalized directional energy is measurable as a function of its matrix. -/
theorem measurable_energyPair_quadratic (σS2 σΩ2 β : ℝ) (s : ℝ≥0) (e : Fin d → ℝ) :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℝ =>
      Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s)) * euclidNorm (A *ᵥ e) ^ 2) := by
  unfold euclidNorm dotProduct mulVec
  fun_prop

omit [IsProbabilityMeasure P] in
private theorem indep_pair_product_integral {𝒢 : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hind : Indep (MeasurableSpace.comap f inferInstance) 𝒢 P)
    (hg : Measurable[𝒢] g) (hf₁ : Integrable f P) (hg₁ : Integrable g P) :
    Integrable (fun ω => g ω * f ω) P ∧
      ∫ ω, g ω * f ω ∂P = (∫ ω, g ω ∂P) * ∫ ω, f ω ∂P := by
  have h : g ⟂ᵢ[P] f := (indep_of_indep_of_le_right hind hg.comap_le).symm
  exact ⟨h.integrable_mul hg₁ hf₁, h.integral_fun_mul_eq_mul_integral
    hg₁.aestronglyMeasurable hf₁.aestronglyMeasurable⟩

/-- For spatially separated fresh bands, their two scalar stretch factors
leave the pair expectation unchanged. -/
theorem integral_energyDensity_pair_eq_of_separated (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (x y : EuclideanSpace ℝ (Fin d))
    (hsep : Real.exp (-(s : ℝ)) ≤ ‖x - y‖) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    (∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ e)) *
      (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω y *ᵥ e)) ∂P) =
    ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) s ω x *ᵥ e)) *
      (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) s ω y *ᵥ e)) ∂P := by
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let z (i : Bool) : EuclideanSpace ℝ (Fin d) := if i then y else x
  let hk₀ := SatisfiesK2.satisfiesK1 hd hk
  let 𝓕 := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  let A (i : Bool) : Ω → Matrix (Fin d) (Fin d) ℝ :=
    sepChaos (isSepNoise_restart hX s hk₀.1) β (t - s) (Real.exp (s : ℝ) • z i)
  let B (i : Bool) : Ω → Matrix (Fin d) (Fin d) ℝ := sepChaos hX β s (z i)
  let v (i : Bool) (ω : Ω) := B i ω *ᵥ e
  let R (i : Bool) (ω : Ω) := pairStretch σS2 σΩ2 β (t - s) (A i ω) (v i ω)
  let F (u : ℝ≥0) (i : Bool) (ω : Ω) :=
    e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun r ω p => sepChaos hX β r p ω) u ω (z i) *ᵥ e)
  let m (i : Option Bool) : MeasurableSpace Ω :=
    i.elim (𝓕 s) (fun j => MeasurableSpace.comap (A j) inferInstance)
  have hi : iIndep m P := by
    refine iIndep_of_iIndep_of_le
      (iIndep_sepChaos_spatial_bands_past hX hd hk hk₀1 β s (fun _ : Bool => t)
        (fun _ => hst) (fun i (_ : Unit) => z i) ?_) ?_
    · intro a b hab _ _
      cases a <;> cases b
      · exact (hab rfl).elim
      · exact hsep
      · simpa only [z, Bool.false_eq_true, ite_false, ite_true, norm_sub_rev] using hsep
      · exact (hab rfl).elim
    · intro i
      cases i with
      | none => exact le_rfl
      | some j =>
        let A' (ω : Ω) (_ : Unit) := A j ω
        have hA' : Measurable[MeasurableSpace.comap A' inferInstance] A' :=
          Measurable.of_comap_le le_rfl
        exact ((measurable_pi_apply ()).comp hA').comap_le
  have hm (i : Option Bool) : m i ≤ mΩ := by
    cases i with
    | none => exact (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))).le _
    | some j => exact (sepChaos _ _ _ _).measurable.comap_le
  have hi' (a b : Bool) (hab : a ≠ b) : Indep (m (some a)) ((𝓕 s) ⊔ m (some b)) P := by
    have hdis : Disjoint ({some a} : Set (Option Bool)) {none, some b} := by
      simp [hab]
    refine indep_of_indep_of_le (indep_iSup_of_disjoint hm hi hdis)
      (le_iSup₂_of_le (some a) (by simp) le_rfl) (sup_le ?_ ?_)
    · exact le_iSup₂_of_le none (by simp) le_rfl
    · exact le_iSup₂_of_le (some b) (by simp) le_rfl
  have hB (i : Bool) : Measurable[(𝓕 s)] (B i) :=
    measurable_energyPair_sepChaos_past hd hS hΩ hk₀ hk₀1 hX β s (z i)
  have hv (i : Bool) : Measurable[(𝓕 s)] (v i) := by
    have hc : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M *ᵥ e) := by
      unfold mulVec dotProduct
      fun_prop
    exact hc.measurable.comp (hB i)
  have hB₀ (i : Bool) : ∀ᵐ ω ∂P, v i ω ≠ 0 := by
    have he₀ : e ≠ 0 := by
      intro hz
      simp [hz] at he
    filter_upwards [sepChaos_ae_det_ne_zero hd hS hΩ hk₀ hk₀1 hX β s (z i)] with ω hω hzero
    change (B i ω).det ≠ 0 at hω
    change B i ω *ᵥ e = 0 at hzero
    exact he₀ (mulVec_injective_of_det_ne_zero hω (hzero.trans (mulVec_zero (B i ω)).symm))
  have hF (i : Bool) : Measurable[(𝓕 s)] (F s i) := by
    simp_rw [F, energyDensity_quadratic_eq]
    exact (measurable_energyPair_quadratic σS2 σΩ2 β s e).comp (hB i)
  let space (a : Bool) := if a then 𝓕 s else (𝓕 s) ⊔ m (some true)
  have hR (a : Bool) (h𝒜 : space a ≤ mΩ) (hle : (𝓕 s) ≤ space a)
      (hind : Indep (m (some a)) (space a) P) :
      Indep (MeasurableSpace.comap (R a) inferInstance) (space a) P ∧ Integrable (R a) P ∧
        ∫ ω, R a ω ∂P = 1 :=
    pairStretch_indep_integral hd hS hΩ (hX.isSlBrownian_apply hk₀1 (z a)) β (t - s)
      (identDistrib_sepChaos_band hX hk₀ hk₀1 (hX.isSlBrownian_apply hk₀1 (z a)) β s t (z a))
      h𝒜 hind ((hv a).mono hle le_rfl) (hB₀ a)
  obtain ⟨hRy, hIry, hry⟩ := hR true (hm none) le_rfl
    (indep_of_indep_of_le_right (hi' true false (by decide)) le_sup_left)
  obtain ⟨hRx, hIrx, hrx⟩ := hR false (sup_le (hm none) (hm (some true))) le_sup_left
    (hi' false true (by decide))
  let p (ω : Ω) := F s false ω * F s true ω
  have hp : Measurable[(𝓕 s)] p := (hF false).mul (hF true)
  have hip : Integrable p P :=
    (integral_energyDensity_pair_le_moment hd hS hΩ hk₀ hk₀1 hX β s x y he).1
  obtain ⟨hipy, hpy⟩ := indep_pair_product_integral hRy hp hIry hip
  have hmy : Measurable[space false] (R true) := measurable_pairStretch
    (Measurable.of_comap_le (show m (some true) ≤ space false from le_sup_right))
    ((hv true).mono (show (𝓕 s) ≤ space false from le_sup_left) le_rfl) β (t - s)
  have hpx := (indep_pair_product_integral hRx ((hp.mono
    (show (𝓕 s) ≤ space false from le_sup_left) le_rfl).mul hmy) hIrx hipy).2
  simp only [Pi.mul_apply] at hpx
  have hc (i : Bool) : F t i =ᵐ[P] fun ω => F s i ω * R i ω := by
    have hst' : s + (t - s) = t := add_tsub_cancel_of_le hst
    have hc := sepChaos_restart_ae hX hk₀ hk₀1 β s (t - s) (z i)
    rw [hst'] at hc
    filter_upwards [hc, hB₀ i, sepChaos_ae_det_ne_zero hd hS hΩ hk₀ hk₀1
      (isSepNoise_restart hX s hk₀.1) β (t - s) (Real.exp (s : ℝ) • z i)] with ω hω hv₀ hA₀
    simp only [F, energyDensity_quadratic_eq, hω]
    exact energyDensity_pairStretch_mul β hst hA₀ hv₀
  change (∫ ω, F t false ω * F t true ω ∂P) = ∫ ω, p ω ∂P
  calc
    (∫ ω, F t false ω * F t true ω ∂P) =
        ∫ ω, (p ω * R true ω) * R false ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hc false, hc true] with ω hx hy
      rw [hx, hy]
      dsimp only [p]
      ring
    _ = ∫ ω, p ω ∂P := by rw [hpx, hpy, hrx, hry, mul_one, mul_one]

end MatrixChaos.Energy
