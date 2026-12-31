module

public import QuenchedIntermittency.Separation.CameronMartin.Shells
import QuenchedIntermittency.Separation.Growth.Symmetric.Remainder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # The symmetric cost of a Cameron–Martin shift (`08-separation.tex:123-128`)

Let `M.P` be the law of `g + r` with `g` Gaussian of law `Mg.P`, and let `F` be the shift of the
shells in `J` with the Cameron–Martin norm `c² |J| E[X²]`. If an event `G` is invariant under the
change of sign of all shells and `G + F ⊆ A`, then `P[A] ≥ E[1_G e^{-L}] e^{-v/2} =
E[1_G cosh L] e^{-v/2} ≥ P[G] e^{-v/2}` with `v = c² |J| E[X²]`, as `L` is odd. -/

public section

open MeasureTheory ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- `E[1_s e^L] = E[1_s cosh L] ≥ P[s]` for an odd `L` and a symmetric event `s`. -/
private theorem qigrowD_measure_le_lintegral_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Ω → Ω} (hσ : MeasurePreserving σ μ μ) {s : Set Ω} (hs : MeasurableSet s)
    (hinv : σ ⁻¹' s = s) {L : Ω → ℝ} (hL : AEMeasurable L μ)
    (hodd : ∀ᵐ ω ∂μ, L (σ ω) = -L ω) :
    μ s ≤ ∫⁻ ω in s, ENNReal.ofReal (Real.exp (L ω)) ∂μ := by
  have hσs := hσ.restrict_preimage hs
  rw [hinv] at hσs
  have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (L ω))) (μ.restrict s) :=
    (Real.measurable_exp.comp_aemeasurable hL.restrict).ennreal_ofReal
  have heq : ∫⁻ ω in s, ENNReal.ofReal (Real.exp (L ω)) ∂μ =
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (-L ω)) ∂μ := by
    conv_lhs => rw [← hσs.map_eq]
    rw [lintegral_map' (by rwa [hσs.map_eq]) hσs.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hodd] with ω h
    rw [h]
  have htwo : 2 * μ s ≤ 2 * ∫⁻ ω in s, ENNReal.ofReal (Real.exp (L ω)) ∂μ := by
    conv_rhs => rw [two_mul]; arg 2; rw [heq]
    rw [← lintegral_add_left' hm, ← setLIntegral_const]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith only [Real.add_one_le_exp (L ω), Real.add_one_le_exp (-L ω)]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 htwo

/-- If a measure preserving map changes the sign of a process, it changes the sign of every
element of its Gaussian space. -/
private theorem qigrowD_odd_of_mem_gaussianSpace {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : T → Ω → ℝ} {σ : Ω → Ω} (hσ : MeasurePreserving σ P P) (hg : ∀ t ω, g t (σ ω) = -g t ω)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) (hYg : hY.toLp Y ∈ qicm_gaussianSpace g P) :
    ∀ᵐ ω ∂P, Y (σ ω) = -Y ω := by
  let Φ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := (Lp.compMeasurePreservingₗᵢ ℝ σ hσ).toContinuousLinearMap
  have hΦ (W : Lp ℝ 2 P) : (Φ W : Ω → ℝ) =ᵐ[P] W ∘ σ := Lp.coeFn_compMeasurePreserving W hσ
  have hle : qicm_gaussianSpace g P ≤ LinearMap.ker (Φ + ContinuousLinearMap.id ℝ _).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Φ + ContinuousLinearMap.id ℝ _).isClosed_ker
    rintro W ⟨t, ht⟩
    change Φ W + W = 0
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (Φ W) W, hΦ W, hσ.quasiMeasurePreserving.ae_eq_comp ht, ht,
      Lp.coeFn_zero ℝ 2 P] with ω h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅, Function.comp_apply, hg, neg_add_cancel]
    rfl
  have h0 : Φ (hY.toLp Y) + hY.toLp Y = 0 := hle hYg
  have hc := hY.coeFn_toLp
  filter_upwards [Lp.coeFn_add (Φ (hY.toLp Y)) (hY.toLp Y), hΦ (hY.toLp Y),
    hσ.quasiMeasurePreserving.ae_eq_comp hc, hc, Lp.coeFn_zero ℝ 2 P] with ω h₁ h₂ h₃ h₄ h₅
  rw [h0, h₅, Pi.add_apply, h₂, h₃, h₄] at h₁
  exact eq_neg_of_add_eq_zero_left h₁.symm

variable {d : ℕ}

/-- **The symmetric cost of the shifted shells** (`08-separation.tex:123-128`). Let `M.P` have a
Gaussian component of law `Mg.P`, let `X` lie in the Gaussian space of the Gaussian shell `0`, with
covariance field `f`, and `F_k = c 3^{γk} f(3^{-k}·) 1_{k ∈ J}`. If `G` is invariant under the
change of sign of all shells and `ω + F ∈ A` for `ω ∈ G`, then
`exp (-c² |J| E[X²] / 2) · M.P G ≤ M.P A`. -/
theorem qigrowD_measure_shellShift_ge {M Mg : ABKModel d}
    (hg : IsCentredGaussianProcess qicm_coord Mg.P.toMeasure)
    {R : Measure (ℤ → ShellField d)} [IsProbabilityMeasure R]
    (hM : M.P.toMeasure = (Mg.P.toMeasure.prod R).map fun p ↦ qicm_addShells p.1 p.2)
    {X : ShellField d → ℝ} (hX : MemLp X 2 (ShellField.zeroShellLaw Mg.P).toMeasure)
    (hXg : hX.toLp X
      ∈ qicm_gaussianSpace qicm_shellCoord (ShellField.zeroShellLaw Mg.P).toMeasure)
    {f : ShellField d}
    (hf : ∀ x i j, f x i j = ∫ g, g x i j * X g ∂(ShellField.zeroShellLaw Mg.P).toMeasure)
    (c : ℝ) (J : Finset ℤ) {G A : Set (ℤ → ShellField d)} (hG : MeasurableSet G)
    (hinv : ShellField.negateSequence ⁻¹' G = G)
    (hsub : ∀ ω ∈ G, qicm_addShells ω (qicm_shellShift Mg.gamma f c J) ∈ A) :
    ENNReal.ofReal (Real.exp (-(c ^ 2 * J.card
        * ∫ g, X g ^ 2 ∂(ShellField.zeroShellLaw Mg.P).toMeasure) / 2)) * M.P.toMeasure G
      ≤ M.P.toMeasure A := by
  obtain ⟨Y, hY, hYg, hv, hF⟩ := qicm_exists_shellShift Mg hg hX hXg hf (-c) J
  rw [neg_sq] at hv
  rw [← hv]
  set P := Mg.P.toMeasure
  set F := qicm_shellShift Mg.gamma f (-c) J
  have hN := ShellField.measurable_negateSequence (d := d)
  have hNP : MeasurePreserving ShellField.negateSequence P P :=
    ⟨hN, congrArg ProbabilityMeasure.toMeasure Mg.J3.negation⟩
  have hNR : MeasurePreserving ShellField.negateSequence R R :=
    ⟨hN, qigrowD_map_negateSequence_remainder hg hM⟩
  have hadd : Measurable fun ω : ℤ → ShellField d ↦ qicm_addShells ω F :=
    qicm_measurable_addShells.comp (measurable_id.prodMk measurable_const)
  have hρ : AEMeasurable (qicm_density Y P) P :=
    (Real.measurable_exp.comp_aemeasurable (hY.aemeasurable.sub_const _)).ennreal_ofReal
  let s : Set ((ℤ → ShellField d) × (ℤ → ShellField d)) := {p | qicm_addShells p.1 p.2 ∈ G}
  have hs : MeasurableSet s := qicm_measurable_addShells hG
  -- the law of the shifted pair
  have hlaw : (P.prod R).map (Prod.map (fun ω ↦ qicm_addShells ω F) id) =
      (P.prod R).withDensity fun p ↦ qicm_density Y P p.1 := by
    rw [← Measure.map_prod_map P R hadd measurable_id, Measure.map_id,
      qicm_map_addShells Mg hg hY hYg hF, prod_withDensity_left₀ hρ]
  have hsinv : Prod.map ShellField.negateSequence ShellField.negateSequence ⁻¹' s = s := by
    ext p
    have hp : qicm_addShells (ShellField.negateSequence p.1) (ShellField.negateSequence p.2) =
        ShellField.negateSequence (qicm_addShells p.1 p.2) :=
      funext fun k ↦ ShellField.ext fun x ↦ by
        simp only [qicm_addShells_apply, ShellField.negateSequence_apply, ShellField.negate_apply,
          neg_add]
    change qicm_addShells (ShellField.negateSequence p.1) (ShellField.negateSequence p.2) ∈ G ↔ _
    rw [hp]
    exact Set.ext_iff.1 hinv _
  have hodd := qigrowD_odd_of_mem_gaussianSpace hNP (g := qicm_coord)
    (fun t ω ↦ by simp [qicm_coord]) hY hYg
  have hcosh := qigrowD_measure_le_lintegral_exp (hNP.prod hNR) hs hsinv
    (L := fun p ↦ Y p.1) hY.aemeasurable.comp_fst
    (Measure.quasiMeasurePreserving_fst.ae hodd)
  have hMG : M.P.toMeasure G = P.prod R s := by
    rw [hM, Measure.map_apply qicm_measurable_addShells hG]
    rfl
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(∫ ω, Y ω ^ 2 ∂P) / 2)) *
        ∫⁻ p in s, ENNReal.ofReal (Real.exp (Y p.1)) ∂(P.prod R) := by
      rw [hMG]
      exact mul_le_mul_right hcosh _
    _ = ∫⁻ p in s, qicm_density Y P p.1 ∂(P.prod R) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p ↦ ?_
      rw [qicm_density, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      ring_nf
    _ = P.prod R (Prod.map (fun ω ↦ qicm_addShells ω F) id ⁻¹' s) := by
      rw [← withDensity_apply _ hs, ← hlaw, Measure.map_apply (hadd.prodMap measurable_id) hs]
    _ = M.P.toMeasure {ω | qicm_addShells ω F ∈ G} := by
      change _ = M.P.toMeasure ((fun ω ↦ qicm_addShells ω F) ⁻¹' G)
      rw [hM, Measure.map_apply qicm_measurable_addShells (hadd hG)]
      congr 1
      ext p
      have hcomm : qicm_addShells (qicm_addShells p.1 F) p.2 =
          qicm_addShells (qicm_addShells p.1 p.2) F :=
        funext fun k ↦ ShellField.ext fun x ↦ add_right_comm (p.1 k x) (F k x) (p.2 k x)
      change qicm_addShells (qicm_addShells p.1 F) p.2 ∈ G ↔ _
      rw [hcomm]
      rfl
    _ ≤ M.P.toMeasure A := by
      refine measure_mono fun ω hω ↦ ?_
      have hback : qicm_addShells (qicm_addShells ω F) (qicm_shellShift Mg.gamma f c J) = ω :=
        funext fun k ↦ ShellField.ext fun x ↦ by
          simp only [qicm_addShells_apply, F, qicm_shellShift_apply]
          split_ifs <;> simp
      simpa only [hback] using hsub _ hω

end QuenchedIntermittency.Separation
