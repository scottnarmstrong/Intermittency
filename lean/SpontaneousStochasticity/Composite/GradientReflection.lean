module

public import SpontaneousStochasticity.Composite.BlockClass
public import SpontaneousStochasticity.Grad.StationaryGradients
import SpontaneousStochasticity.Blocks.ClassMembership

/-! # Reflections of the stationary block gradients -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open SpontaneousStochasticity.Grad SpontaneousStochasticity.Blocks
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem blockReflect_involutive (I : Finset ℤ) :
    Function.Involutive (blockReflect (d := d) I) := by
  intro ω
  funext k
  apply ShellField.ext
  intro x
  by_cases hk : k ∈ I <;>
    simp only [blockReflect, hk, ite_true, ite_false, ShellField.negate_apply, neg_neg]

private theorem blockReflect_smoothedGradient (I : Finset ℤ) (g : ShellSequence d → ℝ)
    (ψ : Vec d → ℝ) (ω : ShellSequence d) :
    shellSmoothedGradient (g ∘ blockReflect I) ψ ω =
      shellSmoothedGradient g ψ (blockReflect I ω) := by
  simp only [shellSmoothedGradient, shellKernelAverage, shellRealization,
    Function.comp_apply, blockReflect_translate]

private theorem blockReflect_mem_potential (I : Finset ℤ)
    (hT : MeasurePreserving (blockReflect I) P.toMeasure P.toMeasure)
    {F : ShellGradientL2 P} (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    Lp.compMeasurePreserving (blockReflect I) hT F ∈
      shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ := by
  let T := blockReflect (d := d) I
  let M := shellPotentialGenerators P ⟨MeasurableSpace.pi, le_rfl⟩
  let L : ShellGradientL2 P →ₗᵢ[ℝ] ShellGradientL2 P := Lp.compMeasurePreservingₗᵢ ℝ T hT
  have hM : Set.MapsTo L M M := by
    rintro u ⟨g, ψ, B, hg, hB, hψ, hc, hu⟩
    refine ⟨g ∘ T, ψ, B, hg.comp hT.measurable, fun ω => hB (T ω), hψ, hc, ?_⟩
    have huT := hT.quasiMeasurePreserving.ae hu
    exact (Lp.coeFn_compMeasurePreserving u hT).trans
      (huT.mono fun ω hω => hω.trans (blockReflect_smoothedGradient I g ψ ω).symm)
  have hspan : Set.MapsTo L (Submodule.span ℝ M : Set (ShellGradientL2 P))
      (Submodule.span ℝ M : Set (ShellGradientL2 P)) :=
    Submodule.mapsTo_span (f := L.toLinearMap) hM
  exact hspan.closure L.continuous hF

private theorem blockReflect_stationaryGradient (I : Finset ℤ)
    (hT : MeasurePreserving (blockReflect I) P.toMeasure P.toMeasure)
    {a a' : ShellSequence d → Mat d} (ha : ∀ ω, a' ω = a (blockReflect I ω))
    (e : Vec d) {F : ShellGradientL2 P} (hF : IsShellStationaryGradient P a e F) :
    IsShellStationaryGradient P a' e (Lp.compMeasurePreserving (blockReflect I) hT F) := by
  let T := blockReflect (d := d) I
  let F' := Lp.compMeasurePreserving T hT F
  refine ⟨blockReflect_mem_potential I hT hF.1, ?_⟩
  intro g hg hB ψ hψ hc
  let g' := g ∘ T
  have hgi : Measurable g' := hg.comp hT.measurable
  have hgB : ∃ B, ∀ ω, ‖g' ω‖ ≤ B := by
    obtain ⟨B, h⟩ := hB
    exact ⟨B, fun ω => h (T ω)⟩
  have h := hF.2 g' hgi hgB ψ hψ hc
  let test := fun ω => vecDot (matVecMul (a ω) (e + (F ω).toVec))
    (shellSmoothedGradient g' ψ ω).toVec
  have hEmb : MeasurableEmbedding T :=
    (MeasurableEquiv.ofInvolutive T (blockReflect_involutive I) hT.measurable).measurableEmbedding
  change (∫ ω, vecDot (matVecMul (a' ω) (e + (F' ω).toVec))
    (shellSmoothedGradient g ψ ω).toVec ∂P.toMeasure) = 0
  calc
    _ = ∫ ω, test (T ω) ∂P.toMeasure := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving F hT] with ω hω
      change F' ω = F (T ω) at hω
      rw [hω, ha]
      dsimp only [test, g']
      rw [blockReflect_smoothedGradient, blockReflect_involutive]
    _ = ∫ ω, test ω ∂P.toMeasure := hT.integral_comp hEmb test
    _ = 0 := h

private theorem composite_reflection_ae {a a' : ShellSequence d → Mat d}
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hP : ShellLaw d gamma cstar P) (hκ : IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) (I : Finset ℤ)
    (F F' : ShellGradientL2 P)
    (ha' : ∀ ω, a' ω = ν.1 • (1 : Mat d) + κ ω 0)
    (hrel : ∀ ω, a' ω = a (blockReflect I ω))
    (hF : IsShellStationaryGradient P a e F) (hF' : IsShellStationaryGradient P a' e F') :
    (F' : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun ω => F (blockReflect I ω) := by
  have hT := blockReflect_measurePreserving hP I
  have hG := blockReflect_stationaryGradient I hT hrel e hF
  have hEq : a' = fun ω => ν.1 • (1 : Mat d) + κ ω 0 := funext ha'
  rw [hEq] at hG hF'
  have h := shell_stationary_gradient_unique hP hκ ν.1 ν.2 e hF' hG
  rw [h]
  exact Lp.coeFn_compMeasurePreserving F hT

private theorem composite_reflect_gradient_pair {a a' : ShellSequence d → Mat d}
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hP : ShellLaw d gamma cstar P)
    (hκ : IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (I : Finset ℤ)
    (F Ft F' F't : ShellGradientL2 P)
    (ha' : ∀ ω, a' ω = ν.1 • (1 : Mat d) + κ ω 0)
    (hrel : ∀ ω, a' ω = a (blockReflect I ω))
    (hF : IsShellStationaryGradient P a e F)
    (hFt : IsShellStationaryGradient P (fun ω => (a ω).transpose) e Ft)
    (hF' : IsShellStationaryGradient P a' e F')
    (hF't : IsShellStationaryGradient P (fun ω => (a' ω).transpose) e F't) :
    ((F' : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun ω => F (blockReflect I ω)) ∧
    ((F't : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun ω => Ft (blockReflect I ω)) := by
  refine ⟨composite_reflection_ae hP hκ ν e I F F' ha' hrel hF hF', ?_⟩
  have ht (ω : ShellSequence d) : (a' ω).transpose = ν.1 • (1 : Mat d) + -κ ω 0 := by
    rw [ha', Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  exact composite_reflection_ae hP (stationarySkewField_neg hκ) ν e I Ft F't ht
    (fun ω => congrArg Matrix.transpose (hrel ω)) hFt hF't

private theorem composite_reflected_quartet {T : ShellSequence d → ShellSequence d}
    (hT : MeasurePreserving T P.toMeasure P.toMeasure) (e : Vec d)
    (Fp Fpt Fm Fmt F₀ F₀t : ShellGradientL2 P)
    (hFm : (Fm : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun ω => Fp (T ω))
    (hFmt : (Fmt : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun ω => Fpt (T ω))
    (hF₀ : (F₀ : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun ω => F₀ (T ω))
    (hF₀t : (F₀t : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun ω => F₀t (T ω)) :
    let G (F : ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    Measure.map (fun ω => (G Fp ω, G Fpt ω, G F₀ ω, G F₀t ω)) P.toMeasure =
      Measure.map (fun ω => (G Fm ω, G Fmt ω, G F₀ ω, G F₀t ω)) P.toMeasure := by
  intro G
  let V := fun ω => (G Fp ω, G Fpt ω, G F₀ ω, G F₀t ω)
  let W := fun ω => (G Fm ω, G Fmt ω, G F₀ ω, G F₀t ω)
  have hWV : W =ᵐ[P.toMeasure] V ∘ T := by
    filter_upwards [hFm, hFmt, hF₀, hF₀t] with ω h₁ h₂ h₃ h₄
    dsimp only [W, V, G, Function.comp_apply]
    change Fm ω = Fp (T ω) at h₁
    change Fmt ω = Fpt (T ω) at h₂
    change F₀ ω = F₀ (T ω) at h₃
    change F₀t ω = F₀t (T ω) at h₄
    rw [h₁, h₂]
    exact congrArg (fun q => (HilbertVec.ofVec e + Fp (T ω), HilbertVec.ofVec e + Fpt (T ω), q))
      (Prod.ext (congrArg (fun x => HilbertVec.ofVec e + x) h₃)
        (congrArg (fun x => HilbertVec.ofVec e + x) h₄))
  have hg (F : ShellGradientL2 P) : Measurable (G F) :=
    measurable_const.add (Lp.stronglyMeasurable F).measurable
  have hV : Measurable V := (hg Fp).prodMk ((hg Fpt).prodMk ((hg F₀).prodMk (hg F₀t)))
  change Measure.map V P.toMeasure = Measure.map W P.toMeasure
  rw [Measure.map_congr hWV, ← Measure.map_map hV hT.measurable, hT.map_eq]

/-- The joint law of the two restored gradients and the two neutral
gradients is invariant under changing the sign of the lower block. -/
theorem composite_block_gradient_reflection (hP : ShellLaw d gamma cstar P)
    (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) (ν : {v : ℝ // 0 < v})
    (e : Vec d) (Fp Fpt Fm Fmt F₀ F₀t : ShellGradientL2 P) :
    let I := Finset.Ioc m (m + h₀)
    let κp := fun (j : ShellSequence d) (x : Vec d) => retainedShellSum (m + h) ∅ ∅ j x
    let κm := fun (j : ShellSequence d) (x : Vec d) => retainedShellSum (m + h) ∅ I j x
    let κ₀ := fun (j : ShellSequence d) (x : Vec d) => retainedShellSum (m + h) I ∅ j x
    let ap := fun (ω : ShellSequence d) => ν.1 • (1 : Mat d) + κp ω 0
    let am := fun (ω : ShellSequence d) => ν.1 • (1 : Mat d) + κm ω 0
    let a₀ := fun (ω : ShellSequence d) => ν.1 • (1 : Mat d) + κ₀ ω 0
    IsShellStationaryGradient P ap e Fp →
    IsShellStationaryGradient P (fun ω => (ap ω).transpose) e Fpt →
    IsShellStationaryGradient P am e Fm →
    IsShellStationaryGradient P (fun ω => (am ω).transpose) e Fmt →
    IsShellStationaryGradient P a₀ e F₀ →
    IsShellStationaryGradient P (fun ω => (a₀ ω).transpose) e F₀t →
    let G (F : ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    Measure.map (fun ω => (G Fp ω, G Fpt ω, G F₀ ω, G F₀t ω)) P.toMeasure =
      Measure.map (fun ω => (G Fm ω, G Fmt ω, G F₀ ω, G F₀t ω)) P.toMeasure := by
  intro I κp κm κ₀ ap am a₀ hp hpt hm hmt hn hnt G
  let T := blockReflect (d := d) I
  have hT := blockReflect_measurePreserving hP I
  have hm₀ : m ≤ m + h₀ := by omega
  have hm₁ : m + h₀ ≤ m + h := by omega
  have hκm : IsStationarySkewField P κm (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
    simpa only [κm, I, Bool.true_eq, ite_true] using
      composite_band_isStationarySkewField hP m (m + h₀) (m + h) hm₀ hm₁ true
  have hκ₀ : IsStationarySkewField P κ₀ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
    simpa only [κ₀, I, Bool.false_eq_true, ite_false] using
      composite_band_isStationarySkewField hP m (m + h₀) (m + h) hm₀ hm₁ false
  have hmain (ω : ShellSequence d) : am ω = ap (T ω) := by
    dsimp only [am, ap, κm, κp, T]
    rw [blockReflect_retainedShellSum]
  have hneutral (ω : ShellSequence d) : a₀ ω = a₀ (T ω) := by
    dsimp only [a₀, κ₀, T]
    rw [blockReflect_neutralShellSum]
  obtain ⟨hFm, hFmt⟩ := composite_reflect_gradient_pair hP hκm ν e I
    Fp Fpt Fm Fmt (a := ap) (a' := am) (fun _ => rfl) hmain hp hpt hm hmt
  obtain ⟨hF₀, hF₀t⟩ := composite_reflect_gradient_pair hP hκ₀ ν e I
    F₀ F₀t F₀ F₀t (a := a₀) (a' := a₀) (fun _ => rfl) hneutral hn hnt hn hnt
  exact composite_reflected_quartet hT e Fp Fpt Fm Fmt F₀ F₀t hFm hFmt hF₀ hF₀t

end SpontaneousStochasticity.Composite
