module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
import LagrangianIntermittency.Decay.Bind.Limit
import LagrangianIntermittency.Process.Negate.Sample

/-!
# Proof of `LagrangianIntermittency.decay_cell_functions` (Proposition 4.8)

`sections/12-decay.tex:3-83`. The sign `−` reduces to the sign `+` (12:4): `−ω` lies in `Ω_♮`, has
the law of `ω`, and `(ω, x) ↦ g(−ω, x)` is again in `𝒜_K`. The sign `+` is `Decay.lldec_plus`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Provider

noncomputable section

/-- **Proposition 4.8** (`e.decay`), the statement of `decay_cell_functions`. -/
theorem decay_cell_functions (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R lam : ℝ) (hlam : 0 ≤ lam) (sminus splus : ℝ)
    (hs : 0 < sminus ∧ sminus ≤ splus) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32), Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) →
    ∀ m n n' : ℕ → ℤ, (∀ N, n N < n' N ∧ n' N < m N - 2) →
      Tendsto (fun N ↦ n' N - n N) atTop atTop → Tendsto (fun N ↦ m N - n' N) atTop atTop →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) →
    ∀ o : ℤ, o = 2 ∨ o = 0 → ∀ K : ℤ, 4 ≤ K → ∀ neg : Bool,
      let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N - o)
      let A : ℕ → Set ((ℤ → ShellField d) → Vec d → ℝ) := fun N ↦
        {g | Measurable (Function.uncurry g) ∧ (∀ ω x, |g ω x| ≤ 2) ∧
          ∀ ω ∈ OmegaReg d (γ N),
            (∀ y ∈ cellIndex d (n N) (m N - o), ∀ x ∈ cube (latticePt (n N) y) (n N),
              ∀ x' ∈ cube (latticePt (n N) y) (n N), g ω x = g ω x') ∧
            ∀ y ∈ cellIndex d (n' N - K) (m N - o),
              ∫ x in cube (latticePt (n' N - K) y) (n' N - K), g ω x = 0}
      let E : ℕ → ℝ → ((ℤ → ShellField d) → Vec d → ℝ) → ℝ≥0∞ := fun N s g ↦
        let t : ℝ≥0 := (s * diffusiveTime (M N) (n' N)).toNNReal
        ∫⁻ ω, (volume (U N))⁻¹ * (∫⁻ x in U N, ENNReal.ofReal ((∫ w, Set.indicator
            {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (U N) w}
            (fun w ↦ g ω (w t)) w
            ∂(cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N)
              (if neg then ShellField.negateSequence ω else ω) x).toMeasure) ^ 2))
          ∂(M N).P.toMeasure
      limsup (fun N ↦ ⨆ s ∈ Set.Icc sminus splus, ⨆ g ∈ A N, E N s g) atTop ≤
        ENNReal.ofReal (Cstar * (3 : ℝ) ^ (-K)) := by
  obtain ⟨Cstar, hCstar, h⟩ :=
    Decay.lldec_plus d hd cstar hcstar R lam hlam sminus splus hs
  refine ⟨Cstar, hCstar, fun γ hγ hγ0 M hM hRot m n n' hn _ hmn hRat hH o ho K hK neg ↦ ?_⟩
  intro U A E
  refine limsup_le_of_le (h := ?_)
  filter_upwards [h γ hγ hγ0 M hM hRot m n n' hn hmn hRat hH o ho K hK] with N hN
  refine iSup₂_le fun s hsm ↦ iSup₂_le fun g hg ↦ ?_
  obtain ⟨hgm, hgb, hgc⟩ := hg
  -- the sample `±ω`
  set σ : (ℤ → ShellField d) → (ℤ → ShellField d) :=
    fun ω ↦ if neg then ShellField.negateSequence ω else ω with hσ
  have hσσ : Function.Involutive σ := fun ω ↦ by
    cases neg
    · rfl
    · change ShellField.negateSequence (ShellField.negateSequence ω) = ω
      funext k
      refine ShellField.ext fun x ↦ ?_
      simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  have hσm : Measurable σ := by
    cases neg
    · exact measurable_id
    · exact ShellField.measurable_negateSequence
  have hσp : MeasurePreserving σ (M N).P.toMeasure (M N).P.toMeasure := by
    cases neg
    · exact MeasurePreserving.id _
    · exact ⟨ShellField.measurable_negateSequence,
        congrArg ProbabilityMeasure.toMeasure (M N).J3.negation⟩
  have hσreg (ω : ℤ → ShellField d) (hω : ω ∈ OmegaReg d (γ N)) : σ ω ∈ OmegaReg d (γ N) := by
    cases neg
    · exact hω
    · exact Process.ljnegs_mem_omegaReg hω
  have key := hN s hsm (fun ω ↦ g (σ ω))
    (hgm.comp ((hσm.comp measurable_fst).prodMk measurable_snd)) (fun _ _ ↦ hgb _ _)
    fun ω hω ↦ hgc _ (hσreg ω hω)
  let e : (ℤ → ShellField d) ≃ᵐ (ℤ → ShellField d) := ⟨hσσ.toPerm σ, hσm, hσm⟩
  refine le_trans ?_ key
  refine le_of_eq (Eq.trans ?_ (hσp.lintegral_comp_emb e.measurableEmbedding _))
  refine lintegral_congr fun ω ↦ ?_
  simp only [hσσ ω]
  rfl

end

end LagrangianIntermittency.Provider
