module

public import IntermittentField.Genealogy.Split.Stmt
public import IntermittentField.Genealogy.Split.Start.Event
public import IntermittentField.Genealogy.Split.Step4.DensY
import IntermittentField.Genealogy.Split.Start.Dens
import IntermittentField.Genealogy.Split.Step4.Meas

/-! # The induction hypothesis for one class (Step 4 of Lemma 9.2, `06:88`)

For a class `𝔠` (members `mem : Fin j → Fin k`, representative `rp = mem 0`, `j < k`), the induction hypothesis
`GnsplitL2 d cstar j` applies with the outer scale `s_*`, the point `Y_𝔠` under `P[· | 𝓔]` (`gnsplit_dens_Y`,
`gnsplit_ae_Y_mem`) and the offsets `r_i - r_{rp}`: `π^𝔠_{Y_𝔠} f → π^{T_𝔠} f` in mean square on `𝓔`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- **One class** (`06:88`): mean-square convergence of `π^𝔠_{Y_𝔠} f` on the event `𝓔`. -/
theorem gnsplit_class_ms [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {k j : ℕ}
    (ih : GnsplitL2 d cstar j) {ι : Type*} (cl : Fin k → ι) (mem : Fin j → Fin k) (rp : Fin k)
    (hmem0 : ∃ h : 0 < j, mem ⟨0, h⟩ = rp) (hcl : ∀ a, cl (mem a) = cl rp) {K R : ℝ} {γ : ℕ → ℝ}
    (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d)
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (M N)) (m0 s : ℕ → ℤ)
    (hsm : ∀ N, s N ≤ m0 N) (n : ℕ → Fin k → ℤ) (hn : ∀ N i, n N i ≤ s N - 2)
    (hϱ : ∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) [∀ N, IsProbabilityMeasure (μ N)]
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m0 N - 2)))) •
      volume.restrict (cube (0 : Vec d) (m0 N - 2)))
    (r : ℕ → Fin k → Vec d) (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube (0 : Vec d) (m0 N - 2))
    (hE : ∀ N, 1 / 2 ≤ μ N (gnsplitClassEvent cl (s N) (r N))) (lam : Fin j → Fin j → ℝ)
    (hlim : ∀ a b, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (s N)
      (pairScale (s N) (r N (mem a) - r N rp) (r N (mem b) - r N rp) (n N (mem a)) (n N (mem b))))
      atTop (𝓝 (lam a b)))
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (G₀ : ℝ≥0 → Ω₀ → Mat d)
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (T : MatrixChaos.RootedMetricTree j)
    (hT : T.height = fun a ↦ lam a a) (hT₂ : T.branchHeight = lam) (Ω₁ : Type) [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (Ξ : Sym2 T.V → Ω₁ → Mat d)
    (hΞ : MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀)) (f : (Fin j → Mat d) →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ u in gnsplitClassEvent cl (s N) (r N),
      (∫ ω, f (gnsplitB (M N) (s N) (fun a ↦ n N (mem a)) (fun a ↦ r N (mem a) - r N rp)
          (gnsplitY (s N) (u + r N rp)) ω) ∂(M N).P.toMeasure -
        ∫ ω, f (fun a ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark a)) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0) := by
  obtain ⟨hj, hm0⟩ := hmem0
  set E : ℕ → Set (Vec d) := fun N ↦ gnsplitClassEvent cl (s N) (r N) with hEdef
  have hEm : ∀ N, MeasurableSet (E N) := fun N ↦ measurableSet_gnsplitClassEvent _ _ _
  have hY : ∀ N, Measurable fun u : Vec d ↦ gnsplitY (s N) (u + r N rp) := fun N ↦
    (gnsplit_measurable_Y _).comp (measurable_add_const _)
  set μ' : ℕ → Measure (Vec d) := fun N ↦ (ProbabilityTheory.cond (μ N) (E N)).map fun u ↦ gnsplitY (s N) (u + r N rp) with hμ'
  have hE0 : ∀ N, μ N (E N) ≠ 0 := fun N ↦ (lt_of_lt_of_le (by norm_num) (hE N)).ne'
  have hμ'p : ∀ N, IsProbabilityMeasure (μ' N) := fun N ↦ by
    have := cond_isProbabilityMeasure_of_finite (hE0 N) (measure_ne_top _ _)
    exact (Measure.isProbabilityMeasure_map_iff (hY N).aemeasurable).2 inferInstance
  have hdens' : ∀ N, μ' N ≤ ENNReal.ofReal (2 * K * (3 : ℝ) ^ (-((d : ℤ) * (s N - 2)))) •
      volume.restrict (cube (0 : Vec d) (s N - 2)) := fun N ↦
    gnsplit_dens_Y (hsm N) (hdens N) (r N rp) (hr N rp) (hE N)
  have hn' : ∀ N a, n N (mem a) ≤ s N - 2 := fun N a ↦ hn N _
  have hr' : ∀ N a, ∀ᵐ y ∂μ' N, y + (r N (mem a) - r N rp) ∈ cube (0 : Vec d) (s N - 2) := fun N a ↦ by
    have hc := gnsplit_ae_Y_mem (K := K) (m := m0 N) (t := s N) (hsm N) (gnsplit_dens_of_frozen (hdens N))
      (r N (mem a)) (hr N _)
    refine (ae_map_iff (hY N).aemeasurable ((gnsplit_measurableSet_cube _ _).preimage
      (measurable_add_const _))).2 ?_
    unfold ProbabilityTheory.cond
    refine MeasureTheory.Measure.ae_smul_measure ?_ _
    rw [ae_restrict_iff' (hEm N)]
    filter_upwards [hc] with u hu huE
    have e := huE (mem a) rp (hcl a)
    simp only [gnsplitY] at hu ⊢
    rw [← e] at *
    convert hu using 2
    abel
  have hmain := ih hd hcstar hj (2 * K) R γ hγ hγ0 M hM hRot s (fun N a ↦ n N (mem a)) hn' (fun N a ↦ hϱ N (mem a)) μ' hμ'p hdens'
    (fun N a ↦ r N (mem a) - r N rp) (fun N ↦ by simp [hm0]) hr' lam hlim Ω₀ P₀ G₀ hG₀ T hT hT₂ Ω₁ P₁ Ξ hΞ f
  refine squeeze_zero (fun N ↦ setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun u ↦ sq_nonneg _))
    (fun N ↦ ?_) hmain
  set ψ : Vec d → ℝ := fun y ↦ (∫ ω, f (gnsplitB (M N) (s N) (fun a ↦ n N (mem a))
    (fun a ↦ r N (mem a) - r N rp) y ω) ∂(M N).P.toMeasure -
      ∫ ω, f (fun a ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark a)) ∂P₁) ^ 2 with hψ
  have := hμ'p N
  have hB := gnsplitB_aemeasurable (M N) (hn' N) (fun a ↦ r N (mem a) - r N rp) (μ' N) (hr' N)
  have hψm : AEStronglyMeasurable ψ (μ' N) :=
    (((f.continuous.measurable.comp_aemeasurable hB).aestronglyMeasurable.integral_prod_right').sub
      aestronglyMeasurable_const).pow 2
  have e : ∫ y, ψ y ∂μ' N = ((μ N (E N))⁻¹).toReal * ∫ u in E N, ψ (gnsplitY (s N) (u + r N rp)) ∂μ N := by
    simp only [hμ']
    rw [integral_map (hY N).aemeasurable (by simpa [hμ'] using hψm)]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, smul_eq_mul]
  have h1 : 1 ≤ ((μ N (E N))⁻¹).toReal := by
    rw [ENNReal.toReal_inv]
    exact one_le_inv₀ (ENNReal.toReal_pos (hE0 N) (measure_ne_top _ _)) |>.2
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  rw [e]
  exact le_mul_of_one_le_left (setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun u ↦ sq_nonneg _)) h1

end IntermittentField
