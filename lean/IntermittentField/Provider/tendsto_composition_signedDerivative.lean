module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsSingleShellMap
public import IntermittentField.Frozen.Defs.compositionPotential
import IntermittentField.Second.CompLim.Main
import IntermittentField.Second.C1.Basic
import IntermittentField.Second.Difference.Bounds
import IntermittentField.Second.Dirichlet.Shell
import AnomalousScaling.Model.Basic.Domains

/-! # Proof of `IntermittentField.tendsto_composition_signedDerivative`

Source: *The intermittent field*, `sections/10-second.tex:87`. With `K' = supp w`, the pairing of
`γ⁻¹ (D δU)ᵗ e − c₀² ∇z_c` with `w` is `−∫ (γ⁻¹ e · δU − c₀² z_c) ∇·w`, and on `D` one has `z_c = e · (ψ₁·∇)ψ₀`. So it
is bounded by `‖e‖₁ ‖∇·w‖_{L¹}` times the uniform norm on `K'` of `γ⁻¹ δU − c₀² (ψ₁·∇)ψ₀`, which tends to `0` in every
`L^p` by (e.second.comp).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix DivergenceFormProcess.Form
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ} [NeZero d]

/-- `z_c = e · (ψ₁·∇)ψ₀` in `D`. -/
private theorem sbprf_potential_eq {J₀ J₁ : Vec d → Mat d} (hJ₀ : ContDiff ℝ 2 J₀)
    (e : Vec d) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    compositionPotential J₀ J₁ e x =
      e ⬝ᵥ fderiv ℝ (shellPotential J₀) x (shellPotential J₁ x) := by
  have hD := (cube_isDomain (0 : Vec d) 0).1
  have hψ : DifferentiableAt ℝ (shellPotential J₀) x :=
    differentiableAt_pi.2 fun a ↦ (((srone_spec hJ₀ (Pi.single a 1)).1.mono
      subset_closure).differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds hx)
  have hv : HasFDerivAt (shellResponseC1 fun y ↦ J₀ y *ᵥ e)
      (∑ i, e i • (ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ (shellPotential J₀) x)) x := by
    have h : HasFDerivAt (fun y ↦ ∑ i, shellPotential J₀ y i * e i)
        (∑ i, e i • (ContinuousLinearMap.proj (R := ℝ) i).comp
          (fderiv ℝ (shellPotential J₀) x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_pi'.1 hψ.hasFDerivAt i).mul_const (e i)
    exact h.congr_of_eventuallyEq (.of_forall fun y ↦ (srone_dot hJ₀ e y).symm)
  have hlin : compositionPotential J₀ J₁ e x =
      fderiv ℝ (shellResponseC1 fun y ↦ J₀ y *ᵥ e) x (shellPotential J₁ x) := by
    conv_rhs => rw [pi_eq_sum_univ' (shellPotential J₁ x), map_sum]
    simp only [compositionPotential, map_smul, smul_eq_mul]
  rw [hlin, hv.fderiv]
  simp [dotProduct]

/-- The pairing estimate: if `γ⁻¹ U → c² (ψ₁·∇)ψ₀` in `L^p` of the uniform norm on `supp w`, then
`γ⁻¹ (D U)ᵗ e → c² ∇z_c` when paired with `w`, in `L^p`. -/
private theorem sbprf_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω) (γ : ℕ → ℝ)
    (c₀ : ℝ) (e : Vec d) {p : ℝ} (hp : 1 ≤ p) {w : Vec d → Vec d}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwc : HasCompactSupport w)
    (hwD : tsupport w ⊆ cube (0 : Vec d) 0) (U : ℕ → Ω → Vec d → Vec d)
    (hU : ∀ N q, ContinuousOn (U N q) (cube (0 : Vec d) 0)) (J₀ J₁ : ℕ → Ω → Vec d → Mat d)
    (hJ₀ : ∀ N q, ContDiff ℝ 2 (J₀ N q)) (hJ₁ : ∀ N q, ContDiff ℝ 2 (J₁ N q))
    (hlim : Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ tsupport w,
        ‖(γ N)⁻¹ • U N q x - c₀ ^ 2 • fderiv ℝ (shellPotential (J₀ N q)) x
          (shellPotential (J₁ N q) x)‖ₑ) ^ p ∂μ N) atTop (𝓝 0)) :
    let divw : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ w y l) x (Pi.single l 1)
    let pairD : (Vec d → Vec d) → ℝ := fun F ↦ -∫ x, e ⬝ᵥ F x * divw x
    Tendsto (fun N ↦ ∫⁻ q, ‖(γ N)⁻¹ * pairD (U N q) +
        c₀ ^ 2 * ∫ x, compositionPotential (J₀ N q) (J₁ N q) e x * divw x‖ₑ ^ p ∂μ N)
      atTop (𝓝 0) := by
  intro divw pairD
  have hD := (cube_isDomain (0 : Vec d) 0).1
  have hdivc : Continuous divw := continuous_finsetSum _ fun l _ ↦
    ((contDiff_pi.1 hw l).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdiv0 : ∀ x ∉ tsupport w, divw x = 0 := fun x hx ↦ by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h : (fun y ↦ w y l) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy ↦ congrFun hy l
    simp [h.fderiv_eq]
  have hint : ∀ f : Vec d → ℝ, ContinuousOn f (cube (0 : Vec d) 0) →
      Integrable (fun x ↦ f x * divw x) := fun f hf ↦
    (integrableOn_iff_integrable_of_support_subset (s := tsupport w) fun x hx ↦
      by_contra fun h ↦ hx (by simp [hdiv0 x h])).1
      (((hf.mono hwD).mul hdivc.continuousOn).integrableOn_compact hwc)
  set A : ℝ≥0∞ := (∑ i, ‖e i‖ₑ) * ∫⁻ x, ‖divw x‖ₑ with hA
  have hAtop : A ≠ ∞ := by
    have hdivi : Integrable divw := hdivc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hwc hdiv0)
    exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun _ _ ↦ enorm_ne_top) hdivi.2.ne
  have hApow : A ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) hAtop
  set S : ℕ → Ω → ℝ≥0∞ := fun N q ↦ ⨆ x ∈ tsupport w,
    ‖(γ N)⁻¹ • U N q x - c₀ ^ 2 • fderiv ℝ (shellPotential (J₀ N q)) x
      (shellPotential (J₁ N q) x)‖ₑ with hS
  have hbound : ∀ N q, ‖(γ N)⁻¹ * pairD (U N q) +
      c₀ ^ 2 * ∫ x, compositionPotential (J₀ N q) (J₁ N q) e x * divw x‖ₑ ≤ A * S N q := by
    intro N q
    have h1 : Integrable fun x ↦ e ⬝ᵥ U N q x * divw x :=
      hint _ (continuousOn_finsetSum _ fun i _ ↦
        continuousOn_const.mul (continuousOn_pi.1 (hU N q) i))
    have h2 : Integrable fun x ↦ compositionPotential (J₀ N q) (J₁ N q) e x * divw x :=
      hint _ (sdiff_zc (hJ₀ N q) (hJ₁ N q) e).1.continuousOn
    have heq : (γ N)⁻¹ * pairD (U N q) +
        c₀ ^ 2 * ∫ x, compositionPotential (J₀ N q) (J₁ N q) e x * divw x =
        -∫ x, ((γ N)⁻¹ * (e ⬝ᵥ U N q x * divw x) -
          c₀ ^ 2 * (compositionPotential (J₀ N q) (J₁ N q) e x * divw x)) := by
      rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul,
        integral_const_mul]
      simp only [pairD]
      ring
    rw [heq, enorm_neg]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hpt : ∀ x, ‖(γ N)⁻¹ * (e ⬝ᵥ U N q x * divw x) -
        c₀ ^ 2 * (compositionPotential (J₀ N q) (J₁ N q) e x * divw x)‖ₑ ≤
        (∑ i, ‖e i‖ₑ) * S N q * ‖divw x‖ₑ := by
      intro x
      by_cases hx : x ∈ tsupport w
      swap
      · simp [hdiv0 x hx]
      set V : Vec d := (γ N)⁻¹ • U N q x - c₀ ^ 2 • fderiv ℝ (shellPotential (J₀ N q)) x
        (shellPotential (J₁ N q) x) with hV
      have hfx : (γ N)⁻¹ * (e ⬝ᵥ U N q x * divw x) -
          c₀ ^ 2 * (compositionPotential (J₀ N q) (J₁ N q) e x * divw x) =
          (e ⬝ᵥ V) * divw x := by
        rw [sbprf_potential_eq (hJ₀ N q) e (hwD hx), hV, dotProduct_sub, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      have heV : ‖e ⬝ᵥ V‖ₑ ≤ (∑ i, ‖e i‖ₑ) * ‖V‖ₑ := by
        rw [Finset.sum_mul]
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [enorm_mul]
        gcongr
        exact enorm_le_iff_norm_le.2 (norm_le_pi_norm V i)
      have hVS : ‖V‖ₑ ≤ S N q :=
        le_iSup₂ (f := fun y (_ : y ∈ tsupport w) ↦ ‖(γ N)⁻¹ • U N q y -
          c₀ ^ 2 • fderiv ℝ (shellPotential (J₀ N q)) y (shellPotential (J₁ N q) y)‖ₑ) x hx
      rw [hfx, enorm_mul]
      exact mul_le_mul' (heV.trans (mul_le_mul' le_rfl hVS)) le_rfl
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_const_mul _ hdivc.measurable.enorm, hA, mul_right_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (g := fun _ ↦ 0) (h := fun N ↦ A ^ p * ∫⁻ q, S N q ^ p ∂μ N) ?_ (fun _ ↦ zero_le) ?_
  · simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hApow)
  · intro N
    dsimp only
    rw [← lintegral_const_mul' _ _ hApow]
    refine lintegral_mono fun q ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp)]
    exact ENNReal.rpow_le_rpow (hbound N q) (zero_le_one.trans hp)

/-- Theorem 3.15(b), first sentence (`01-statements.tex:436`, proof 10:74-87): fix the law `μ₀` of `j_0`; for
independent single-shell maps `Φ_{k₀}`, `Φ_{k₁}` of amplitude `c₀` (own random elements, laws `Q₀`,
`Q₁`, product space `ℙ_N ⊗ Q₀ ⊗ Q₁`) and `U = Φ_{k₀} ∘ Φ_{k₁}`, `γ⁻¹(D δU)ᵗ e → c₀² C₀₁ e` in
distributions on `D`, and for `U = Φ_{k₁} ∘ Φ_{k₀}`, `γ⁻¹(D δU)ᵗ e → c₀² C₁₀ e`; the limit is that of
10:56 ("the two fields are functions of the same shells, and their difference tends to zero"): for
every `w ∈ C_c^∞(D; ℝ^d)` and `p ∈ [1, ∞)`, `E|⟨γ⁻¹(D δU)ᵗe − c₀²C₀₁e, w⟩|^p → 0`, where
`⟨(D δU)ᵗe, w⟩ = ⟨∇(e · δU), w⟩ = −∫ (e · δU) ∇·w` (distributional derivative) and `⟨C₀₁e, w⟩ = ⟨∇z_c, w⟩ = −∫ z_c ∇·w`. `δU = ¼∑ s₀s₁U_{s₀s₁}`,
`U_{s₀s₁}` built with `Φ_{k₀}^{s₀}`, `Φ_{k₁}^{s₁}`. `ν` and `m` may vary with `N`; `e ∈ ℝ^d` is any
vector. -/
theorem tendsto_composition_signedDerivative (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ k₁ : ℕ) (hk : k₀ < k₁) (μ₀ : Measure (ShellField d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (c₀ : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ {Ω₀ Ω₁ : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] (Q₀ : Measure Ω₀) (Q₁ : Measure Ω₁)
      [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
      (Φ₀ : ℕ → Bool → (ℤ → ShellField d) → Ω₀ → Vec d → Vec d)
      (Φ₁ : ℕ → Bool → (ℤ → ShellField d) → Ω₁ → Vec d → Vec d),
      IsSingleShellMap M γ m k₀ c₀ Q₀ Φ₀ → IsSingleShellMap M γ m k₁ c₀ Q₁ Φ₁ →
    ∀ (e : Vec d) (p : ℝ), 1 ≤ p →
    ∀ w : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
      tsupport w ⊆ cube (0 : Vec d) 0 →
      let J : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N k ω x ↦
        unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
      let divw : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ w y l) x (Pi.single l 1)
      let pairD : (Vec d → Vec d) → ℝ := fun F ↦ -∫ x, e ⬝ᵥ F x * divw x
      let δ : ((Bool → Bool → Vec d → Vec d)) → Vec d → Vec d := fun U x ↦
        (1 / 4 : ℝ) • (U true true x - U true false x - U false true x + U false false x)
      Tendsto (fun N ↦ ∫⁻ q, ‖(γ N)⁻¹ * pairD (δ fun s₀ s₁ ↦
            Φ₀ N s₀ q.1 q.2.1 ∘ Φ₁ N s₁ q.1 q.2.2) +
          c₀ ^ 2 * ∫ x, compositionPotential (J N k₀ q.1) (J N k₁ q.1) e x * divw x‖ₑ ^ p
          ∂((M N).P.toMeasure.prod (Q₀.prod Q₁))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫⁻ q, ‖(γ N)⁻¹ * pairD (δ fun s₀ s₁ ↦
            Φ₁ N s₁ q.1 q.2.2 ∘ Φ₀ N s₀ q.1 q.2.1) +
          c₀ ^ 2 * ∫ x, compositionPotential (J N k₁ q.1) (J N k₀ q.1) e x * divw x‖ₑ ^ p
          ∂((M N).P.toMeasure.prod (Q₀.prod Q₁))) atTop (𝓝 0) :=
  by
  have : NeZero d := ⟨by omega⟩
  -- source premises not used: `cstar ∈ (0, 3/2]` and the order `k₀ < k₁`
  have _ := And.intro hcstar hk
  intro Ω₀ Ω₁ _ _ Q₀ Q₁ _ _ Φ₀ Φ₁ h₀ h₁ e p hp w hw hwc hwD J divw pairD δ
  have hJ : ∀ N k ω, ContDiff ℝ 2 (J N k ω) := fun N k ω ↦
    sodir_unitShell_contDiff (γ N) (m N) k ω
  have hcomp := sbcomp_two hγ hγ0 hM hlaw Q₀ Q₁ h₀ h₁ hwc hwD hp
  have hc₀ : ∀ {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
      {k : ℕ} {Φ : ℕ → Bool → (ℤ → ShellField d) → Ω' → Vec d → Vec d},
      IsSingleShellMap M γ m k c₀ Q Φ → ∀ N s ω ω',
        ContinuousOn (Φ N s ω ω') (cube (0 : Vec d) 0) ∧
          MapsTo (Φ N s ω ω') (cube (0 : Vec d) 0) (cube (0 : Vec d) 0) :=
    fun _ _ _ _ h N s ω ω' ↦ ⟨(h.2.2.2.1 N s ω ω').continuousOn, h.2.2.1 N s ω ω'⟩
  have c₀' := hc₀ Q₀ h₀
  have c₁' := hc₀ Q₁ h₁
  refine ⟨sbprf_tendsto _ γ c₀ e hp hw hwc hwD
      (fun N (q : (ℤ → ShellField d) × (Ω₀ × Ω₁)) ↦ δ fun s₀ s₁ ↦
        Φ₀ N s₀ q.1 q.2.1 ∘ Φ₁ N s₁ q.1 q.2.2)
      (fun N q ↦ ?_) (fun N q ↦ J N k₀ q.1) (fun N q ↦ J N k₁ q.1)
      (fun N q ↦ hJ N k₀ q.1) (fun N q ↦ hJ N k₁ q.1) hcomp.1,
    sbprf_tendsto _ γ c₀ e hp hw hwc hwD
      (fun N (q : (ℤ → ShellField d) × (Ω₀ × Ω₁)) ↦ δ fun s₀ s₁ ↦
        Φ₁ N s₁ q.1 q.2.2 ∘ Φ₀ N s₀ q.1 q.2.1)
      (fun N q ↦ ?_) (fun N q ↦ J N k₁ q.1) (fun N q ↦ J N k₀ q.1)
      (fun N q ↦ hJ N k₁ q.1) (fun N q ↦ hJ N k₀ q.1) hcomp.2⟩
  · have h (s₀ s₁ : Bool) : ContinuousOn (Φ₀ N s₀ q.1 q.2.1 ∘ Φ₁ N s₁ q.1 q.2.2)
        (cube (0 : Vec d) 0) :=
      (c₀' N s₀ q.1 q.2.1).1.comp (c₁' N s₁ q.1 q.2.2).1 (c₁' N s₁ q.1 q.2.2).2
    exact ((((h true true).sub (h true false)).sub (h false true)).add (h false false)).const_smul
      (1 / 4 : ℝ)
  · have h (s₀ s₁ : Bool) : ContinuousOn (Φ₁ N s₁ q.1 q.2.2 ∘ Φ₀ N s₀ q.1 q.2.1)
        (cube (0 : Vec d) 0) :=
      (c₁' N s₁ q.1 q.2.2).1.comp (c₀' N s₀ q.1 q.2.1).1 (c₀' N s₀ q.1 q.2.1).2
    exact ((((h true true).sub (h true false)).sub (h false true)).add (h false false)).const_smul
      (1 / 4 : ℝ)

end

end IntermittentField.Provider
