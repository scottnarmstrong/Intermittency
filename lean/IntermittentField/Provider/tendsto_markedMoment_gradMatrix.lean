module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.secondVariation
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.shellResponseC1
import IntermittentField.Frozen.tendsto_secondVariation
import IntermittentField.Second.Dirichlet.Linear
import IntermittentField.Second.Flip.Basic
import IntermittentField.Second.MarkB.Pairing
import IntermittentField.Second.MarkB.Test
import IntermittentField.Second.MarkB.Marks

/-! # Proof of `IntermittentField.tendsto_markedMoment_gradMatrix`

`sections/10-second.tex:142`. The law is invariant under the changes of sign of the two shells, which also
change the sign of the marks: hence `E[⟨B e₁, φ⟩L₀L₁] = E[⟨δB e₁, φ⟩L₀L₁]`. The limit is
`tendsto_secondVariation` (`q = 2`) tested with `φ e₁ᵀ`, and Cauchy–Schwarz with the second moment of `L₀L₁`,
which depends on `μ₀` only.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(c), (e.F.marked) for the field `B` (`01-statements.tex:447-450`, proof 10:142): if the law of
`j_0` is fixed (`μ₀`) and `ϱ_m → ρ₀ ∈ [0, ∞)` as `γ → 0` (models `M N`, `γ_N → 0`; `ν`, `m` may vary), then
for every `k₀` (`k₁ = k₀ + 1`), `x_*`, `𝔥`: for every `N`, `⟨Be₁, φ⟩L₀L₁` and `⟨δBe₁, φ⟩L₀L₁` are integrable
with equal expectations, and `γ⁻¹E[⟨Be₁, φ⟩L₀L₁] − c₀²𝔐(A₀₁) → 0`, `c₀ = (c*(1+ρ₀))^{−1/2}` (`𝔐` computed on
the same model; it depends only on `μ₀`). -/
theorem tendsto_markedMoment_gradMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ : ℕ) (μ₀ : Measure (ShellField d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N))
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀)
    (hϱ : Tendsto (fun N ↦ molecularRatio (M N).nu (γ N) cstar (m N)) atTop (𝓝 ρ₀)) :
    haveI : NeZero d := ⟨by omega⟩
    let e₁ : Vec d := Pi.single ⟨0, by omega⟩ 1
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    let J : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let V : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N k ω ↦
      shellResponseGrad fun x ↦ J N k ω x *ᵥ e₁
    let L : ℕ → ℕ → (ℤ → ShellField d) → ℝ := fun N k ω ↦
      fderiv ℝ (shellResponseC1 fun x ↦ J N k ω x *ᵥ e₁) xstar (Pi.single ⟨1, by omega⟩ 1)
    let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
    let markB : ℕ → (ℤ → ShellField d) → ℝ := fun N ω ↦
      (∫ x in cube (0 : Vec d) 0, (gradMatrix (M N).nu_pos (m N) ω ((3 : ℝ) ^ (m N) • x) *ᵥ e₁) ⬝ᵥ
        φ x) * L N k₀ ω * L N (k₀ + 1) ω
    let markδB : ℕ → (ℤ → ShellField d) → ℝ := fun N ω ↦
      (∫ x in cube (0 : Vec d) 0, (secondVariation (M N).nu_pos (m N) k₀ (k₀ + 1) ω x *ᵥ e₁) ⬝ᵥ
        φ x) * L N k₀ ω * L N (k₀ + 1) ω
    let 𝔐A : ℕ → ℝ := fun N ↦ ∫ ω, (∫ x in cube (0 : Vec d) 0,
        shellResponseGrad (fun y ↦ J N k₀ ω y *ᵥ V N (k₀ + 1) ω y + J N (k₀ + 1) ω y *ᵥ V N k₀ ω y) x ⬝ᵥ
          φ x) * L N k₀ ω * L N (k₀ + 1) ω ∂(M N).P.toMeasure
    let c₀ : ℝ := (cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))
    (∀ N, Integrable (markB N) (M N).P.toMeasure ∧ Integrable (markδB N) (M N).P.toMeasure ∧
      ∫ ω, markB N ω ∂(M N).P.toMeasure = ∫ ω, markδB N ω ∂(M N).P.toMeasure) ∧
    Tendsto (fun N ↦ (γ N)⁻¹ * ∫ ω, markB N ω ∂(M N).P.toMeasure - c₀ ^ 2 * 𝔐A N)
      atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  intro e₁ xstar hxstar 𝔥 h𝔥 h𝔥c h𝔥s _ J V L φ markB markδB 𝔐A c₀
  have hsub : cube (0 : Vec d) (-2) ⊆ cube (0 : Vec d) 0 := fun x hx ↦ by
    rw [cube, zero_vadd, mem_openCubeSet_originCube_iff] at hx ⊢
    intro i
    have h3 : (3 : ℝ) ^ (-2 : ℤ) ≤ 3 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hxD := hsub hxstar
  have hφc : Continuous φ := scgrad_continuous_grad h𝔥
  obtain ⟨B, hB⟩ := scgrad_bounded_grad h𝔥 h𝔥c
  have hD : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne
  have hφm : MemLp φ 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    MemLp.of_bound hφc.aestronglyMeasurable B (Eventually.of_forall fun y ↦
      (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hB y ⟨0, by omega⟩))).2 fun j ↦ hB y j)
  have hdot : ∀ F : Vec d → Vec d, MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)) →
      Integrable (fun x ↦ F x ⬝ᵥ φ x) (volume.restrict (cube (0 : Vec d) 0)) := fun F hF ↦
    integrable_finsetSum _ fun j _ ↦ (hF.eval j).integrable_mul (hφm.eval j)
  have he₁ : e₁ ⬝ᵥ e₁ = 1 := by simp [e₁]
  -- the pairing `⟨B e₁, φ⟩`, the product of the marks and the flips
  set P : ℕ → (ℤ → ShellField d) → ℝ := fun N ω ↦ ∫ x in cube (0 : Vec d) 0,
    (gradMatrix (M N).nu_pos (m N) ω ((3 : ℝ) ^ (m N) • x) *ᵥ e₁) ⬝ᵥ φ x with hP
  set LL : ℕ → (ℤ → ShellField d) → ℝ := fun N ω ↦ L N k₀ ω * L N (k₀ + 1) ω with hLL
  set Φ : ℕ → Bool → Bool → (ℤ → ShellField d) → (ℤ → ShellField d) := fun N b₀ b₁ ↦
    flipShells (m N) k₀ (k₀ + 1) b₀ b₁ with hΦdef
  have hΦ : ∀ N b₀ b₁, MeasurePreserving (Φ N b₀ b₁) (M N).P.toMeasure (M N).P.toMeasure :=
    fun N b₀ b₁ ↦ soflip_measurePreserving (M N) (m N) k₀ (k₀ + 1) b₀ b₁
  have hPm : ∀ N, Measurable (P N) := fun N ↦
    scgrad_measurable_pairing (M N).nu_pos (m N) ⟨0, by omega⟩ hφc hB
  have hP2 : ∀ N, MemLp (P N) 2 (M N).P.toMeasure := fun N ↦
    scgrad_memLp_pairing (M N) (M N).nu_pos (m N) ⟨0, by omega⟩ hφc hB
  have hLm : ∀ N k, Measurable (L N k) := fun N k ↦
    scgrad_measurable_mark (γ N) (m N) k e₁ hxD _
  have hLLm : ∀ N, Measurable (LL N) := fun N ↦ (hLm N k₀).mul (hLm N (k₀ + 1))
  obtain ⟨C, hCt, hC⟩ := scgrad_marks_moment μ₀ (M 0) (hM 0) (hlaw 0) k₀ (k₀ + 1)
    ⟨0, by omega⟩ ⟨1, by omega⟩ hxD
  have hLLC : ∀ N, ∫⁻ ω, ‖LL N ω‖ₑ ^ (2 : ℝ) ∂(M N).P.toMeasure ≤ C := fun N ↦
    hC (M N) (γ N) cstar (hM N) (hlaw N) (m N)
  have hLL2 : ∀ N, MemLp (LL N) 2 (M N).P.toMeasure := fun N ↦
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (hLLm N).aestronglyMeasurable).2 ((hLLC N).trans_lt hCt.lt_top)
  have hmarkB : ∀ N, markB N = fun ω ↦ P N ω * LL N ω := fun N ↦
    funext fun ω ↦ mul_assoc _ _ _
  have hBi : ∀ N, Integrable (markB N) (M N).P.toMeasure := fun N ↦ by
    rw [hmarkB]
    exact (hP2 N).integrable_mul (hLL2 N)
  have hPΦ : ∀ N b₀ b₁, Integrable (fun ω ↦ P N (Φ N b₀ b₁ ω) * LL N ω) (M N).P.toMeasure :=
    fun N b₀ b₁ ↦ ((hP2 N).comp_measurePreserving (hΦ N b₀ b₁)).integrable_mul (hLL2 N)
  -- the sign flips
  set s : Bool → ℝ := fun b ↦ if b then -1 else 1 with hs
  have hflip : ∀ N b₀ b₁, ∫ ω, P N (Φ N b₀ b₁ ω) * LL N ω ∂(M N).P.toMeasure =
      s b₀ * s b₁ * ∫ ω, markB N ω ∂(M N).P.toMeasure := fun N b₀ b₁ ↦ by
    have hss : ∀ b, s b * s b = 1 := fun b ↦ by cases b <;> simp [hs]
    have hLLΦ : ∀ ω, LL N (Φ N b₀ b₁ ω) = s b₀ * s b₁ * LL N ω := fun ω ↦ by
      have h := scgrad_mark_flip (γ N) (m N) (k₀ := k₀) (k₁ := k₀ + 1) (by omega) b₀ b₁ ω e₁
        xstar (Pi.single ⟨1, by omega⟩ 1)
      change L N k₀ (Φ N b₀ b₁ ω) * L N (k₀ + 1) (Φ N b₀ b₁ ω) = _
      rw [show L N k₀ (Φ N b₀ b₁ ω) = s b₀ * L N k₀ ω from h.1,
        show L N (k₀ + 1) (Φ N b₀ b₁ ω) = s b₁ * L N (k₀ + 1) ω from h.2]
      simp only [hLL]
      ring
    have h : ∫ ω, markB N ω ∂(M N).P.toMeasure =
        ∫ ω, markB N (Φ N b₀ b₁ ω) ∂(M N).P.toMeasure := by
      conv_lhs => rw [← (hΦ N b₀ b₁).map_eq]
      refine integral_map (hΦ N b₀ b₁).aemeasurable ?_
      rw [(hΦ N b₀ b₁).map_eq]
      exact (hBi N).aestronglyMeasurable
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [hmarkB, hLLΦ]
    linear_combination (-(P N (Φ N b₀ b₁ ω) * LL N ω) * (s b₁ * s b₁)) * hss b₀ -
      (P N (Φ N b₀ b₁ ω) * LL N ω) * hss b₁
  -- the second variation
  set δP : ℕ → (ℤ → ShellField d) → ℝ := fun N ω ↦ ∫ x in cube (0 : Vec d) 0,
    (secondVariation (M N).nu_pos (m N) k₀ (k₀ + 1) ω x *ᵥ e₁) ⬝ᵥ φ x with hδP
  have hcol : ∀ N ω, MemLp (fun x ↦ gradMatrix (M N).nu_pos (m N) ω ((3 : ℝ) ^ (m N) • x) *ᵥ e₁)
      2 (volume.restrict (cube (0 : Vec d) 0)) := fun N ω ↦
    scgrad_memLp_column (M N).nu_pos (m N) ω e₁
  have hsv : ∀ N ω x, secondVariation (M N).nu_pos (m N) k₀ (k₀ + 1) ω x *ᵥ e₁ =
      (1 / 4 : ℝ) •
        (gradMatrix (M N).nu_pos (m N) (Φ N false false ω) ((3 : ℝ) ^ (m N) • x) *ᵥ e₁ -
          gradMatrix (M N).nu_pos (m N) (Φ N false true ω) ((3 : ℝ) ^ (m N) • x) *ᵥ e₁ -
          gradMatrix (M N).nu_pos (m N) (Φ N true false ω) ((3 : ℝ) ^ (m N) • x) *ᵥ e₁ +
          gradMatrix (M N).nu_pos (m N) (Φ N true true ω) ((3 : ℝ) ^ (m N) • x) *ᵥ e₁) :=
    fun N ω x ↦ by
      simp only [secondVariation, hΦdef, smul_mulVec, sub_mulVec, add_mulVec]
  have hsvm : ∀ N ω, MemLp (fun x ↦ secondVariation (M N).nu_pos (m N) k₀ (k₀ + 1) ω x *ᵥ e₁) 2
      (volume.restrict (cube (0 : Vec d) 0)) := fun N ω ↦ by
    simp only [hsv]
    exact ((((hcol N _).sub (hcol N _)).sub (hcol N _)).add (hcol N _)).const_smul (1 / 4 : ℝ)
  have hδ : ∀ N ω, δP N ω = (1 / 4 : ℝ) * (P N (Φ N false false ω) - P N (Φ N false true ω) -
      P N (Φ N true false ω) + P N (Φ N true true ω)) := fun N ω ↦ by
    have hi := fun b₀ b₁ ↦ hdot _ (hcol N (Φ N b₀ b₁ ω))
    simp only [hδP, hP, hsv, smul_dotProduct, add_dotProduct, sub_dotProduct, smul_eq_mul]
    rw [integral_const_mul, integral_add (((hi _ _).sub' (hi _ _)).sub' (hi _ _)) (hi _ _),
      integral_sub ((hi _ _).sub' (hi _ _)) (hi _ _), integral_sub (hi _ _) (hi _ _)]
  have hmarkδ : ∀ N, markδB N = fun ω ↦ (1 / 4 : ℝ) *
      (P N (Φ N false false ω) * LL N ω - P N (Φ N false true ω) * LL N ω -
        P N (Φ N true false ω) * LL N ω + P N (Φ N true true ω) * LL N ω) := fun N ↦
    funext fun ω ↦ by
      change δP N ω * L N k₀ ω * L N (k₀ + 1) ω = _
      rw [mul_assoc, hδ]
      change _ * LL N ω = _
      ring
  have hδi : ∀ N, Integrable (markδB N) (M N).P.toMeasure := fun N ↦ by
    rw [hmarkδ]
    exact ((((hPΦ N _ _).sub' (hPΦ N _ _)).sub' (hPΦ N _ _)).add (hPΦ N _ _)).const_mul _
  have hEq : ∀ N, ∫ ω, markB N ω ∂(M N).P.toMeasure = ∫ ω, markδB N ω ∂(M N).P.toMeasure :=
    fun N ↦ by
      have hi := hPΦ N
      rw [hmarkδ, integral_const_mul,
        integral_add (((hi _ _).sub' (hi _ _)).sub' (hi _ _)) (hi _ _),
        integral_sub ((hi _ _).sub' (hi _ _)) (hi _ _), integral_sub (hi _ _) (hi _ _),
        hflip, hflip, hflip, hflip]
      simp only [hs, Bool.false_eq_true, ite_true, ite_false]
      ring
  refine ⟨fun N ↦ ⟨hBi N, hδi N, hEq N⟩, ?_⟩
  -- the limit
  set X : ℕ → (ℤ → ShellField d) → ℝ := fun N ω ↦ ∫ x in cube (0 : Vec d) 0,
    shellResponseGrad (fun y ↦ J N k₀ ω y *ᵥ V N (k₀ + 1) ω y +
      J N (k₀ + 1) ω y *ᵥ V N k₀ ω y) x ⬝ᵥ φ x with hX
  have hXm : ∀ N, Measurable (X N) := fun N ↦ by
    have h : X N = fun ω ↦ -∫ x in cube (0 : Vec d) 0,
        (J N k₀ ω x *ᵥ V N (k₀ + 1) ω x + J N (k₀ + 1) ω x *ᵥ V N k₀ ω x) ⬝ᵥ φ x :=
      funext fun ω ↦ scgrad_integral_response h𝔥 h𝔥c (h𝔥s.trans hsub)
        (scgrad_memLp_mixed (γ N) (m N) k₀ (k₀ + 1) ω e₁)
    rw [h]
    exact (scgrad_measurable_mixed (γ N) (m N) k₀ (k₀ + 1) e₁ hφc).neg
  set Y : ℕ → (ℤ → ShellField d) → ℝ := fun N ω ↦ (γ N)⁻¹ * δP N ω - c₀ ^ 2 * X N ω with hY
  have hYm : ∀ N, Measurable (Y N) := fun N ↦ by
    have h : Measurable (δP N) := by
      rw [funext (hδ N)]
      exact ((((hPm N).comp (hΦ N _ _).measurable).sub ((hPm N).comp (hΦ N _ _).measurable)).sub
        ((hPm N).comp (hΦ N _ _).measurable) |>.add
          ((hPm N).comp (hΦ N _ _).measurable)).const_mul _
    exact (h.const_mul _).sub ((hXm N).const_mul _)
  -- `Y = ∫_D (γ⁻¹δB e₁ - c₀²A) · φ` is controlled by the negative norm
  obtain ⟨Cφ, hCφ, Htest⟩ := scgrad_enorm_pairing_le h𝔥 h𝔥c (⟨0, by omega⟩ : Fin d)
  have hlim := tendsto_secondVariation d hd cstar hcstar k₀ (k₀ + 1) (by omega) μ₀ γ hγ hγ0 M hM
    hRot hlaw m ρ₀ hρ₀ hϱ e₁ he₁ 2 le_rfl
  set Z : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ ω, MatrixChaos.sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
      (cube (0 : Vec d) 0).indicator
        (fun y ↦ (γ N)⁻¹ • (secondVariation (M N).nu_pos (m N) k₀ (k₀ + 1) ω y *ᵥ e₁) -
          c₀ ^ 2 • shellResponseGrad (fun z ↦ J N k₀ ω z *ᵥ V N (k₀ + 1) ω z +
            J N (k₀ + 1) ω z *ᵥ V N k₀ ω z) y)
        (WithLp.ofLp x) ⬝ᵥ (MatrixChaos.testMatrix Φ x *ᵥ e₁)) ^ (2 : ℝ) ∂(M N).P.toMeasure
    with hZ
  have hZ0 : Tendsto Z atTop (𝓝 0) := hlim
  have hYZ : ∀ N, ∫⁻ ω, ‖Y N ω‖ₑ ^ (2 : ℝ) ∂(M N).P.toMeasure ≤ Cφ ^ (2 : ℝ) * Z N := fun N ↦ by
    rw [hZ, ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two hCφ)]
    refine lintegral_mono fun ω ↦ ?_
    dsimp only
    rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    refine ENNReal.rpow_le_rpow ?_ zero_le_two
    set A : Vec d → Vec d := shellResponseGrad (fun z ↦ J N k₀ ω z *ᵥ V N (k₀ + 1) ω z +
      J N (k₀ + 1) ω z *ᵥ V N k₀ ω z) with hA
    have h : Y N ω = ∫ y in cube (0 : Vec d) 0,
        ((γ N)⁻¹ • (secondVariation (M N).nu_pos (m N) k₀ (k₀ + 1) ω y *ᵥ e₁) -
          c₀ ^ 2 • A y) ⬝ᵥ φ y := by
      have h1 := (hdot _ (hsvm N ω)).const_mul (γ N)⁻¹
      have h2 : Integrable (fun y ↦ c₀ ^ 2 * (A y ⬝ᵥ φ y))
          (volume.restrict (cube (0 : Vec d) 0)) :=
        (hdot A (sodir_memLp_grad _)).const_mul _
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [integral_sub h1 h2, integral_const_mul, integral_const_mul]
    rw [h]
    exact Htest _
  have hR : Tendsto (fun N ↦ (Cφ ^ (2 : ℝ) * Z N) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)) atTop
      (𝓝 0) := by
    have h1 := (ENNReal.Tendsto.const_mul (a := Cφ ^ (2 : ℝ)) hZ0
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg zero_le_two hCφ))).ennrpow_const (1 / 2)
    rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    have h2 := ENNReal.Tendsto.mul_const (b := C ^ (1 / 2 : ℝ)) h1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCt))
    rwa [zero_mul] at h2
  have hc₀ : c₀ ^ 2 ≠ 0 := by
    have : 0 < cstar * (1 + ρ₀) := mul_pos hcstar.1 (by linarith)
    exact pow_ne_zero _ (Real.rpow_pos_of_pos this _).ne'
  refine squeeze_zero_norm' ?_ ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hR)
  filter_upwards [hZ0.eventually_lt_const ENNReal.zero_lt_top,
    hR.eventually_lt_const ENNReal.zero_lt_top] with N hN hRN
  have hY2 : MemLp (Y N) 2 (M N).P.toMeasure :=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (hYm N).aestronglyMeasurable).2 ((hYZ N).trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg zero_le_two hCφ) hN))
  have hYL : Integrable (fun ω ↦ Y N ω * LL N ω) (M N).P.toMeasure := hY2.integrable_mul (hLL2 N)
  have hδL : Integrable (fun ω ↦ δP N ω * LL N ω) (M N).P.toMeasure := by
    refine (hδi N).congr (Eventually.of_forall fun ω ↦ ?_)
    exact mul_assoc _ _ _
  have hXL : Integrable (fun ω ↦ X N ω * LL N ω) (M N).P.toMeasure := by
    refine (((hδL.const_mul (γ N)⁻¹).sub' hYL).const_mul (c₀ ^ 2)⁻¹).congr
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [hY]
    rw [show (γ N)⁻¹ * (δP N ω * LL N ω) - ((γ N)⁻¹ * δP N ω - c₀ ^ 2 * X N ω) * LL N ω =
      c₀ ^ 2 * (X N ω * LL N ω) by ring, inv_mul_cancel_left₀ hc₀]
  have hval : (γ N)⁻¹ * ∫ ω, markB N ω ∂(M N).P.toMeasure - c₀ ^ 2 * 𝔐A N =
      ∫ ω, Y N ω * LL N ω ∂(M N).P.toMeasure := by
    have h1 : ∫ ω, markδB N ω ∂(M N).P.toMeasure = ∫ ω, δP N ω * LL N ω ∂(M N).P.toMeasure :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ mul_assoc _ _ _)
    have h2 : 𝔐A N = ∫ ω, X N ω * LL N ω ∂(M N).P.toMeasure :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ mul_assoc _ _ _)
    rw [hEq, h1, h2, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hδL.const_mul _) (hXL.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [hY]
    ring
  rw [hval, ← toReal_enorm]
  refine ENNReal.toReal_mono hRN.ne ((enorm_integral_le_lintegral_enorm _).trans ?_)
  simp only [enorm_mul]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (M N).P.toMeasure Real.HolderConjugate.two_two
    (hYm N).enorm.aemeasurable (hLLm N).enorm.aemeasurable).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (hYZ N) (by norm_num))
    (ENNReal.rpow_le_rpow (hLLC N) (by norm_num))

end

end IntermittentField.Provider
