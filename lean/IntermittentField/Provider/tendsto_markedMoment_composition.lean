module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsSingleShellMap
public import IntermittentField.Frozen.Defs.compositionPotential
import IntermittentField.Second.CompLim.Main
import IntermittentField.Second.MarkComp.Limit
import IntermittentField.Second.MarkComp.Shells
import IntermittentField.Second.Meas.Basic
import IntermittentField.Second.Dirichlet.Shell
import IntermittentField.Second.Frac.Energy
import AnomalousScaling.Model.Basic.Domains

/-! # Proof of `IntermittentField.tendsto_markedMoment_composition`

`sections/10-second.tex:144-150`. The limit of `γ_N⁻¹ δU` is (e.second.comp) (`sbcomp_tendsto`); the
limit argument against the marks, with the inner map on its own factor, is `sccomp_shells`. The
statements without `Ψ` are the case `Ψ = id`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- A composition of jointly measurable maps with parameters is jointly measurable. -/
private theorem sccomp_measurable_foldl {α E ι : Type*} [MeasurableSpace α] [MeasurableSpace E]
    (f : ι → α → E → E) (hf : ∀ j, Measurable fun r : α × E ↦ f j r.1 r.2) (l : List ι)
    (G : α → E → E) (hG : Measurable fun r : α × E ↦ G r.1 r.2) :
    Measurable fun r : α × E ↦ l.foldl (fun F j ↦ f j r.1 ∘ F) (G r.1) r.2 := by
  induction l generalizing G with
  | nil => exact hG
  | cons j l ih => exact ih (fun a ↦ f j a ∘ G a) ((hf j).comp (measurable_fst.prodMk hG))

/-- The sign difference of four points of `D` has norm at most `1`. -/
private theorem sccomp_norm_delta {F : Bool → Bool → Vec d}
    (hF : ∀ s₀ s₁, F s₀ s₁ ∈ cube (0 : Vec d) 0) : ‖sbexpDelta F‖ ≤ 1 := by
  have h (s₀ s₁ : Bool) : ‖F s₀ s₁‖ ≤ 1 / 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ (sofrac_mem_cube.1 (hF s₀ s₁) i).le
  rw [sbexpDelta, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h4 := (norm_add_le (F true true - F true false - F false true) (F false false)).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  linarith [h true true, h true false, h false true, h false false]

theorem tendsto_markedMoment_composition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ : ℕ) (μ₀ : Measure (ShellField d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (c₀ : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    let e₁ : Vec d := Pi.single ⟨0, by omega⟩ 1
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    ∀ (n : ℕ) (ι : Fin n → ℕ), Function.Injective ι → ∀ j₀ j₁ : Fin n, ι j₀ = k₀ → ι j₁ = k₀ + 1 →
    ∀ {Ω' : Fin n → Type} [∀ j, MeasurableSpace (Ω' j)] (Q : ∀ j, Measure (Ω' j))
      [∀ j, IsProbabilityMeasure (Q j)]
      (Φ : ∀ j, ℕ → Bool → (ℤ → ShellField d) → Ω' j → Vec d → Vec d),
      (∀ j, IsSingleShellMap M γ m (ι j) c₀ (Q j) (Φ j)) →
    let J : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let L : ℕ → ℕ → (ℤ → ShellField d) → ℝ := fun N k ω ↦
      fderiv ℝ (shellResponseC1 fun x ↦ J N k ω x *ᵥ e₁) xstar (Pi.single ⟨1, by omega⟩ 1)
    let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
    let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
    let 𝔐C : ℕ → ℕ → ℕ → ℝ := fun N i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
        compositionPotential (J N i ω) (J N j ω) e₁ x * lap𝔥 x) * L N k₀ ω * L N (k₀ + 1) ω
          ∂(M N).P.toMeasure
    let U : ℕ → Bool → Bool → (ℤ → ShellField d) → (∀ j, Ω' j) → Vec d → Vec d :=
      fun N s₀ s₁ ω ω' ↦ (List.ofFn fun j : Fin n ↦
        Φ j N (if j = j₀ then s₀ else if j = j₁ then s₁ else true) ω (ω' j)).foldl
          (fun F g ↦ g ∘ F) id
    let δ : (Bool → Bool → Vec d → Vec d) → Vec d → Vec d := fun F x ↦
      (1 / 4 : ℝ) • (F true true x - F true false x - F false true x + F false false x)
    let pairD : (Vec d → Vec d) → ℝ := fun F ↦ -∫ x in cube (0 : Vec d) 0, e₁ ⬝ᵥ F x * lap𝔥 x
    (j₁ < j₀ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂((M N).P.toMeasure.prod (Measure.pi Q)) -
        c₀ ^ 2 * 𝔐C N k₀ (k₀ + 1)) atTop (𝓝 0)) ∧
    (j₀ < j₁ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂((M N).P.toMeasure.prod (Measure.pi Q)) -
        c₀ ^ 2 * 𝔐C N (k₀ + 1) k₀) atTop (𝓝 0)) ∧
    ∀ {Ω'' : Type} [MeasurableSpace Ω''] (R : Measure Ω'') [IsProbabilityMeasure R]
      (Ψ : ℕ → Ω'' → Vec d → Vec d),
      (∀ N, Measurable fun q : Ω'' × Vec d ↦ Ψ N q.1 q.2) →
      (∀ N ω'', MapsTo (Ψ N ω'') (cube (0 : Vec d) 0) (cube (0 : Vec d) 0)) →
      (∃ p : ℝ, 2 < p ∧ ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ cube (0 : Vec d) 0 →
        ∃ C : ℝ, ∀ N, ∫⁻ x in K', ∫⁻ ω'', ‖Ψ N ω'' x - x‖ₑ ^ p ∂R ≤
          ENNReal.ofReal (C * γ N ^ (p / 2))) →
      (j₁ < j₀ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦
          U N s₀ s₁ q.1 q.2.1 ∘ Ψ N q.2.2) * L N k₀ q.1 * L N (k₀ + 1) q.1
          ∂((M N).P.toMeasure.prod ((Measure.pi Q).prod R)) -
          c₀ ^ 2 * 𝔐C N k₀ (k₀ + 1)) atTop (𝓝 0)) ∧
      (j₀ < j₁ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦
          U N s₀ s₁ q.1 q.2.1 ∘ Ψ N q.2.2) * L N k₀ q.1 * L N (k₀ + 1) q.1
          ∂((M N).P.toMeasure.prod ((Measure.pi Q).prod R)) -
          c₀ ^ 2 * 𝔐C N (k₀ + 1) k₀) atTop (𝓝 0)) := by
  have : NeZero d := ⟨by omega⟩
  have _ := hcstar -- part of the statement; the argument does not use it
  intro e₁ xstar hxstar 𝔥 h𝔥 h𝔥c h𝔥s _ n ι _ j₀ j₁ h₀ h₁ Ω' _ Q _ Φ hΦ J L φ lap𝔥 𝔐C U δ pairD
  have hxD : xstar ∈ cube (0 : Vec d) 0 := sccomp_ball_subset (sccomp_cube_subset hxstar)
  have hK : IsCompact (Metric.closedBall (0 : Vec d) (1 / 4)) := isCompact_closedBall _ _
  -- the weight `Δ𝔥`
  have hφ (l : Fin d) : ContDiff ℝ (⊤ : ℕ∞) fun y ↦ φ y l :=
    (h𝔥.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
  have hw : Continuous lap𝔥 := continuous_finsetSum _ fun l _ ↦
    ((hφ l).continuous_fderiv (by simp)).clm_apply continuous_const
  have hw0 : ∀ x ∉ cube (0 : Vec d) (-2), lap𝔥 x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun l _ ↦ by
      have h : x ∉ tsupport fun y ↦ φ y l := fun h ↦
        hx (h𝔥s (tsupport_fderiv_apply_subset ℝ _ h))
      rw [fderiv_of_notMem_tsupport ℝ h]
      rfl
  -- `z_c = e₁ · (ψ_a·∇)ψ_b` is the component of the pathwise limit
  have hz (N a b : ℕ) (ω : ℤ → ShellField d) : ∀ x ∈ cube (0 : Vec d) 0,
      compositionPotential (J N a ω) (J N b ω) e₁ x =
        fderiv ℝ (shellPotential (J N a ω)) x (shellPotential (J N b ω) x) ⟨0, by omega⟩ := by
    intro x hx
    have hψ : DifferentiableAt ℝ (shellPotential (J N a ω)) x :=
      ((srmeas_contDiffOn_potential (sodir_unitShell_contDiff _ _ _ _)).contDiffAt
        ((Model.cube_isDomain (0 : Vec d) 0).1.mem_nhds hx)).differentiableAt one_ne_zero
    have h : fderiv ℝ (shellResponseC1 fun y ↦ J N a ω y *ᵥ e₁) x =
        (ContinuousLinearMap.proj (R := ℝ) (⟨0, by omega⟩ : Fin d)).comp
          (fderiv ℝ (shellPotential (J N a ω)) x) :=
      (hasFDerivAt_pi'.1 hψ.hasFDerivAt _).fderiv
    change _ = (ContinuousLinearMap.proj (R := ℝ) (⟨0, by omega⟩ : Fin d)).comp
      (fderiv ℝ (shellPotential (J N a ω)) x) (shellPotential (J N b ω) x)
    rw [← h]
    conv_rhs => rw [pi_eq_sum_univ' (shellPotential (J N b ω) x), map_sum]
    simp only [compositionPotential, map_smul, smul_eq_mul]
  -- the maps of `D`
  have hU (N : ℕ) (s₀ s₁ : Bool) (ω : ℤ → ShellField d) (ω' : ∀ j, Ω' j) :
      MapsTo (U N s₀ s₁ ω ω') (cube (0 : Vec d) 0) (cube (0 : Vec d) 0) := by
    refine List.foldlRecOn (motive := fun F ↦ MapsTo F (cube (0 : Vec d) 0) (cube (0 : Vec d) 0))
      _ _ (mapsTo_id _) fun F hF g hg ↦ ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
    exact ((hΦ j).2.2.1 N _ ω (ω' j)).comp hF
  have hUm (N : ℕ) (s₀ s₁ : Bool) :
      Measurable fun r : ((ℤ → ShellField d) × (∀ j, Ω' j)) × Vec d ↦
        U N s₀ s₁ r.1.1 r.1.2 r.2 := by
    have h := sccomp_measurable_foldl (α := (ℤ → ShellField d) × (∀ j, Ω' j)) (E := Vec d)
      (fun j q ↦ Φ j N (if j = j₀ then s₀ else if j = j₁ then s₁ else true) q.1 (q.2 j))
      (fun j ↦ ((hΦ j).2.1 N _).comp (f := fun r :
          ((ℤ → ShellField d) × (∀ j, Ω' j)) × Vec d ↦ ((r.1.1, r.1.2 j), r.2))
        ((measurable_fst.fst.prodMk ((measurable_pi_apply j).comp measurable_fst.snd)).prodMk
          measurable_snd)) (List.finRange n) (fun _ ↦ id) measurable_snd
    simpa only [U, List.ofFn_eq_map, List.foldl_map] using h
  -- the limit, for the inner map `Y` on an extra factor `Θ`
  have key (a b : ℕ) {Θ : Type} [MeasurableSpace Θ] (T : Measure Θ) [IsProbabilityMeasure T]
      (π : Θ → ∀ j, Ω' j) (hπ : Measurable π) (Y : ℕ → Θ → Vec d → Vec d)
      (hYm : ∀ N, Measurable fun r : Θ × Vec d ↦ Y N r.1 r.2)
      (hYD : ∀ N θ, MapsTo (Y N θ) (cube (0 : Vec d) 0) (cube (0 : Vec d) 0))
      (hYp : ∃ p : ℝ, 2 < p ∧ ∃ C : ℝ, ∀ N, ∫⁻ x in Metric.closedBall (0 : Vec d) (1 / 4),
        ∫⁻ θ, ‖Y N θ x - x‖ₑ ^ p ∂T ≤ ENNReal.ofReal (C * γ N ^ (p / 2)))
      (hS : Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ Metric.closedBall (0 : Vec d) (1 / 4),
        ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦ U N s₀ s₁ q.1 (π q.2) x) -
          c₀ ^ 2 • fderiv ℝ (shellPotential (J N a q.1)) x
            (shellPotential (J N b q.1) x)‖ₑ) ^ 2 ∂(M N).P.toMeasure.prod T) atTop (𝓝 0)) :
      Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 (π q.2) ∘ Y N q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂(M N).P.toMeasure.prod T - c₀ ^ 2 * 𝔐C N a b)
        atTop (𝓝 0) := by
    obtain ⟨p, hp, CY, hYp⟩ := hYp
    have h := sccomp_shells M hγ hγ0 hM μ₀ hlaw m k₀ a b (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩
      ⟨0, by omega⟩ hxD (sq_nonneg c₀) hw hw0 T
      (V := fun N q x ↦ sbexpDelta fun s₀ s₁ ↦ U N s₀ s₁ q.1 (π q.2) x)
      (fun N ↦ by
        have h (s₀ s₁ : Bool) :
            Measurable fun r : ((ℤ → ShellField d) × Θ) × Vec d ↦
              U N s₀ s₁ r.1.1 (π r.1.2) r.2 :=
          (hUm N s₀ s₁).comp (f := fun r : ((ℤ → ShellField d) × Θ) × Vec d ↦
              ((r.1.1, π r.1.2), r.2))
            ((measurable_fst.fst.prodMk (hπ.comp measurable_fst.snd)).prodMk measurable_snd)
        exact ((((h true true).sub (h true false)).sub (h false true)).add
          (h false false)).const_smul (1 / 4 : ℝ))
      (fun N q x hx ↦ sccomp_norm_delta fun s₀ s₁ ↦ hU N s₀ s₁ q.1 (π q.2) hx)
      hYm hYD hp hYp hS
    refine h.congr fun N ↦ congrArg₂ (· - ·)
      (congrArg ((γ N)⁻¹ * ·) (integral_congr_ae (Eventually.of_forall fun q ↦ ?_)))
      (congrArg (c₀ ^ 2 * ·) (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)))
    · change _ = pairD _ * L N k₀ q.1 * L N (k₀ + 1) q.1
      rw [mul_assoc]
      simp only [pairD, e₁, single_one_dotProduct]
      rfl
    · change _ = (-∫ x in cube (0 : Vec d) 0,
        compositionPotential (J N a ω) (J N b ω) e₁ x * lap𝔥 x) * L N k₀ ω * L N (k₀ + 1) ω
      rw [mul_assoc]
      refine congrArg (· * (L N k₀ ω * L N (k₀ + 1) ω)) (congrArg Neg.neg
        (setIntegral_congr_fun (Model.cube_isDomain (0 : Vec d) 0).1.measurableSet fun x hx ↦ ?_))
      exact congrArg (· * lap𝔥 x) (hz N a b ω x hx).symm
  -- (e.second.comp)
  have hsb := sbcomp_tendsto hγ hγ0 hM hlaw h₀ h₁ Q hΦ hK sccomp_ball_subset (p := 2) one_le_two
  simp only [ENNReal.rpow_two] at hsb
  -- without the inner map
  have hid (a b : ℕ) (hS : Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ Metric.closedBall (0 : Vec d) (1 / 4),
        ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2 x) -
          c₀ ^ 2 • fderiv ℝ (shellPotential (J N a q.1)) x
            (shellPotential (J N b q.1) x)‖ₑ) ^ 2
          ∂(M N).P.toMeasure.prod (Measure.pi Q)) atTop (𝓝 0)) :
      Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂(M N).P.toMeasure.prod (Measure.pi Q) -
        c₀ ^ 2 * 𝔐C N a b) atTop (𝓝 0) :=
    key a b (Measure.pi Q) id measurable_id (fun _ _ x ↦ x) (fun _ ↦ measurable_snd)
      (fun _ _ ↦ mapsTo_id _) ⟨3, by norm_num, 0, fun N ↦ by simp⟩ hS
  refine ⟨fun h ↦ hid _ _ (hsb.1 h), fun h ↦ hid _ _ (hsb.2 h), ?_⟩
  intro Ω'' _ R _ Ψ hΨm hΨD ⟨p, hp, hΨp⟩
  -- with the inner map, on the factor `(Ω'', R)`
  have hΨ (a b : ℕ) (hS : Tendsto (fun N ↦ ∫⁻ q,
        (⨆ x ∈ Metric.closedBall (0 : Vec d) (1 / 4),
          ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2 x) -
            c₀ ^ 2 • fderiv ℝ (shellPotential (J N a q.1)) x
              (shellPotential (J N b q.1) x)‖ₑ) ^ 2
          ∂(M N).P.toMeasure.prod (Measure.pi Q)) atTop (𝓝 0)) :
      Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2.1 ∘ Ψ N q.2.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂(M N).P.toMeasure.prod ((Measure.pi Q).prod R) -
        c₀ ^ 2 * 𝔐C N a b) atTop (𝓝 0) := by
    refine key a b ((Measure.pi Q).prod R) Prod.fst measurable_fst (fun N θ ↦ Ψ N θ.2)
      (fun N ↦ (hΨm N).comp (measurable_fst.snd.prodMk measurable_snd)) (fun N θ ↦ hΨD N θ.2)
      ⟨p, hp, ?_⟩ ?_
    · obtain ⟨C, hC⟩ := hΨp _ hK sccomp_ball_subset
      refine ⟨C, fun N ↦ le_of_eq_of_le (lintegral_congr fun x ↦ ?_) (hC N)⟩
      exact measurePreserving_snd.lintegral_comp
        (((((hΨm N).comp measurable_prodMk_right).sub_const x).enorm).pow_const p)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ ↦ zero_le)
        fun N ↦ ?_
      -- the integrand does not depend on `ω''`
      set F : (ℤ → ShellField d) × (∀ j, Ω' j) → ℝ≥0∞ := fun q ↦
        (⨆ x ∈ Metric.closedBall (0 : Vec d) (1 / 4),
          ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2 x) -
            c₀ ^ 2 • fderiv ℝ (shellPotential (J N a q.1)) x
              (shellPotential (J N b q.1) x)‖ₑ) ^ 2 with hF
      change ∫⁻ q, F (q.1, q.2.1) ∂(M N).P.toMeasure.prod ((Measure.pi Q).prod R) ≤
        ∫⁻ q, F q ∂(M N).P.toMeasure.prod (Measure.pi Q)
      rw [← (measurePreserving_prodAssoc (M N).P.toMeasure (Measure.pi Q) R).lintegral_comp_emb
        MeasurableEquiv.prodAssoc.measurableEmbedding]
      refine (lintegral_prod_le _).trans_eq (lintegral_congr fun q ↦ ?_)
      simp [MeasurableEquiv.prodAssoc]
  exact ⟨fun h ↦ hΨ _ _ (hsb.1 h), fun h ↦ hΨ _ _ (hsb.2 h)⟩

end

end IntermittentField.Provider
