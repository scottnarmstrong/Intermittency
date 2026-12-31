module

public import IntermittentField.Genealogy.Split.MomentU
public import IntermittentField.Genealogy.Split.Norm
public import IntermittentField.Genealogy.Config.Start
public import IntermittentField.Genealogy.Config.Trunk
public import IntermittentField.Frozen.tendsto_designLaw
public import IntermittentField.Frozen.tendsto_designPairLaw
import IntermittentField.Genealogy.Descent.Scales

/-! # Step 5 of Lemma 9.2: propagation from the starting scale `m₀` to `m` (`06:92`)

If the law of the cell tuple at the starting scale `m₀`, with the starting point `U₀` uniform on the cores of
the tiles of `□_{m₀-2}`, converges to `π₀`, then the law of the cell tuple at `m` with the starting point
`U^♯` uniform on the cores of the tiles of `□_{m-2}` converges to the law of `𝐀 · F_t`, `𝐀 ∼ π₀` independent
of the Brownian motion `F` (`tendsto_designLaw` applied to the design `gnsplitDesign`, with the normalization
`b_s → 1` removed on both sides). The same holds for the pair of cell tuples at the same starting point and
independent copies of the shells (`tendsto_designPairLaw`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- A bounded continuous function of an a.e. measurable map on a product, integrated against the product, is an
iterated integral. -/
theorem gnsplit_integral_prod_bcf {α Ω E : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] (μ : Measure α) (P : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] (F : α × Ω → E)
    (hF : AEMeasurable F (μ.prod P)) (g : E →ᵇ ℝ) :
    ∫ θ, g (F θ) ∂μ.prod P = ∫ u, ∫ ω, g (F (u, ω)) ∂P ∂μ :=
  integral_prod _ (Integrable.of_bound (g.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    ‖g‖ (Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _))

/-- A bounded continuous function integrated against the image of a product measure is an iterated integral. -/
theorem gnsplit_integral_map_prod {α Ω E : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] (μ : Measure α) (P : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] (F : α × Ω → E)
    (hF : AEMeasurable F (μ.prod P)) (g : E →ᵇ ℝ) :
    ∫ x, g x ∂(μ.prod P).map F = ∫ u, ∫ ω, g (F (u, ω)) ∂P ∂μ := by
  rw [integral_map hF g.continuous.aestronglyMeasurable]
  exact gnsplit_integral_prod_bcf μ P F hF g

/-- The design law at `s` as an iterated integral of the normalized cell tuple at `U^♯`. -/
theorem gnsplit_integral_designLaw [NeZero d] (M : ABKModel d) {k : ℕ} {n : Fin k → ℤ} {r : Fin k → Vec d}
    {lp h s : ℤ} (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp) (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp)
    (hs : lp + h + 2 ≤ s) (g : (Fin k → Mat d) →ᵇ ℝ) :
    ∫ x, g x ∂designLaw M (gnsplitDesign hh hn hr) s hs =
      ∫ u, ∫ ω, g ((meanFactor M s)⁻¹ • gnsplitB M s n r u ω) ∂M.P.toMeasure ∂gnsplitU d lp h s := by
  have hs' : lp + h ≤ s - 2 := by omega
  have := gnsplitU_isProbabilityMeasure (d := d) hh hs'
  have hB := gnsplit_aemeasurable_U M hh hn hr hs
  rw [gnsplit_designLaw_eq M hh hn hr hs]
  exact gnsplit_integral_map_prod _ _ _ (hB.const_smul (meanFactor M s)⁻¹ :
    AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦ (meanFactor M s)⁻¹ • gnsplitB M s n r p.1 p.2) _) g

/-- A bounded continuous function of an a.e. measurable map on `μ ⊗ (P ⊗ Q)` is a triple iterated integral. -/
theorem gnsplit_integral_prod_pair {α Ω Ω' E : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure α) (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (F : α × (Ω × Ω') → E)
    (hF : AEMeasurable F (μ.prod (P.prod Q))) (g : E →ᵇ ℝ) :
    ∫ θ, g (F θ) ∂μ.prod (P.prod Q) = ∫ u, ∫ ω, ∫ ω', g (F (u, (ω, ω'))) ∂Q ∂P ∂μ := by
  have hint : Integrable (fun θ ↦ g (F θ)) (μ.prod (P.prod Q)) :=
    Integrable.of_bound (g.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable) ‖g‖
      (Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)
  rw [integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_right_ae] with u hu
  exact integral_prod _ hu

/-- The pair design law as an integral of the normalized pair of cell tuples. -/
theorem gnsplit_integral_designPairLaw [NeZero d] (M : ABKModel d) {k : ℕ} {n : Fin k → ℤ} {r : Fin k → Vec d}
    {lp h s : ℤ} (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp) (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp)
    (hs : lp + h + 2 ≤ s) (g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ) :
    ∫ x, g x ∂designPairLaw M (gnsplitDesign hh hn hr) s hs =
      ∫ θ, g ((meanFactor M s)⁻¹ • (gnsplitB M s n r θ.1 θ.2.1, gnsplitB M s n r θ.1 θ.2.2))
        ∂(gnsplitU d lp h s).prod (M.P.toMeasure.prod M.P.toMeasure) := by
  have hs' : lp + h ≤ s - 2 := by omega
  have := gnsplitU_isProbabilityMeasure (d := d) hh hs'
  have hB := gnsplit_aemeasurable_U M hh hn hr hs
  rw [gnsplit_designPairLaw_eq M hh hn hr hs]
  have h1 := (gnsplit_ae_fst M.P.toMeasure hB).const_smul (meanFactor M s)⁻¹
  have h2 := (gnsplit_ae_snd M.P.toMeasure hB).const_smul (meanFactor M s)⁻¹
  exact integral_map (h1.prodMk h2) g.continuous.aestronglyMeasurable

/-- Second moments of pairs, eventually, from second moments of single copies. -/
theorem gnsplit_pair_moment_ev {α Ω' E : Type*} [MeasurableSpace α] [MeasurableSpace Ω'] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] (μ : ℕ → Measure α)
    (P : ℕ → Measure Ω') [∀ N, SFinite (μ N)] [∀ N, IsProbabilityMeasure (P N)] (B : ℕ → α × Ω' → E)
    (hB : ∀ N, AEMeasurable (B N) ((μ N).prod (P N)))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ p, ENNReal.ofReal (‖B N p‖ ^ 2) ∂(μ N).prod (P N) ≤ ENNReal.ofReal C) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ p : α × (Ω' × Ω'),
      ENNReal.ofReal (‖(B N (p.1, p.2.1), B N (p.1, p.2.2))‖ ^ 2) ∂(μ N).prod ((P N).prod (P N)) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := hmom
  refine ⟨max C 0 + max C 0, ?_⟩
  filter_upwards [hC] with N hN
  exact gnsplit_pair_moment (hB N) (le_max_right _ _) (hN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- **Step 5 of Lemma 9.2** (`06:92`), one copy and two copies. The scales `m₀ N = gnsplitM0 (l_+ + h) m j₁ h`
are those of `tendsto_designLaw`; `π₀` is the limit law at `m₀` (Step 4). One copy: the limit at `m` is the law
of `𝐀 · F_t`. Two copies: `π₀` lives on the pair space and the limit is the law of `(𝐀¹ · F_t, 𝐀² · F'_t)`,
`F, F'` independent copies of the Brownian motion. -/
theorem gnsplit_propagate [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∀ (k : ℕ) [NeZero k] (R B : ℝ), 0 ≤ R → ∀ γ : ℕ → ℝ, (∀ N, 0 < γ N) → Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) → (∀ N, IsRotationInvariant (M N)) →
    ∀ (n : ℕ → Fin k → ℤ) (r : ℕ → Fin k → Vec d) (lp h : ℕ → ℤ), (∀ N, h N = blockLength κ (γ N)) →
    (∀ N i, n N i ≤ lp N) → (∀ N i, ‖r N i‖ ≤ (3 : ℝ) ^ lp N) → (∀ N, 1 ≤ h N) →
    (∀ N, ((3 : ℝ) ^ (lp N + h N)) ^ d ≤ 2 * (2 * gnsplitCore (lp N) (h N)) ^ d) →
    (∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R) →
    ∀ m : ℕ → ℤ,
    (∀ N, lp N + h N + 2 + ((j₁ : ℤ) - 1) * h N ≤ m N) →
    (∀ N i, height (M N).nu (γ N) cstar (m N) (n N i) ≤ B) → ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun N ↦ Real.log (profile (M N).nu (γ N) cstar (m N) /
      profile (M N).nu (γ N) cstar (gnsplitM0 (lp N + h N) (m N) j₁ (h N)))) atTop (𝓝 t) →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    (∀ π₀ : Measure (Fin k → Mat d), IsProbabilityMeasure π₀ →
      (∀ g : (Fin k → Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, g (gnsplitB (M N)
        (gnsplitM0 (lp N + h N) (m N) j₁ (h N)) (n N) (r N) u ω) ∂(M N).P.toMeasure ∂gnsplitU d (lp N) (h N)
        (gnsplitM0 (lp N + h N) (m N) j₁ (h N))) atTop (𝓝 (∫ x, g x ∂π₀))) →
      ∀ g : (Fin k → Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ u, ∫ ω, g (gnsplitB (M N) (m N) (n N) (r N) u ω) ∂(M N).P.toMeasure
          ∂gnsplitU d (lp N) (h N) (m N)) atTop
          (𝓝 (∫ A, ∫ ω₀, g (fun j ↦ A j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀) ∂P₀ ∂π₀))) ∧
    ∀ π₀ : Measure ((Fin k → Mat d) × (Fin k → Mat d)), IsProbabilityMeasure π₀ →
      (∀ g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, ∫ ω',
        g (gnsplitB (M N) (gnsplitM0 (lp N + h N) (m N) j₁ (h N)) (n N) (r N) u ω,
          gnsplitB (M N) (gnsplitM0 (lp N + h N) (m N) j₁ (h N)) (n N) (r N) u ω')
        ∂(M N).P.toMeasure ∂(M N).P.toMeasure ∂gnsplitU d (lp N) (h N)
        (gnsplitM0 (lp N + h N) (m N) j₁ (h N))) atTop (𝓝 (∫ x, g x ∂π₀))) →
      ∀ g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ u, ∫ ω, ∫ ω', g (gnsplitB (M N) (m N) (n N) (r N) u ω,
          gnsplitB (M N) (m N) (n N) (r N) u ω') ∂(M N).P.toMeasure ∂(M N).P.toMeasure
          ∂gnsplitU d (lp N) (h N) (m N)) atTop
          (𝓝 (∫ A, ∫ ω₀, ∫ ω₀', g ((fun j ↦ A.1 j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀),
            (fun j ↦ A.2 j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀')) ∂P₀ ∂P₀ ∂π₀)) := by
  obtain ⟨J₁a, ha⟩ := tendsto_designLaw d hd cstar hcstar κ hκ
  obtain ⟨J₁p, hap⟩ := tendsto_designPairLaw d hd cstar hcstar κ hκ
  obtain ⟨J₁b, hb⟩ := gnsplit_meanFactor_tendsto d hd cstar hcstar κ hκ
  refine ⟨max (max J₁a J₁p) J₁b, fun J j₀ j₁ hJ₁ hJ hj₀ hj₁ k _ R B hR γ hγ hγ0 M hM hRot n r lp h hhdef
    hn hr hh hε hmol m hm hB t ht hlog Ω₀ _ P₀ _ G₀ hG₀ ↦ ?_⟩
  have hJa : J₁a ≤ J := (le_max_left _ _).trans ((le_max_left _ _).trans hJ₁)
  have hJp : J₁p ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₁)
  have hJb : J₁b ≤ J := (le_max_right _ _).trans hJ₁
  have hj1 : (1 : ℤ) ≤ j₁ := by omega
  obtain rfl : h = fun N ↦ blockLength κ (γ N) := funext hhdef
  beta_reduce at *
  have hmamb : ∀ N, lp N + blockLength κ (γ N) + 2 ≤ m N := fun N ↦ by nlinarith [hm N, hh N]
  have hspec := fun N ↦ gnsplitM0_spec (nst := lp N + blockLength κ (γ N)) (m := m N) (j₁ := j₁)
    (h := blockLength κ (γ N)) (by linarith [hh N]) (hm N)
  have hm0amb : ∀ N, lp N + blockLength κ (γ N) + 2 ≤
      gnsplitM0 (lp N + blockLength κ (γ N)) (m N) j₁ (blockLength κ (γ N)) := fun N ↦ by
    nlinarith [(hspec N).1, hh N]
  have hm0le : ∀ N, gnsplitM0 (lp N + blockLength κ (γ N)) (m N) j₁ (blockLength κ (γ N)) ≤ m N :=
    fun N ↦ gnsplitM0_le (by linarith [hh N])
  set D : ∀ N, Design d k := fun N ↦ gnsplitDesign (hh N) (hn N) (hr N) with hD
  have hmarg : ∀ N, (D N).HasMarginalConstant 2 := fun N ↦ gnsplitDesign_marginal (hh N) (hn N) (hr N) (hε N)
  let nflat : ℕ → ℤ := fun N ↦ Finset.univ.inf' Finset.univ_nonempty (n N)
  have hnflat : ∀ N j, nflat N ≤ (D N).slot j := fun N j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  have hmolf : ∀ N, molecularRatio (M N).nu (γ N) cstar (nflat N + 2) ≤ R := fun N ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k)) (n N)
    simp only [nflat, hi]; exact hmol N i
  have hU : ∀ N, IsProbabilityMeasure (gnsplitU d (lp N) (blockLength κ (γ N)) (m N)) := fun N ↦
    gnsplitU_isProbabilityMeasure (hh N) (by linarith [hmamb N])
  have hU0 : ∀ N, IsProbabilityMeasure (gnsplitU d (lp N) (blockLength κ (γ N))
      (gnsplitM0 (lp N + blockLength κ (γ N)) (m N) j₁ (blockLength κ (γ N)))) := fun N ↦
    gnsplitU_isProbabilityMeasure (hh N) (by linarith [hm0amb N])
  -- the moment bounds at `m₀` and `m`
  have hmom0 := gnsplit_moment_seq hd cstar hcstar κ hκ hR B γ hγ hγ0 M hM hRot n r lp
    (fun N ↦ gnsplitM0 (lp N + blockLength κ (γ N)) (m N) j₁ (blockLength κ (γ N))) hn hr hh hε
    (fun N ↦ by linarith [hm0amb N]) hmol (fun N i ↦
      (gndesc_height_mono (hγ N) hcstar.1 (by linarith [hn N i, hh N, hm0amb N]) (hm0le N)).trans (hB N i))
  have hmom := gnsplit_moment_seq hd cstar hcstar κ hκ hR B γ hγ hγ0 M hM hRot n r lp m hn hr hh hε
    (fun N ↦ by linarith [hmamb N]) hmol hB
  set m0 : ℕ → ℤ := fun N ↦ gnsplitM0 (lp N + blockLength κ (γ N)) (m N) j₁ (blockLength κ (γ N)) with hm0
  have hAE0 : ∀ N, AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦ gnsplitB (M N) (m0 N) (n N) (r N) p.1 p.2)
      ((gnsplitU d (lp N) (blockLength κ (γ N)) (m0 N)).prod (M N).P.toMeasure) := fun N ↦
    gnsplitB_aemeasurable (M N) (fun i ↦ by linarith [hn N i, hh N, hm0amb N]) (r N) _
      fun i ↦ gnsplitU_ae_mem (hr N) (by linarith [hm0amb N]) i
  have hAE : ∀ N, AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦ gnsplitB (M N) (m N) (n N) (r N) p.1 p.2)
      ((gnsplitU d (lp N) (blockLength κ (γ N)) (m N)).prod (M N).P.toMeasure) := fun N ↦
    gnsplitB_aemeasurable (M N) (fun i ↦ by linarith [hn N i, hh N, hmamb N]) (r N) _
      fun i ↦ gnsplitU_ae_mem (hr N) (by linarith [hmamb N]) i
  have hc0 : Tendsto (fun N ↦ (meanFactor (M N) (m0 N))⁻¹) atTop (𝓝 1) := by
    simpa using (hb J j₀ j₁ hJb hJ hj₀ hj₁ γ hγ hγ0 M hM hRot m0).inv₀ one_ne_zero
  have hc : Tendsto (fun N ↦ (meanFactor (M N) (m N))⁻¹) atTop (𝓝 1) := by
    simpa using (hb J j₀ j₁ hJb hJ hj₀ hj₁ γ hγ hγ0 M hM hRot m).inv₀ one_ne_zero
  have hmul : Measurable fun q : Mat d × Mat d ↦ q.1 * q.2 :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun c _ ↦ by fun_prop
  have := hU
  have := hU0
  refine ⟨fun π₀ _ hπ₀ g ↦ ?_, fun π₀ _ hπ₀ g ↦ ?_⟩
  · -- one copy: the limit law
    set Φ : (Fin k → Mat d) × Ω₀ → Fin k → Mat d := fun p j ↦
      p.1 j * MatrixChaos.brownianSL hG₀ t.toNNReal p.2 with hΦdef
    have hΦ : AEMeasurable Φ (π₀.prod P₀) := by
      refine aemeasurable_pi_iff.2 fun j ↦ ?_
      have h1 : AEMeasurable (fun p : (Fin k → Mat d) × Ω₀ ↦ p.1 j) (π₀.prod P₀) :=
        ((measurable_pi_apply j).comp measurable_fst).aemeasurable
      have h2 : AEMeasurable (fun p : (Fin k → Mat d) × Ω₀ ↦ MatrixChaos.brownianSL hG₀ t.toNNReal p.2)
          (π₀.prod P₀) :=
        (AEEqFun.aemeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact hmul.comp_aemeasurable (h1.prodMk h2)
    have hν : IsProbabilityMeasure ((π₀.prod P₀).map Φ) :=
      (Measure.isProbabilityMeasure_map_iff hΦ).2 inferInstance
    have hνint : ∀ g : (Fin k → Mat d) →ᵇ ℝ, ∫ x, g x ∂((π₀.prod P₀).map Φ) =
        ∫ A, ∫ ω₀, g (fun j ↦ A j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀) ∂P₀ ∂π₀ := fun g ↦
      gnsplit_integral_map_prod π₀ P₀ _ hΦ g
    -- the law at `m₀`, normalized
    have hdes0 : ∀ g : (Fin k → Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ U, g U ∂designLaw (M N) (D N) (m0 N)
        (hm0amb N)) atTop (𝓝 (∫ U, g U ∂π₀)) := fun g ↦ by
      refine (gnsplit_tendsto_smul (fun N ↦ (gnsplitU d (lp N) (blockLength κ (γ N)) (m0 N)).prod
        (M N).P.toMeasure) (fun N p ↦ gnsplitB (M N) (m0 N) (n N) (r N) p.1 p.2) hAE0
        (fun N ↦ (meanFactor (M N) (m0 N))⁻¹) hc0 hmom0 π₀
        (fun g' ↦ (hπ₀ g').congr fun N ↦ (gnsplit_integral_prod_bcf _ _ _ (hAE0 N) g').symm) g).congr
        fun N ↦ ?_
      exact (gnsplit_integral_prod_bcf _ _ (fun p ↦ (meanFactor (M N) (m0 N))⁻¹ •
        gnsplitB (M N) (m0 N) (n N) (r N) p.1 p.2) ((hAE0 N).const_smul (meanFactor (M N) (m0 N))⁻¹ :
          AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦
            (meanFactor (M N) (m0 N))⁻¹ • gnsplitB (M N) (m0 N) (n N) (r N) p.1 p.2) _) g).trans
        (gnsplit_integral_designLaw (M N) (hh N) (hn N) (hr N) (hm0amb N) g).symm
    have key := ha J j₀ j₁ hJa hJ hj₀ hj₁ k 2 R B γ hγ hγ0 M hM hRot nflat hmolf D hmarg hnflat m
      hmamb (fun N j ↦ hB N j) hm0amb t ht hlog π₀ inferInstance hdes0 Ω₀ P₀ G₀ hG₀
    have hweakm := gnsplit_tendsto_of_smul (fun N ↦ (gnsplitU d (lp N) (blockLength κ (γ N)) (m N)).prod
        (M N).P.toMeasure) (fun N p ↦ gnsplitB (M N) (m N) (n N) (r N) p.1 p.2) hAE
        (fun N ↦ (meanFactor (M N) (m N))⁻¹) hc hmom ((π₀.prod P₀).map Φ) (fun g' ↦ by
          refine (hνint g').symm ▸ ?_
          refine (key.1 g').congr fun N ↦ ?_
          exact (gnsplit_integral_designLaw (M N) (hh N) (hn N) (hr N) (hmamb N) g').trans
            (gnsplit_integral_prod_bcf _ _ (fun p ↦ (meanFactor (M N) (m N))⁻¹ •
              gnsplitB (M N) (m N) (n N) (r N) p.1 p.2) ((hAE N).const_smul (meanFactor (M N) (m N))⁻¹ :
                AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦
                  (meanFactor (M N) (m N))⁻¹ • gnsplitB (M N) (m N) (n N) (r N) p.1 p.2) _) g').symm) g
    rw [← hνint g]
    exact hweakm.congr fun N ↦ gnsplit_integral_prod_bcf _ _ _ (hAE N) g
  · -- pairs of copies
    have hP2 : ∀ N, IsProbabilityMeasure ((gnsplitU d (lp N) (blockLength κ (γ N)) (m N)).prod
        ((M N).P.toMeasure.prod (M N).P.toMeasure)) := fun N ↦ inferInstance
    have hP20 : ∀ N, IsProbabilityMeasure ((gnsplitU d (lp N) (blockLength κ (γ N)) (m0 N)).prod
        ((M N).P.toMeasure.prod (M N).P.toMeasure)) := fun N ↦ inferInstance
    set Bp0 : ∀ N, Vec d × (ℤ → ShellField d) × (ℤ → ShellField d) → (Fin k → Mat d) × (Fin k → Mat d) :=
      fun N p ↦ (gnsplitB (M N) (m0 N) (n N) (r N) p.1 p.2.1, gnsplitB (M N) (m0 N) (n N) (r N) p.1 p.2.2)
      with hBp0
    set Bp : ∀ N, Vec d × (ℤ → ShellField d) × (ℤ → ShellField d) → (Fin k → Mat d) × (Fin k → Mat d) :=
      fun N p ↦ (gnsplitB (M N) (m N) (n N) (r N) p.1 p.2.1, gnsplitB (M N) (m N) (n N) (r N) p.1 p.2.2)
      with hBp
    have hAEp0 : ∀ N, AEMeasurable (Bp0 N) ((gnsplitU d (lp N) (blockLength κ (γ N)) (m0 N)).prod
        ((M N).P.toMeasure.prod (M N).P.toMeasure)) := fun N ↦
      (gnsplit_ae_fst _ (hAE0 N)).prodMk (gnsplit_ae_snd _ (hAE0 N))
    have hAEp : ∀ N, AEMeasurable (Bp N) ((gnsplitU d (lp N) (blockLength κ (γ N)) (m N)).prod
        ((M N).P.toMeasure.prod (M N).P.toMeasure)) := fun N ↦
      (gnsplit_ae_fst _ (hAE N)).prodMk (gnsplit_ae_snd _ (hAE N))
    have hmomp0 := gnsplit_pair_moment_ev (fun N ↦ gnsplitU d (lp N) (blockLength κ (γ N)) (m0 N))
      (fun N ↦ (M N).P.toMeasure) _ hAE0 hmom0
    have hmomp := gnsplit_pair_moment_ev (fun N ↦ gnsplitU d (lp N) (blockLength κ (γ N)) (m N))
      (fun N ↦ (M N).P.toMeasure) _ hAE hmom
    -- the limit law
    set Φ : ((Fin k → Mat d) × (Fin k → Mat d)) × (Ω₀ × Ω₀) → (Fin k → Mat d) × (Fin k → Mat d) := fun p ↦
      ((fun j ↦ p.1.1 j * MatrixChaos.brownianSL hG₀ t.toNNReal p.2.1),
        (fun j ↦ p.1.2 j * MatrixChaos.brownianSL hG₀ t.toNNReal p.2.2)) with hΦdef
    have hΦ : AEMeasurable Φ (π₀.prod (P₀.prod P₀)) := by
      have hF1 : AEMeasurable (fun p : ((Fin k → Mat d) × (Fin k → Mat d)) × (Ω₀ × Ω₀) ↦
          MatrixChaos.brownianSL hG₀ t.toNNReal p.2.1) (π₀.prod (P₀.prod P₀)) :=
        (AEEqFun.aemeasurable _).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      have hF2 : AEMeasurable (fun p : ((Fin k → Mat d) × (Fin k → Mat d)) × (Ω₀ × Ω₀) ↦
          MatrixChaos.brownianSL hG₀ t.toNNReal p.2.2) (π₀.prod (P₀.prod P₀)) :=
        (AEEqFun.aemeasurable _).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      refine AEMeasurable.prodMk (aemeasurable_pi_iff.2 fun j ↦ ?_) (aemeasurable_pi_iff.2 fun j ↦ ?_)
      · exact hmul.comp_aemeasurable
          ((((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)).aemeasurable).prodMk hF1)
      · exact hmul.comp_aemeasurable
          ((((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).aemeasurable).prodMk hF2)
    have hν : IsProbabilityMeasure ((π₀.prod (P₀.prod P₀)).map Φ) :=
      (Measure.isProbabilityMeasure_map_iff hΦ).2 inferInstance
    have hνint : ∀ g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ, ∫ x, g x ∂((π₀.prod (P₀.prod P₀)).map Φ) =
        ∫ A, ∫ ω₀, ∫ ω₀', g ((fun j ↦ A.1 j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀),
          (fun j ↦ A.2 j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀')) ∂P₀ ∂P₀ ∂π₀ := fun g ↦ by
      rw [integral_map hΦ g.continuous.aestronglyMeasurable]
      exact gnsplit_integral_prod_pair π₀ P₀ P₀ Φ hΦ g
    -- the law at `m₀`, normalized
    have hdes0 : ∀ g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ, Tendsto (fun N ↦ ∫ U, g U ∂designPairLaw (M N)
        (D N) (m0 N) (hm0amb N)) atTop (𝓝 (∫ U, g U ∂π₀)) := fun g ↦ by
      refine (gnsplit_tendsto_smul (fun N ↦ (gnsplitU d (lp N) (blockLength κ (γ N)) (m0 N)).prod
        ((M N).P.toMeasure.prod (M N).P.toMeasure)) Bp0 hAEp0 (fun N ↦ (meanFactor (M N) (m0 N))⁻¹) hc0 hmomp0 π₀
        (fun g' ↦ (hπ₀ g').congr fun N ↦ (gnsplit_integral_prod_pair _ _ _ _ (hAEp0 N) g').symm) g).congr
        fun N ↦ ?_
      exact (gnsplit_integral_designPairLaw (M N) (hh N) (hn N) (hr N) (hm0amb N) g).symm
    have key := hap J j₀ j₁ hJp hJ hj₀ hj₁ k 2 R B γ hγ hγ0 M hM hRot nflat hmolf D hmarg hnflat m
      hmamb (fun N j ↦ hB N j) hm0amb t ht hlog π₀ inferInstance hdes0 Ω₀ P₀ G₀ hG₀
    have hweakm := gnsplit_tendsto_of_smul (fun N ↦ (gnsplitU d (lp N) (blockLength κ (γ N)) (m N)).prod
        ((M N).P.toMeasure.prod (M N).P.toMeasure)) Bp hAEp
        (fun N ↦ (meanFactor (M N) (m N))⁻¹) hc hmomp ((π₀.prod (P₀.prod P₀)).map Φ) (fun g' ↦ by
          refine (hνint g').symm ▸ ?_
          refine (key.1 g').congr fun N ↦ ?_
          exact gnsplit_integral_designPairLaw (M N) (hh N) (hn N) (hr N) (hmamb N) g') g
    rw [← hνint g]
    exact hweakm.congr fun N ↦ gnsplit_integral_prod_pair _ _ _ _ (hAEp N) g

end IntermittentField
