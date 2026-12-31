module

public import IntermittentField.Genealogy.Split.Step4.Class
import IntermittentField.Genealogy.Split.Law
import IntermittentField.Genealogy.Split.Start.Dens
import IntermittentField.Genealogy.Split.Propagate
import IntermittentField.Genealogy.Split.Step4.Meas
import IntermittentField.Genealogy.Split.Step4.Prod
import IntermittentField.Genealogy.Split.Start.Product
import IntermittentField.Limits.Convergence.Products
import IntermittentField.Limits.Convergence.Tight

/-! # The law of the continuing marks at the starting scale (Step 4 of Lemma 9.2, `06:87-90`)

The pair law of `𝔹̃ = (𝔹̃_i)` (all marks continuing, classes `cl`) converges to `π₀ ⊗ π₀`, `π₀` the law of the
independent class tuples `π^{T_𝔠}`: products over the classes of bounded continuous functions of the two copies
(`gnsplit_product`, `gnsplit_class_ms`, `gnsplit_prod_tendsto`) and `cvlaw_of_products`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

private theorem gnsplit_abs_int_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {φ : Ω → ℝ} {K : ℝ} (h : ∀ ω, |φ ω| ≤ K) : |∫ ω, φ ω ∂Q| ≤ K := by
  have := norm_integral_le_of_norm_le_const (μ := Q) (f := φ) (C := K)
    (Eventually.of_forall fun ω ↦ by simpa using h ω)
  simpa using this

theorem gnsplit_step4_cont [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {k : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] (cl : Fin k → ι) (rep : ι → Fin k) (j : ι → ℕ)
    (mem : ∀ c, Fin (j c) → Fin k) (hrep : ∀ c, cl (rep c) = c) (hmem : ∀ c a, cl (mem c a) = c)
    (hsurj : ∀ i, ∃ a, mem (cl i) a = i) (hmem0 : ∀ c, ∃ h : 0 < j c, mem c ⟨0, h⟩ = rep c)
    (ih : ∀ c, GnsplitL2 d cstar (j c)) {K R : ℝ} (hK : 0 ≤ K) {γ : ℕ → ℝ}
    (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d)
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (M N)) (m0 s : ℕ → ℤ)
    (hsm : ∀ N, s N ≤ m0 N) (n : ℕ → Fin k → ℤ) (hn : ∀ N i, n N i ≤ s N - 2)
    (hϱ : ∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) [∀ N, IsProbabilityMeasure (μ N)]
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m0 N - 2)))) •
      volume.restrict (cube (0 : Vec d) (m0 N - 2)))
    (r : ℕ → Fin k → Vec d) (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube (0 : Vec d) (m0 N - 2))
    (hE : ∀ N, 1 / 2 ≤ μ N (gnsplitClassEvent cl (s N) (r N)))
    (hstrip : ∀ i i', cl i = cl i' → Tendsto (fun N ↦ (d : ℝ) * K * ‖r N i - r N i'‖ *
      (3 : ℝ) ^ (-(s N - 2))) atTop (𝓝 0))
    (hsep : ∀ N i i', cl i ≠ cl i' → (Real.sqrt d + 2) * 3 ^ s N ≤ ‖r N i - r N i'‖)
    (lam : ∀ c, Fin (j c) → Fin (j c) → ℝ)
    (hlim : ∀ c a b, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (s N)
      (pairScale (s N) (r N (mem c a) - r N (rep c)) (r N (mem c b) - r N (rep c))
        (n N (mem c a)) (n N (mem c b)))) atTop (𝓝 (lam c a b)))
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (G₀ : ℝ≥0 → Ω₀ → Mat d)
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (T : ∀ c, MatrixChaos.RootedMetricTree (j c))
    (hT : ∀ c, (T c).height = fun a ↦ lam c a a) (hT₂ : ∀ c, (T c).branchHeight = lam c)
    (Ω : ι → Type) [∀ c, MeasurableSpace (Ω c)] (P : ∀ c, Measure (Ω c)) [∀ c, IsProbabilityMeasure (P c)]
    (Ξ : ∀ c, Sym2 (T c).V → Ω c → Mat d)
    (hΞ : ∀ c, MatrixChaos.IsEdgeFamily (T c) (P c) (Ξ c) P₀ (MatrixChaos.brownianSL hG₀))
    (π₀ : Measure (Fin k → Mat d)) [IsProbabilityMeasure π₀]
    (hπ : ∀ F : ∀ c, (Fin (j c) → Mat d) →ᵇ ℝ, ∫ x, ∏ c, F c (fun a ↦ x (mem c a)) ∂π₀ =
      ∏ c, ∫ ω, F c (fun a ↦ (T c).edgeProduct (fun E ↦ Ξ c E ω) ((T c).mark a)) ∂P c)
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ q : Vec d × ((ℤ → ShellField d) × (ℤ → ShellField d)),
      ENNReal.ofReal (‖(gnsplitBt (M N) (s N) (n N) (r N) q.1 q.2.1,
        gnsplitBt (M N) (s N) (n N) (r N) q.1 q.2.2)‖ ^ 2)
      ∂(μ N).prod ((M N).P.toMeasure.prod (M N).P.toMeasure) ≤ ENNReal.ofReal C)
    (g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ u, ∫ ω, ∫ ω', g (gnsplitBt (M N) (s N) (n N) (r N) u ω,
      gnsplitBt (M N) (s N) (n N) (r N) u ω') ∂(M N).P.toMeasure ∂(M N).P.toMeasure ∂μ N) atTop
      (𝓝 (∫ x, g x ∂π₀.prod π₀)) := by
  classical
  have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  set P' : ℕ → Measure (ℤ → ShellField d) := fun N ↦ (M N).P.toMeasure with hP'
  set E : ℕ → Set (Vec d) := fun N ↦ gnsplitClassEvent cl (s N) (r N) with hEdef
  have hEm : ∀ N, MeasurableSet (E N) := fun N ↦ measurableSet_gnsplitClassEvent _ _ _
  have hEt : Tendsto (fun N ↦ μ N (E N)ᶜ) atTop (𝓝 0) :=
    gnsplit_event_compl_tendsto cl (K := K) hK hsm (fun N ↦ gnsplit_dens_of_frozen (hdens N)) r hr hstrip
  have hBt : ∀ N, AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦
      gnsplitBt (M N) (s N) (n N) (r N) p.1 p.2) ((μ N).prod (P' N)) := fun N ↦
    gnsplitBt_aemeasurable (M N) (hn N) (hsm N) (r N) (μ N) (hr N)
  set F : ∀ N, Vec d × ((ℤ → ShellField d) × (ℤ → ShellField d)) → (Fin k → Mat d) × (Fin k → Mat d) :=
    fun N q ↦ (gnsplitBt (M N) (s N) (n N) (r N) q.1 q.2.1, gnsplitBt (M N) (s N) (n N) (r N) q.1 q.2.2) with hF'
  have hF : ∀ N, AEMeasurable (F N) ((μ N).prod ((P' N).prod (P' N))) := fun N ↦
    (gnsplit_ae_fst (P' N) (hBt N)).prodMk (gnsplit_ae_snd (P' N) (hBt N))
  have hρ : ∀ N, IsProbabilityMeasure (((μ N).prod ((P' N).prod (P' N))).map (F N)) := fun N ↦
    (Measure.isProbabilityMeasure_map_iff (hF N)).2 inferInstance
  have hint : ∀ N (g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ),
      ∫ x, g x ∂((μ N).prod ((P' N).prod (P' N))).map (F N) =
        ∫ u, ∫ ω, ∫ ω', g (F N (u, (ω, ω'))) ∂P' N ∂P' N ∂μ N := fun N g ↦ by
    rw [integral_map (hF N) g.continuous.aestronglyMeasurable]
    exact gnsplit_integral_prod_pair (μ N) (P' N) (P' N) (F N) (hF N) g
  have hgoal : (fun N ↦ ∫ u, ∫ ω, ∫ ω', g (gnsplitBt (M N) (s N) (n N) (r N) u ω,
      gnsplitBt (M N) (s N) (n N) (r N) u ω') ∂(M N).P.toMeasure ∂(M N).P.toMeasure ∂μ N) = fun N ↦
      ∫ x, g x ∂((μ N).prod ((P' N).prod (P' N))).map (F N) := funext fun N ↦ (hint N g).symm
  rw [hgoal]
  let p : ∀ cb : ι × Bool, (Fin k → Mat d) × (Fin k → Mat d) → (Fin (j cb.1) → Mat d) :=
    fun cb x a ↦ (cond cb.2 x.2 x.1) (mem cb.1 a)
  have hp : ∀ cb, Continuous (p cb) := fun ⟨c, b⟩ ↦ continuous_pi fun a ↦ by
    cases b <;> simp only [p, Bool.cond_true, Bool.cond_false] <;> fun_prop
  refine cvlaw_of_products (E := (Fin k → Mat d) × (Fin k → Mat d)) (ι := ι × Bool)
    (F := fun cb ↦ Fin (j cb.1) → Mat d) p hp ?_ (fun N ↦ ((μ N).prod ((P' N).prod (P' N))).map (F N))
    (π₀.prod π₀) ?_ ?_ g
  · intro x y hxy
    have h1 : ∀ i, x.1 i = y.1 i := fun i ↦ by
      obtain ⟨a, ha⟩ := hsurj i
      simpa [p, ha] using congrFun (hxy (cl i, false)) a
    have h2 : ∀ i, x.2 i = y.2 i := fun i ↦ by
      obtain ⟨a, ha⟩ := hsurj i
      simpa [p, ha] using congrFun (hxy (cl i, true)) a
    exact Prod.ext (funext h1) (funext h2)
  · obtain ⟨C, hC⟩ := hmom
    refine cvlaw_isTight_of_moment (p := 2) two_pos C ?_
    filter_upwards [hC] with N hN
    refine le_trans (le_of_eq ?_) hN
    rw [lintegral_map' (f := fun x : (Fin k → Mat d) × (Fin k → Mat d) ↦ ENNReal.ofReal (‖x‖ ^ (2 : ℝ)))
      (ENNReal.measurable_ofReal.comp ((measurable_norm).pow_const _)).aemeasurable (hF N)]
    exact lintegral_congr fun q ↦ by rw [Real.rpow_two]
  · intro f
    set H : (Fin k → Mat d) × (Fin k → Mat d) → ℝ := fun x ↦ ∏ cb, f cb (p cb x) with hH
    have hHc : Continuous H := continuous_finsetProd _ fun cb _ ↦ (f cb).continuous.comp (hp cb)
    have hHb : ∀ x, |H x| ≤ ∏ cb, ‖f cb‖ := fun x ↦ by
      rw [hH, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun cb _ ↦ by
        simpa [Real.norm_eq_abs] using (f cb).norm_coe_le_norm (p cb x)
    have hHc' : ∀ x, H x = ∏ c, (f (c, false) (fun a ↦ x.1 (mem c a)) * f (c, true) (fun a ↦ x.2 (mem c a))) :=
      fun x ↦ by
        simp only [hH, Fintype.prod_prod_type, Fintype.prod_bool, p, Bool.cond_true, Bool.cond_false]
        exact Finset.prod_congr rfl fun c _ ↦ mul_comm _ _
    set α : ι × Bool → ℝ := fun cb ↦ ∫ ω, f cb (fun a ↦ (T cb.1).edgeProduct (fun E ↦ Ξ cb.1 E ω)
      ((T cb.1).mark a)) ∂P cb.1 with hα
    set a : ι × Bool → ℕ → Vec d → ℝ := fun cb N u ↦ ∫ ω, f cb (gnsplitB (M N) (s N)
      (fun a ↦ n N (mem cb.1 a)) (fun a ↦ r N (mem cb.1 a) - r N (rep cb.1))
      (gnsplitY (s N) (u + r N (rep cb.1))) ω) ∂P' N with ha
    have hR : ∫ x, H x ∂π₀.prod π₀ = ∏ cb, α cb := by
      have : ∀ x : (Fin k → Mat d) × (Fin k → Mat d), H x = (∏ c, f (c, false) (fun a ↦ x.1 (mem c a))) *
          ∏ c, f (c, true) (fun a ↦ x.2 (mem c a)) := fun x ↦ by
        rw [hHc', Finset.prod_mul_distrib]
      simp only [this]
      have hA := hπ (fun c ↦ f (c, false))
      have hB := hπ (fun c ↦ f (c, true))
      beta_reduce at hA hB
      rw [integral_prod_mul (fun x : Fin k → Mat d ↦ ∏ c, f (c, false) (fun a ↦ x (mem c a)))
        (fun x : Fin k → Mat d ↦ ∏ c, f (c, true) (fun a ↦ x (mem c a)))]
      refine (congrArg₂ (· * ·) hA hB).trans ?_
      rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      simp only [hα, Fintype.prod_bool]
      exact Finset.prod_congr rfl fun c _ ↦ mul_comm _ _
    rw [hR]
    set C : ℝ := 1 + ∑ cb, ‖f cb‖ with hC
    have hfC : ∀ cb, ‖f cb‖ ≤ C := fun cb ↦ by
      have := Finset.single_le_sum (f := fun cb ↦ ‖f cb‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ cb)
      simp only [hC]; linarith
    have hC1 : 1 ≤ C := by simp only [hC]; linarith [Finset.sum_nonneg (fun cb (_ : cb ∈ Finset.univ) ↦ norm_nonneg (f cb))]
    have hint2 : ∀ N, Integrable (fun θ ↦ H (F N θ)) ((μ N).prod ((P' N).prod (P' N))) := fun N ↦
      Integrable.of_bound (hHc.comp_aestronglyMeasurable (hF N).aestronglyMeasurable) (∏ cb, ‖f cb‖)
        (Eventually.of_forall fun θ ↦ by simpa using hHb (F N θ))
    set Ψ : ℕ → Vec d → ℝ := fun N u ↦ ∫ θ', H (F N (u, θ')) ∂(P' N).prod (P' N) with hΨdef
    have hL : ∀ N, ∫ x, H x ∂((μ N).prod ((P' N).prod (P' N))).map (F N) = ∫ u, Ψ N u ∂μ N := fun N ↦ by
      rw [integral_map (hF N) hHc.aestronglyMeasurable, integral_prod _ (hint2 N)]
    simp only [hL]
    refine gnsplit_prod_tendsto hEm hEt a α hC1 (fun cb N u ↦ ?_) (fun cb ↦ ?_) (fun cb N ↦ ?_) (fun cb ↦ ?_) Ψ
      (fun N ↦ ?_) (C' := ∏ cb, ‖f cb‖) (fun N u ↦ ?_) (fun N ↦ ?_)
    · exact (gnsplit_abs_int_le _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using (f cb).norm_coe_le_norm _).trans (hfC cb)
    · exact (gnsplit_abs_int_le _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using (f cb).norm_coe_le_norm _).trans (hfC cb)
    · obtain ⟨c, b⟩ := cb
      let Φ : (Fin (j c) → (Fin d → ℤ)) → ℝ := fun z ↦ ∫ ω, f (c, b) (fun i ↦ cubeMatrix (M N).nu_pos (s N) 0
        (cube (latticePt (n N (mem c i)) (z i)) (n N (mem c i))) ω) ∂P' N
      exact ((measurable_of_countable Φ).comp (measurable_pi_iff.2 fun i ↦ (gnsplit_measurable_cellOf _).comp
        (((gnsplit_measurable_Y _).comp (measurable_add_const _)).add_const _))).aestronglyMeasurable
    · exact gnsplit_class_ms hd cstar hcstar (ih cb.1) cl (mem cb.1) (rep cb.1) (hmem0 cb.1)
        (fun a ↦ by rw [hmem, hrep]) hγ hγ0 M hM hRot m0 s hsm n hn hϱ μ hdens r hr hE (lam cb.1) (hlim cb.1)
        Ω₀ P₀ G₀ hG₀ (T cb.1) (hT cb.1) (hT₂ cb.1) (Ω cb.1) (P cb.1) (Ξ cb.1) (hΞ cb.1) (f cb)
    · have hxm : ∀ᵐ u ∂μ N, ∀ i, u + r N i ∈ cube (0 : Vec d) (m0 N - 2) := ae_all_iff.2 (hr N)
      have hmeas := (hHc.comp_aestronglyMeasurable (hF N).aestronglyMeasurable).prodMk_left
      filter_upwards [hxm, hmeas] with u hu hmeasu huE
      have hI : Integrable (fun θ' ↦ H (F N (u, θ'))) ((P' N).prod (P' N)) :=
        Integrable.of_bound hmeasu (∏ cb, ‖f cb‖) (Eventually.of_forall fun θ ↦ by simpa using hHb (F N (u, θ)))
      have hprod := gnsplit_product hd cstar (γ N) hcstar (M N) (hM N) (hRot N) cl rep j mem hrep hmem (hsm N)
        (n N) (hn N) (r N) (hsep N) huE hu (fun c ↦ f (c, false)) (fun c ↦ f (c, true))
      simp only [hΨdef]
      rw [integral_prod _ hI]
      simp only [hHc']
      refine hprod.trans ?_
      simp only [ha, Fintype.prod_prod_type, Fintype.prod_bool]
      exact Finset.prod_congr rfl fun c _ ↦ mul_comm _ _
    · exact gnsplit_abs_int_le _ fun θ ↦ hHb _
    · exact (hHc.comp_aestronglyMeasurable (hF N).aestronglyMeasurable).integral_prod_right'

end IntermittentField
