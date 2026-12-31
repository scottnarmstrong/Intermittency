module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import MatrixChaos.Spectra.Tilt.KernelTest
import MatrixChaos.Spectra.Tilt.PathModification
import MatrixChaos.Spectra.Tilt.VagueLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! The random measure of a restarted density (`12-spectra.tex:86`): a vague limit constructed on
the product of the past and the path space, evaluated at the actual path and at an independent copy. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped CompactlySupported ENNReal

namespace MatrixChaos.Spectra

variable {Ω A V E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace A] [MetricSpace V] [ProperSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V] [TopologicalSpace E] [PolishSpace E]
  [MeasurableSpace E] [BorelSpace E] [Nonempty E]

omit [SecondCountableTopology V] [BorelSpace V] in
private theorem locallyIntegrable_iff_lintegral_balls (o : V) {ν : Measure V} {f : V → ℝ}
    (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) :
    LocallyIntegrable f ν ↔
      ∀ n : ℕ, ∫⁻ y in Metric.closedBall o n, ENNReal.ofReal (f y) ∂ν < ⊤ := by
  refine ⟨fun h n => (h.integrableOn_isCompact (isCompact_closedBall o n)).lintegral_lt_top,
    fun h => locallyIntegrable_iff.2 fun K hK => ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall o
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hi : IntegrableOn f (Metric.closedBall o n) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (.of_forall h0)).1 (h n).ne
  exact hi.mono_set (hr.trans (Metric.closedBall_subset_closedBall hn))

/-- Densities driven by a past variable `Y` and a continuous path `W`, independent of `Y`, have a
vague limit as soon as they do for almost every frozen past and an independent copy `W'` of the
path. The limit for the actual path has, given the past, the law of the limit for the copy, and
Borel tests which depend on the past carry over from the frozen past to the actual path. -/
theorem exists_restart_randomMeasure (o : V) {ν : Measure V} [SFinite ν] {Y : Ω → A}
    {W W' : Ω → V → E} (hY : Measurable Y) (hW : Measurable W) (hW' : Measurable W')
    (hWc : ∀ ω, Continuous (W ω)) (hWc' : ∀ ω, Continuous (W' ω))
    (hlaw : IdentDistrib W W' P P) (hind : IndepFun Y W P)
    {q : ℕ → A × V × E → ℝ} (hq : ∀ j, Measurable (q j)) (hq0 : ∀ j p, 0 ≤ q j p)
    (hi : ∀ j, ∀ᵐ ω ∂P, ∀ᵐ u ∂P, LocallyIntegrable (fun y => q j (Y ω, y, W' u y)) ν)
    (ht : ∀ f : C_c(V, ℝ), ∀ᵐ ω ∂P, ∀ᵐ u ∂P, ∃ l : ℝ,
      Tendsto (fun j => ∫ y, f y * q j (Y ω, y, W' u y) ∂ν) atTop (𝓝 l)) :
    ∃ (τ : Ω → Measure V) (ρ : Ω × Ω → Measure V), Measurable τ ∧ Measurable ρ ∧
      (∀ ω, IsLocallyFiniteMeasure (τ ω)) ∧ (∀ p, IsLocallyFiniteMeasure (ρ p)) ∧
      (∀ j, ∀ᵐ ω ∂P, LocallyIntegrable (fun y => q j (Y ω, y, W ω y)) ν) ∧
      (∀ᵐ ω ∂P, ∀ f : C_c(V, ℝ), Tendsto (fun j => ∫ y, f y * q j (Y ω, y, W ω y) ∂ν)
        atTop (𝓝 (∫ y, f y ∂τ ω))) ∧
      (∀ᵐ ω ∂P, ∀ᵐ u ∂P, ∀ f : C_c(V, ℝ),
        Tendsto (fun j => ∫ y, f y * q j (Y ω, y, W' u y) ∂ν)
          atTop (𝓝 (∫ y, f y ∂ρ (ω, u)))) ∧
      (∀ g : A × V → ℝ, Measurable g → (∀ a, ∃ b, ∀ y, |g (a, y)| ≤ b) →
        (∃ n : ℕ, ∀ a, ∀ y ∉ Metric.closedBall o n, g (a, y) = 0) →
        (∀ᵐ ω ∂P, ∀ᵐ u ∂P, Tendsto (fun j => ∫ y, g (Y ω, y) * q j (Y ω, y, W' u y) ∂ν)
          atTop (𝓝 (∫ y, g (Y ω, y) ∂ρ (ω, u)))) →
        ∀ᵐ ω ∂P, Tendsto (fun j => ∫ y, g (Y ω, y) * q j (Y ω, y, W ω y) ∂ν)
          atTop (𝓝 (∫ y, g (Y ω, y) ∂τ ω))) ∧
      ∀ F : Measure V → ℝ≥0∞, Measurable F → ∃ g : A → ℝ≥0∞, Measurable g ∧
        (∀ ω, g (Y ω) = ∫⁻ u, F (ρ (ω, u)) ∂P) ∧
        ∀ G : A → ℝ≥0∞, Measurable G →
          ∫⁻ ω, G (Y ω) * F (τ ω) ∂P = ∫⁻ ω, G (Y ω) * g (Y ω) ∂P := by
  have : Nonempty V := ⟨o⟩
  obtain ⟨e, he, heq⟩ := exists_measurable_path_eval (V := V) (E := E)
  let D (j : ℕ) (p : A × (V → E)) (y : V) : ℝ := q j (p.1, y, e (p.2, y))
  have hD (j : ℕ) : Measurable (Function.uncurry (D j)) :=
    (hq j).comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk
      (he.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  have hDint (g : A × V → ℝ) (hg : Measurable g) (j : ℕ) :
      Measurable (fun p : A × (V → E) => ∫ y, g (p.1, y) * D j p y ∂ν) :=
    (((hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hD j)).stronglyMeasurable.integral_prod_right').measurable
  have hDW (j : ℕ) (ω : Ω) (y : V) : D j (Y ω, W ω) y = q j (Y ω, y, W ω y) := by
    simp only [D, heq _ (hWc ω)]
  have hDW' (j : ℕ) (ω u : Ω) (y : V) : D j (Y ω, W' u) y = q j (Y ω, y, W' u y) := by
    simp only [D, heq _ (hWc' u)]
  let m (ω : Ω) := (Y ω, W ω)
  let m' (p : Ω × Ω) := (Y p.1, W' p.2)
  have hm : Measurable m := hY.prodMk hW
  have hm' : Measurable m' := (hY.comp measurable_fst).prodMk (hW'.comp measurable_snd)
  let π := (P.prod P).map m'
  have hπ : P.map m = π := map_past_path_eq hY hW hW' hlaw hind
  have hback {Q : A × (V → E) → Prop} (hQ : ∀ᵐ p ∂π, Q p) : ∀ᵐ ω ∂P, Q (Y ω, W ω) :=
    ae_of_ae_map hm.aemeasurable (hπ.symm ▸ hQ)
  have hfreeze {Q : A × (V → E) → Prop} (hQ : ∀ᵐ p ∂π, Q p) :
      ∀ᵐ ω ∂P, ∀ᵐ u ∂P, Q (Y ω, W' u) :=
    Measure.ae_ae_of_ae_prod (ae_of_ae_map hm'.aemeasurable hQ)
  have hlift {Q : A × (V → E) → Prop} (hQm : MeasurableSet {p | Q p})
      (hQ : ∀ᵐ ω ∂P, ∀ᵐ u ∂P, Q (Y ω, W' u)) : ∀ᵐ p ∂π, Q p :=
    (ae_map_iff hm'.aemeasurable hQm).2 ((Measure.ae_prod_iff_ae_ae (hm' hQm)).2 hQ)
  have hloc (j : ℕ) : ∀ᵐ p ∂π, LocallyIntegrable (D j p) ν := by
    have hsec (p : A × (V → E)) : LocallyIntegrable (D j p) ν ↔ ∀ n : ℕ,
        ∫⁻ y in Metric.closedBall o n, ENNReal.ofReal (D j p y) ∂ν < ⊤ :=
      locallyIntegrable_iff_lintegral_balls o ((hD j).comp measurable_prodMk_left)
        fun _ => hq0 _ _
    simp_rw [hsec]
    refine hlift ?_ ((hi j).mono fun ω hω => hω.mono fun u hu => (hsec _).1 ?_)
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun n => measurableSet_lt
        ((ENNReal.measurable_ofReal.comp (hD j)).lintegral_prod_right') measurable_const
    · simpa only [funext (hDW' j ω u)] using hu
  obtain ⟨R, hR, hRf, hRlim⟩ := exists_randomMeasure_of_test_tendsto o (P := π) (ν := ν)
    (w := D) hD (fun _ _ _ => hq0 _ _) hloc (fun f => hlift
      (measurableSet_exists_tendsto fun j => hDint (fun p => f p.2)
        (f.continuous.measurable.comp measurable_snd) j)
      ((ht f).mono fun ω hω => hω.mono fun u hu => by simpa only [hDW'] using hu))
  refine ⟨fun ω => R (m ω), fun p => R (m' p), hR.comp hm, hR.comp hm', fun _ => hRf _,
    fun _ => hRf _, fun j => ?_, ?_, ?_, ?_, ?_⟩
  · exact (hback (hloc j)).mono fun ω hω => by simpa only [funext (hDW j ω)] using hω
  · exact (hback hRlim).mono fun ω hω => by simpa only [hDW] using hω
  · exact (hfreeze hRlim).mono fun ω hω => hω.mono fun u hu => by simpa only [hDW'] using hu
  · intro g hg hgb ⟨n, hgn⟩ hgt
    have hK (p : A × (V → E)) : R p (Metric.closedBall o n) < ⊤ := by
      have := hRf p
      exact (isCompact_closedBall o (n : ℝ)).measure_lt_top
    have hlim : Measurable (fun p : A × (V → E) => ∫ y, g (p.1, y) ∂R p) :=
      measurable_integral_randomMeasure hR Metric.isClosed_closedBall.measurableSet hK
        (g := fun r => g (r.1.1, r.2))
        (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (fun p => hgb p.1) (fun p => hgn p.1)
    have H := hback (hlift (measurableSet_tendsto_fun (hDint g hg) hlim)
      (hgt.mono fun ω hω => hω.mono fun u hu => by simpa only [hDW'] using hu))
    exact H.mono fun ω hω => by simpa only [hDW] using hω
  · intro F hF
    have hFR : Measurable (fun p => F (R p)) := hF.comp hR
    have hFa : Measurable (fun r : A × Ω => F (R (r.1, W' r.2))) :=
      hFR.comp (measurable_fst.prodMk (hW'.comp measurable_snd))
    refine ⟨fun a => ∫⁻ u, F (R (a, W' u)) ∂P, hFa.lintegral_prod_right', fun _ => rfl,
      fun G hG => ?_⟩
    have hGF : Measurable (fun p : A × (V → E) => G p.1 * F (R p)) :=
      (hG.comp measurable_fst).mul hFR
    calc
      _ = ∫⁻ p, G p.1 * F (R p) ∂P.map m := (lintegral_map hGF hm).symm
      _ = ∫⁻ p, G (Y p.1) * F (R (m' p)) ∂P.prod P := by rw [hπ]; exact lintegral_map hGF hm'
      _ = ∫⁻ ω, ∫⁻ u, G (Y ω) * F (R (Y ω, W' u)) ∂P ∂P :=
        lintegral_prod _ (hGF.comp hm').aemeasurable
      _ = _ := lintegral_congr fun ω => lintegral_const_mul _
        (hFa.comp measurable_prodMk_left)

end MatrixChaos.Spectra
