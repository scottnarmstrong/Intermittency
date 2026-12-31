module

public import MatrixChaos.Composition.Smooth.Version.Limits
public import MatrixChaos.Composition.Smooth.Version.Coord
import MatrixChaos.Common.KolmogorovC1.Version
import MatrixChaos.Composition.Smooth.Moments.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # A `C¹` version of one level of the jet tower

For `1 ≤ r` and a basis tuple `a`, the scalar fields `x ↦ D^rφ^π(x)(btup a)` of the dyadic Euler compositions
converge in `L^q` to `L^r(x)(btup a)`, and their derivatives `v ↦ D^{r+1}φ^π(x)(v, btup a)` to the
Jacobian coordinate of `L^{r+1}`. The Kolmogorov bounds of `Version/Limits.lean` and the version theorem
`exists_C1_version_of_approx` give versions of these limits, continuous in `(s, t, x)`, the second
being the spatial derivative of the first (`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ} {κ : ℝ≥0 → ℝ}

/-- `L^q` convergence of a family dominated pointwise gives convergence in `L¹`. -/
private theorem tendsto_lintegral_enorm_of_dominated {G H : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H] [IsProbabilityMeasure P] {U : ℕ → Ω → G} {W : ℕ → Ω → H} {q : ℕ}
    (hq : 1 ≤ q) (hU : Tendsto (fun n => eLpNorm (U n) q P) atTop (𝓝 0))
    (hW : ∀ n ω, ‖W n ω‖ ≤ ‖U n ω‖) : Tendsto (fun n => ∫⁻ ω, ‖W n ω‖ₑ ∂P) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le)
    (fun n => (lintegral_mono fun ω => enorm_le_iff_norm_le.2 (hW n ω)).trans
      (lintegral_enorm_le_eLpNorm_one.trans
        (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hq))))

/-- The coordinate `x ↦ D^rf(x)(btup a)` of a `C^{r+1}` map has derivative `jacCoord a (D^{r+1}f(x))`. -/
private theorem hasFDerivAt_iteratedFDeriv_btup {r : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) f) (a : Fin r → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y => iteratedFDeriv ℝ r f y (btup a))
      (jacCoord a (iteratedFDeriv ℝ (r + 1) f x)) x := by
  have hcd : ContDiff ℝ 1 (iteratedFDeriv ℝ r f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + r ≤ r + 1))
  have h1 := ((hcd.differentiable one_ne_zero) x).hasFDerivAt
  have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) (btup a)).hasFDerivAt.comp x h1
  have e : jacCoord a (iteratedFDeriv ℝ (r + 1) f x) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) (btup a)).comp (fderiv ℝ (iteratedFDeriv ℝ r f) x) := by
    simp [jacCoord, iteratedFDeriv_succ_eq_comp_left]
  rw [e]
  exact h2

/-- The properties of the version of one level of the jet tower: `Fbar` and `Jbar` are continuous in
`(s, t, x)` on `s ≤ t`, `Jbar` is the spatial derivative of `Fbar`, `Fbar(x)` is a.s. `Lr_t(x)(btup a)` and
`Jbar(x) e_j` is a.s. `Lr1_t(x)(btup (j, a))`. -/
@[expose] def IsLevelVersion (P : Measure Ω) {r : ℕ} (a : Fin r → Fin d)
    (Lr : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (Lr1 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)))
    (Fbar : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Jbar : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ ω, ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => Fbar p.1 p.2.1 ω p.2.2)
    {p | p.1 ≤ p.2.1}) ∧
  (∀ ω, ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => Jbar p.1 p.2.1 ω p.2.2)
    {p | p.1 ≤ p.2.1}) ∧
  (∀ ω s t, s ≤ t → ∀ x, HasFDerivAt (Fbar s t ω) (Jbar s t ω x) x) ∧
  ∀ s t x, s ≤ t → (fun ω => Fbar s t ω x) =ᵐ[P] (fun ω => Lr t ω x (btup a)) ∧
    ∀ j, (fun ω => Jbar s t ω x (EuclideanSpace.single j 1)) =ᵐ[P]
      fun ω => Lr1 t ω x (btup (Fin.cons j a : Fin (r + 1) → Fin d))

/-- **A `C¹` version of the level `r` of the jet tower** (`1 ≤ r`, `r + 1 ≤ k`): scalar fields
`F^{r,a}` and `J^{r,a}`, continuous in `(s, t, x)` on `s ≤ t`, with `J^{r,a}` the derivative of `F^{r,a}`,
`F^{r,a}(x)` a.s. equal to `L^r_t(x)(btup a)` and `J^{r,a}(x) e_j` a.s. equal to `L^{r+1}_t(x)(btup (j, a))`. -/
theorem exists_level_version [IsProbabilityMeasure P]
    (h : ∀ Λ : ℝ≥0, IsFlowDriverK k P 𝓕 0 Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ) {q : ℕ} (hq : 2 ≤ q)
    (hp : 2 * ((d : ℝ) + 2) < q) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r + 1 ≤ k)
    {Lr : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {Lr1 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))}
    (hLr : IsJetLimit P V b q r Lr) (hLr1 : IsJetLimit P V b q (r + 1) Lr1) (a : Fin r → Fin d) :
    ∃ (Fbar : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (Jbar : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      IsLevelVersion P a Lr Lr1 Fbar Jbar := by
  classical
  let F : ℕ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun n _ t ω x => iteratedFDeriv ℝ r (flowEuler V b (gridOn 0 t (2 ^ n)) ω) x (btup a)
  let J : ℕ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun n _ t ω x => jacCoord a (iteratedFDeriv ℝ (r + 1) (flowEuler V b (gridOn 0 t (2 ^ n)) ω) x)
  let Flim : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun _ t ω x => Lr t ω x (btup a)
  let Jlim : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun _ t ω x => jacCoord a (Lr1 t ω x)
  have hq1 : 1 ≤ q := by omega
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hgrid (n : ℕ) (t : ℝ≥0) : IsFlowPartition 0 t (gridOn 0 t (2 ^ n)) :=
    isFlowPartition_gridOn zero_le (by positivity)
  have hsm (n : ℕ) (hn : n ≤ k + 2) (π : List ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
      StronglyMeasurable fun ω => iteratedFDeriv ℝ n (flowEuler V b π ω) x :=
    ((h 0).stronglyMeasurable_iteratedFDeriv_flowEuler hn b π).comp_measurable
      (measurable_id.prodMk measurable_const)
  have hcd (π : List ℝ≥0) (ω : Ω) : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (flowEuler V b π ω) :=
    contDiff_flowEuler (h 0).smooth_k π ω
  have hmom : ∀ Λ : ℝ≥0, ∃ M : ℝ≥0, ∀ s t s' t' : ℝ≥0, s ≤ t → s' ≤ t' → t ≤ Λ → t' ≤ Λ →
      ∀ x x' : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ Λ → ‖x'‖ ≤ Λ →
      ∫⁻ ω, ‖Flim s t ω x - Flim s' t' ω x'‖ₑ ^ (q : ℝ) ∂P +
        ∫⁻ ω, ‖Jlim s t ω x - Jlim s' t' ω x'‖ₑ ^ (q : ℝ) ∂P ≤
        M * (edist s s' ^ ((q : ℝ) / 2) + edist t t' ^ ((q : ℝ) / 2) + edist x x' ^ (q : ℝ)) := by
    intro Λ
    obtain ⟨M₁, hM₁⟩ := (h Λ).exists_lintegral_limit_sub_le hκ hb hq hr1 (by omega)
    obtain ⟨M₂, hM₂⟩ := (h Λ).exists_lintegral_limit_sub_le hκ hb hq (by omega : 1 ≤ r + 1) hrk
    refine ⟨M₁ + M₂, fun s t s' t' _ _ ht ht' x x' _ _ => ?_⟩
    have hp0 : (0 : ℝ) ≤ q := by positivity
    have h1 := hM₁ Lr hLr t t' x x' ht ht'
    have h2 := hM₂ Lr1 hLr1 t t' x x' ht ht'
    have f1 : ∫⁻ ω, ‖Flim s t ω x - Flim s' t' ω x'‖ₑ ^ (q : ℝ) ∂P ≤
        ∫⁻ ω, ‖Lr t ω x - Lr t' ω x'‖ₑ ^ (q : ℝ) ∂P :=
      lintegral_mono fun ω => ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.2 (by
        simpa only [Flim, ← sub_apply] using norm_btup_apply_le a (Lr t ω x - Lr t' ω x'))) hp0
    have f2 : ∫⁻ ω, ‖Jlim s t ω x - Jlim s' t' ω x'‖ₑ ^ (q : ℝ) ∂P ≤
        ∫⁻ ω, ‖Lr1 t ω x - Lr1 t' ω x'‖ₑ ^ (q : ℝ) ∂P :=
      lintegral_mono fun ω => ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.2 (by
        simpa only [Jlim, jacCoord_sub] using norm_jacCoord_le a (Lr1 t ω x - Lr1 t' ω x'))) hp0
    refine (add_le_add (f1.trans h1) (f2.trans h2)).trans ?_
    rw [← add_mul]
    rw [ENNReal.coe_add]
    exact mul_le_mul' le_rfl (add_le_add le_add_self le_rfl)

  have hJb : ∀ Λ : ℝ≥0, ∃ M : ℝ≥0, ∀ n s t x, t ≤ Λ → ‖x‖ ≤ Λ →
      ∫⁻ ω, ‖J n s t ω x‖ₑ ^ 2 ∂P ≤ M := by
    intro Λ
    obtain ⟨B, hB⟩ := exists_bound_flowMultiplier (s₀ := 0) (Λ := Λ) hκ hb
    obtain ⟨C, hC⟩ := (h Λ).exists_moment_iteratedFDeriv_flowEuler_le B (le_refl 2)
    refine ⟨C.toNNReal, fun n s t x ht _ => ?_⟩
    have hπ := hgrid n t
    obtain ⟨hi, hle⟩ := hC b hB _ hπ.2.2
      (fun u hu => ⟨zero_le, (hπ.mem_Icc hu).2.trans ht⟩) (r + 1) (by omega) (by omega) x
    have en (z : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    calc ∫⁻ ω, ‖J n s t ω x‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (‖iteratedFDeriv ℝ (r + 1)
            (flowEuler V b (gridOn 0 t (2 ^ n)) ω) x‖ ^ 2) ∂P :=
          lintegral_mono fun ω => (en _).symm ▸ pow_le_pow_left' (enorm_le_iff_norm_le.2
            (norm_jacCoord_le a _)) 2
      _ = ENNReal.ofReal (∫ ω, ‖iteratedFDeriv ℝ (r + 1)
            (flowEuler V b (gridOn 0 t (2 ^ n)) ω) x‖ ^ 2 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)).symm
      _ ≤ C.toNNReal := ENNReal.ofReal_le_ofReal hle

  obtain ⟨Fbar, Jbar, -, -, hcF, hcJ, hder, he⟩ := exists_C1_version_of_approx (F := F) (J := J)
    (Flim := Flim) (Jlim := Jlim)
    (fun n s t ω x => hasFDerivAt_iteratedFDeriv_btup ((hcd _ ω).of_le (by exact_mod_cast (by omega))) a x)
    (fun n s t ω => (continuous_jacCoord a).comp
      ((hcd _ ω).continuous_iteratedFDeriv (by exact_mod_cast (by omega))))
    (fun n s t x => ⟨(ContinuousMultilinearMap.apply ℝ _ _ (btup a)).continuous.comp_stronglyMeasurable
      (hsm r (by omega) _ x) |>.measurable, (continuous_jacCoord a).comp_stronglyMeasurable
      (hsm (r + 1) (by omega) _ x) |>.measurable⟩)
    (fun s t x _ => ⟨((ContinuousMultilinearMap.apply ℝ _ _ (btup a)).continuous.comp_aestronglyMeasurable
      (hLr.1 t x)).aemeasurable, ((continuous_jacCoord a).comp_aestronglyMeasurable
      (hLr1.1 t x)).aemeasurable⟩)
    (fun s t x _ => ⟨tendsto_lintegral_enorm_of_dominated hq1 (hLr.2 t x _ (hgrid · t)
        (tendsto_mesh_gridOn hpow 0 t)) fun n ω => by
          simpa only [F, Flim, ← sub_apply] using
            norm_btup_apply_le a (iteratedFDeriv ℝ r (flowEuler V b (gridOn 0 t (2 ^ n)) ω) x - Lr t ω x),
      tendsto_lintegral_enorm_of_dominated hq1 (hLr1.2 t x _ (hgrid · t)
        (tendsto_mesh_gridOn hpow 0 t)) fun n ω => by
          simpa only [J, Jlim, jacCoord_sub] using
            norm_jacCoord_le a (iteratedFDeriv ℝ (r + 1) (flowEuler V b (gridOn 0 t (2 ^ n)) ω) x - Lr1 t ω x)⟩)
    hp hmom hJb
  refine ⟨Fbar, Jbar, ?_⟩
  unfold IsLevelVersion
  refine ⟨hcF, hcJ, hder, fun s t x hst => ?_⟩
  obtain ⟨hF, hJ⟩ := he s t x hst
  refine ⟨hF, fun j => ?_⟩
  filter_upwards [hJ] with ω hω
  rw [hω]
  simp only [Jlim, jacCoord_apply, btup_cons]


end MatrixChaos
