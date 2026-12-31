module

public import MatrixChaos.Composition.Forward.LimitMoments
import MatrixChaos.Composition.Jacobian.Limit
import MatrixChaos.Common.KolmogorovC1.Version
import MatrixChaos.Common.Law.Convergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # A jointly continuous forward flow with a continuous spatial derivative -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {g : ℝ≥0 → ℝ}

/-- The forward position and derivative Euler limits admit a joint continuous
version, with the derivative identified by the segment integral. -/
theorem exists_forward_C1_version (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) :
    ∃ (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      (∀ s t x, Measurable (fun ω => φ s t ω x)) ∧
      (∀ s t x, Measurable (fun ω => J s t ω x)) ∧
      (∀ ω, ContinuousOn
        (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => φ p.1 p.2.1 ω p.2.2)
        {p | p.1 ≤ p.2.1}) ∧
      (∀ ω, ContinuousOn
        (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => J p.1 p.2.1 ω p.2.2)
        {p | p.1 ≤ p.2.1}) ∧
      (∀ ω s t, s ≤ t → ∀ x, HasFDerivAt (φ s t ω) (J s t ω x) x) ∧
      ∀ s t, s ≤ t → ∀ x, MemLp (fun ω => φ s t ω x) 2 P ∧
        Tendsto (fun n : ℕ => eLpNorm
          (fun ω => compEulerFlow W g s t (2 ^ n) ω x - φ s t ω x) 2 P) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => eLpNorm
          (fun ω => fderiv ℝ (compEulerFlow W g s t (2 ^ n) ω) x - J s t ω x) 2 P) atTop (𝓝 0) := by
  classical
  let V : ℝ≥0 → Ω → E d → E d := fun u ω y => -W u ω y
  let κ : ℝ≥0 → ℝ := fun a => Real.sqrt (g a)
  let b : ℝ≥0 → ℝ≥0 → ℝ := fun a _ => κ a
  have hκ : Continuous κ := Real.continuous_sqrt.comp hg
  have hb (a a' : ℝ≥0) (haa' : a ≤ a') : ∃ τ ∈ Icc a a', b a a' = κ τ :=
    ⟨a, ⟨le_rfl, haa'⟩, rfl⟩
  have hpos (s t : ℝ≥0) (x : E d) :
      ∃ L : Ω → E d, ∀ hst : s ≤ t, Measurable L ∧ MemLp L 2 P ∧
        ∀ π : ℕ → List ℝ≥0, (∀ n, IsFlowPartition s t (π n)) →
          Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0) →
          Tendsto (fun n => eLpNorm (fun ω => flowEuler V b (π n) ω x - L ω) 2 P) atTop (𝓝 0) := by
    by_cases hst : s ≤ t
    · obtain ⟨L, hL, h⟩ := flowDriver_exists_limit (hW.isFlowDriver_forward hd hQ s t)
        hκ hb le_rfl hst le_rfl x
      exact ⟨L, fun _ => ⟨hL, by exact_mod_cast (h 2 le_rfl).1,
        fun π hπ hm => by exact_mod_cast (h 2 le_rfl).2 atTop π (.of_forall hπ) hm⟩⟩
    · exact ⟨fun _ => x, fun h => (hst h).elim⟩
  have hjac (s t : ℝ≥0) :
      ∃ L : Ω → E d → (E d →L[ℝ] E d), ∀ hst : s ≤ t, Measurable (Function.uncurry L) ∧
        ∀ x (π : ℕ → List ℝ≥0), (∀ n, IsFlowPartition s t (π n)) →
          Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0) →
          Tendsto (fun n => eLpNorm (fun ω => fderiv ℝ (flowEuler V b (π n) ω) x - L ω x) 2 P)
            atTop (𝓝 0) := by
    by_cases hst : s ≤ t
    · obtain ⟨L, hL, h⟩ := flowDriver_jacobian_limit (hW.isFlowDriver_forward hd hQ s t)
        hκ hb le_rfl hst le_rfl
      exact ⟨L, fun _ => ⟨hL, fun x π hπ hm => (h x 2 (by simp)).2 atTop π (.of_forall hπ) hm⟩⟩
    · exact ⟨fun _ _ => 1, fun h => (hst h).elim⟩
  choose L hL using hpos
  choose J hJ using hjac
  let φ (s t : ℝ≥0) (ω : Ω) (x : E d) := L s t x ω
  let F (k : ℕ) (s t : ℝ≥0) := flowEuler V b (gridOn (min s t) t (2 ^ k))
  let D (k : ℕ) (s t : ℝ≥0) (ω : Ω) (x : E d) := fderiv ℝ (F k s t ω) x
  have hm (s t : ℝ≥0) (hst : s ≤ t) (x : E d) :
      Measurable (fun ω => φ s t ω x) ∧ Measurable (fun ω => J s t ω x) :=
    ⟨(hL s t x hst).1, (hJ s t hst).1.comp (measurable_id.prodMk measurable_const)⟩
  have hlim (s t : ℝ≥0) (hst : s ≤ t) (x : E d) (π : ℕ → List ℝ≥0)
      (hπ : ∀ n, IsFlowPartition s t (π n))
      (hmπ : Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0)) :=
    tendstoInMeasure_prodMk
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) ((hL s t x hst).2.2 π hπ hmπ))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) ((hJ s t hst).2 x π hπ hmπ))
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hν (s t : ℝ≥0) (hst : s ≤ t) (n : ℕ) : IsFlowPartition s t (gridOn s t (2 ^ n)) :=
    isFlowPartition_gridOn hst (by positivity)
  have hcL (s t : ℝ≥0) (hst : s ≤ t) (x : E d) :=
    (hL s t x hst).2.2 _ (hν s t hst) (tendsto_mesh_gridOn hpow s t)
  have hcJ (s t : ℝ≥0) (hst : s ≤ t) (x : E d) :=
    (hJ s t hst).2 x _ (hν s t hst) (tendsto_mesh_gridOn hpow s t)
  let h := hW.isFlowDriver_forward hd hQ 0 0
  have hFd (k : ℕ) (s t : ℝ≥0) (ω : Ω) : ContDiff ℝ 1 (F k s t ω) :=
    contDiff_flowEuler (fun u ω => (h.smooth u ω).of_le (by norm_num)) _ ω
  have hFm (k : ℕ) (s t : ℝ≥0) (x : E d) : Measurable fun ω => F k s t ω x :=
    (measurable_flowEuler (fun u ω => (h.smooth u ω).continuous)
      (fun p _ y => (h.measurable p.2 y).sub (h.measurable p.1 y))).comp
        (measurable_id.prodMk measurable_const)
  have hDm (k : ℕ) (s t : ℝ≥0) (x : E d) : Measurable fun ω => D k s t ω x :=
    (measurable_fderiv_comp (hFd k s t) (fun y => (hFm k s t y).stronglyMeasurable)
      measurable_const).measurable
  have hL1 {G : Type} [NormedAddCommGroup G] {U : ℕ → Ω → G}
      (hU : Tendsto (fun k => eLpNorm (U k) 2 P) atTop (𝓝 0)) :
      Tendsto (fun k => ∫⁻ ω, ‖U k ω‖ₑ ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le)
      (fun _ => lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))
  let q : ℕ := 2 * (d + 3)
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hp : 2 * ((d : ℝ) + 2) < (q : ℝ) := by
    dsimp [q]
    push_cast
    linarith
  have hJb (Λ : ℝ≥0) : ∃ M : ℝ≥0, ∀ k s t x, t ≤ Λ → ‖x‖ ≤ Λ →
      (∫⁻ ω, ‖D k s t ω x‖ₑ ^ (2 : ℕ) ∂P) ≤ M := by
    obtain ⟨B, hB⟩ := forward_bounded_multiplier hg Λ
    obtain ⟨M, hM⟩ := exists_forwardEuler_moment_bounds hd hQ hW Λ B (q := 2) le_rfl
    refine ⟨M, fun k s t x ht _ => ?_⟩
    let a := min s t
    have hat : a ≤ t := min_le_right _ _
    have hsmall := (hM (b := b) hB le_rfl hat ht
      (π := [a]) ⟨rfl, rfl, List.pairwise_singleton _ _⟩ (hν a t hat k) x x).2.2.2
    exact hsmall
  obtain ⟨φbar, Jbar, hmφ, hmJ, hcφ, hcJbar, hder, he⟩ :=
    exists_C1_version_of_approx (F := F) (J := D)
      (fun k s t ω x => ((hFd k s t ω).differentiable one_ne_zero x).hasFDerivAt)
      (fun k s t ω => (hFd k s t ω).continuous_fderiv one_ne_zero)
      (fun k s t x => ⟨hFm k s t x, hDm k s t x⟩)
      (fun s t x hst => ⟨(hm s t hst x).1.aemeasurable, (hm s t hst x).2.aemeasurable⟩)
      (fun s t x hst => ⟨by simpa only [F, min_eq_left hst] using hL1 (hcL s t hst x),
        by simpa only [D, F, min_eq_left hst] using hL1 (hcJ s t hst x)⟩)
      hp (fun Λ => by
        obtain ⟨C, hC⟩ := exists_forward_moment_bound hd hQ hW hg hm hlim Λ hq
        exact ⟨C, fun s t s' t' hs hs' ht ht' x x' _ _ => by
          simpa only [ENNReal.rpow_natCast] using hC s t s' t' hs hs' ht ht' x x'⟩) hJb
  refine ⟨φbar, Jbar, hmφ, hmJ, hcφ, hcJbar, hder, fun s t hst x => ?_⟩
  obtain ⟨heφ, heJ⟩ := he s t x hst
  refine ⟨((hL s t x hst).2.1).ae_eq heφ.symm,
    (hcL s t hst x).congr fun n => ?_, (hcJ s t hst x).congr fun n => ?_⟩
  · rw [compEulerFlow_eq_flowEuler _ _ _ _ _ (by positivity)]
    exact eLpNorm_congr_ae (heφ.mono fun ω hω => congrArg (fun z => flowEuler V b (gridOn s t (2 ^ n)) ω x - z) hω.symm)
  · rw [compEulerFlow_eq_flowEuler _ _ _ _ _ (by positivity)]
    exact eLpNorm_congr_ae (heJ.mono fun ω hω => congrArg (fun z => fderiv ℝ (flowEuler V b (gridOn s t (2 ^ n)) ω) x - z) hω.symm)

end MatrixChaos
