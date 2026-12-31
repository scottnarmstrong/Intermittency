module

public import MatrixChaos.Composition.L2.Limit
public import MatrixChaos.Composition.Smooth.Moments.Bounds
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Jacobian.Cauchy
import MatrixChaos.Composition.Jacobian.Difference
import MatrixChaos.Composition.Smooth.Limits.Cauchy
import MatrixChaos.Composition.Smooth.Limits.Taylor

/-! # Cauchy estimates for the higher derivatives of the Euler compositions

For `h : IsFlowDriverK k`, the derivatives `D^mφ^π` (`1 ≤ m ≤ k`) are uniformly `L^q`-Cauchy along
partitions of vanishing mesh, uniformly in the point. By induction on `m`: the case `m = 1` is
`flowDriver_jacobian_cauchy`; `D^{m+1}φ^π = D(D^mφ^π)` is controlled by the Cauchy estimate for
`D^mφ^π` and its Taylor remainder, which the uniform `L^q` bound on `D^{m+2}φ^π` gives
(`Limits/Taylor`, `Limits/Cauchy`; `sections/07-pf-composition.tex:3`, Kun86 Cor 2.4.5).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ s t : ℝ≥0} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ} {κ : ℝ≥0 → ℝ}

/-- The jets of the Euler composition are jointly strongly measurable in the sample and the point. -/
theorem IsFlowDriverK.stronglyMeasurable_iteratedFDeriv_flowEuler
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) {n : ℕ} (hn : n ≤ k + 2) (b : ℝ≥0 → ℝ≥0 → ℝ)
    (π : List ℝ≥0) :
    StronglyMeasurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ n (flowEuler V b π p.1) p.2 := by
  have hm : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => flowEuler V b π p.1 p.2) :=
    measurable_flowEuler (fun u ω => (h.smooth u ω).continuous)
      (fun p _ y => (h.measurable p.2 y).sub (h.measurable p.1 y))
  exact measurable_jet_comp (f := fun p : Ω × EuclideanSpace ℝ (Fin d) => flowEuler V b π p.1)
    (N := ((k + 2 : ℕ) : WithTop ℕ∞)) (fun p => contDiff_flowEuler h.smooth_k π p.1)
    (fun y => (hm.comp (measurable_fst.prodMk measurable_const)).stronglyMeasurable)
    (by exact_mod_cast hn) measurable_snd

private theorem fderiv_iteratedFDeriv_eq (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (iteratedFDeriv ℝ n f) x = continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (iteratedFDeriv ℝ (n + 1) f x) := by
  rw [iteratedFDeriv_succ_eq_comp_left]
  simp

private theorem norm_fderiv_iteratedFDeriv_sub
    (f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (iteratedFDeriv ℝ n f) y - fderiv ℝ (iteratedFDeriv ℝ n g) z‖ =
      ‖iteratedFDeriv ℝ (n + 1) f y - iteratedFDeriv ℝ (n + 1) g z‖ := by
  rw [fderiv_iteratedFDeriv_eq, fderiv_iteratedFDeriv_eq, ← map_sub, LinearIsometryEquiv.norm_map]

private theorem norm_iteratedFDeriv_one_sub
    (f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ = ‖fderiv ℝ f x - fderiv ℝ g x‖ := by
  have e (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : iteratedFDeriv ℝ 1 f x =
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x) := by
    ext m; simp
  rw [e f, e g, ← map_sub, LinearIsometryEquiv.norm_map]

private theorem stronglyMeasurable_fderiv_iteratedFDeriv (h : IsFlowDriverK k P 𝓕 s₀ Λ V) {m : ℕ}
    (hm : m + 1 ≤ k + 2) (b : ℝ≥0 → ℝ≥0 → ℝ) (π : List ℝ≥0) :
    StronglyMeasurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (iteratedFDeriv ℝ m (flowEuler V b π p.1)) p.2 := by
  simp only [fderiv_iteratedFDeriv_eq]
  exact (LinearIsometryEquiv.continuous _).comp_stronglyMeasurable
    (h.stronglyMeasurable_iteratedFDeriv_flowEuler hm b π)

private theorem aestronglyMeasurable_iteratedFDeriv (h : IsFlowDriverK k P 𝓕 s₀ Λ V) {n : ℕ}
    (hn : n ≤ k + 2) (b : ℝ≥0 → ℝ≥0 → ℝ) (π : List ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun ω => iteratedFDeriv ℝ n (flowEuler V b π ω) x) P :=
  ((h.stronglyMeasurable_iteratedFDeriv_flowEuler hn b π).comp_measurable
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable

private theorem contDiff_iteratedFDeriv_flowEuler (h : IsFlowDriverK k P 𝓕 s₀ Λ V) {m : ℕ}
    (hm : m + 1 ≤ k + 2) (b : ℝ≥0 → ℝ≥0 → ℝ) (π : List ℝ≥0) (ω : Ω) :
    ContDiff ℝ 1 (iteratedFDeriv ℝ m (flowEuler V b π ω)) :=
  (contDiff_flowEuler h.smooth_k π ω).iteratedFDeriv_right (by exact_mod_cast (show 1 + m ≤ k + 2 by omega))

/-- **Two-point bound at the level of the Euler scheme**: `E ‖D^mφ^π(x) - D^mφ^π(y)‖^q ≤ A ‖x - y‖^q`
for `1 ≤ m ≤ k`, uniformly over the multipliers bounded by `B`, the partitions and the points. -/
theorem IsFlowDriverK.exists_lintegral_iteratedFDeriv_sub_le [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → (∀ u ∈ π, u ∈ Set.Icc s₀ Λ) →
      ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ x y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ENNReal.ofReal (‖iteratedFDeriv ℝ m (flowEuler V b π ω) x -
        iteratedFDeriv ℝ m (flowEuler V b π ω) y‖ ^ q) ∂P ≤ ENNReal.ofReal (A * ‖x - y‖ ^ q) := by
  obtain ⟨C, hC⟩ := h.exists_moment_iteratedFDeriv_flowEuler_le B hq
  refine ⟨max C 0, le_max_right _ _, fun b hb π hπ hmem m hm1 hmk x y => ?_⟩
  have hA : ∀ r ∈ Ioc (0 : ℝ) 1, ∫⁻ ω, ENNReal.ofReal (‖fderiv ℝ
      (iteratedFDeriv ℝ m (flowEuler V b π ω)) (y + r • (x - y))‖ ^ q) ∂P ≤
      ENNReal.ofReal (max C 0) := fun r _ => by
    simp only [norm_fderiv_iteratedFDeriv]
    obtain ⟨hi, hle⟩ := hC b hb π hπ hmem (m + 1) (by omega) (by omega) (y + r • (x - y))
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_left _ _))
  simpa only [add_sub_cancel] using lintegral_norm_sub_pow_le (P := P)
    (F := fun ω => iteratedFDeriv ℝ m (flowEuler V b π ω))
    (fun ω => contDiff_iteratedFDeriv_flowEuler h (by omega) b π ω)
    (stronglyMeasurable_fderiv_iteratedFDeriv h (by omega) b π) q (le_max_right C 0) y (x - y) hA

/-- **Taylor remainder of `D^mφ^π`**, `1 ≤ m ≤ k - 1`, in `L^q`, uniformly. -/
theorem IsFlowDriverK.exists_eLpNorm_iteratedFDeriv_remainder_le [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → (∀ u ∈ π, u ∈ Set.Icc s₀ Λ) →
      ∀ m : ℕ, 1 ≤ m → m + 1 ≤ k → ∀ x v : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => iteratedFDeriv ℝ m (flowEuler V b π ω) (x + v) -
        iteratedFDeriv ℝ m (flowEuler V b π ω) x -
        fderiv ℝ (iteratedFDeriv ℝ m (flowEuler V b π ω)) x v) q P ≤
        ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := h.exists_lintegral_iteratedFDeriv_sub_le B hq
  refine ⟨A ^ (q : ℝ)⁻¹, by positivity, fun b hb π hπ hmem m hm1 hmk x v => ?_⟩
  refine eLpNorm_remainder_le (P := P) (F := fun ω => iteratedFDeriv ℝ m (flowEuler V b π ω))
    (fun ω => contDiff_iteratedFDeriv_flowEuler h (by omega) b π ω)
    (stronglyMeasurable_fderiv_iteratedFDeriv h (by omega) b π) (by omega) hA0
    (fun y z => ?_) x v (((aestronglyMeasurable_iteratedFDeriv h (by omega) b π _).sub
      (aestronglyMeasurable_iteratedFDeriv h (by omega) b π x)).sub
      ((ContinuousLinearMap.apply ℝ _ v).continuous.comp_stronglyMeasurable
        ((stronglyMeasurable_fderiv_iteratedFDeriv h (by omega) b π).comp_measurable
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
  simp only [norm_fderiv_iteratedFDeriv_sub]
  exact hA b hb π hπ hmem (m + 1) (by omega) hmk y z

/-- A multiplier taking values of a continuous function is bounded on `[s₀, Λ]`. -/
theorem exists_bound_flowMultiplier (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ) :
    ∃ B : ℝ, ∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := s₀) (b := Λ)).exists_bound_of_continuousOn hκ.continuousOn
  refine ⟨B, fun a a' ha haa' ha' => ?_⟩
  obtain ⟨τ, hτ, he⟩ := hb a a' haa'
  rw [he, ← Real.norm_eq_abs]
  exact hB τ ⟨ha.trans hτ.1, hτ.2.trans ha'⟩

/-- The points of a partition of `[s, t] ⊆ [s₀, Λ]` lie in `[s₀, Λ]`. -/
theorem mem_Icc_of_isFlowPartition {π : List ℝ≥0} (hπ : IsFlowPartition s t π)
    (hs : s₀ ≤ s) (ht : t ≤ Λ) {u : ℝ≥0} (hu : u ∈ π) : u ∈ Icc s₀ Λ := by
  have hn := List.ne_nil_of_mem hu
  have hh : π.head hn = s := by simpa only [List.head?_eq_some_head hn, Option.some.injEq] using hπ.1
  have hl : π.getLast hn = t := by
    simpa only [List.getLast?_eq_some_getLast hn, Option.some.injEq] using hπ.2.1
  exact ⟨hs.trans (hh ▸ hπ.2.2.rel_head hu), (hl ▸ hπ.2.2.rel_getLast hu).trans ht⟩

/-- Each `D^mφ^π(x)`, `1 ≤ m ≤ k + 1`, has finite `q`-th moment. -/
theorem IsFlowDriverK.memLp_iteratedFDeriv_flowEuler [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ)
    (hs : s₀ ≤ s) (ht : t ≤ Λ) {π : List ℝ≥0} (hπ : IsFlowPartition s t π) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m ≤ k + 1) {q : ℕ} (hq : 2 ≤ q) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω => iteratedFDeriv ℝ m (flowEuler V b π ω) x) q P := by
  obtain ⟨B, hB⟩ := exists_bound_flowMultiplier (s₀ := s₀) (Λ := Λ) hκ hb
  obtain ⟨C, hC⟩ := h.exists_moment_iteratedFDeriv_flowEuler_le B hq
  have hM : StronglyMeasurable fun ω => iteratedFDeriv ℝ m (flowEuler V b π ω) x :=
    (h.stronglyMeasurable_iteratedFDeriv_flowEuler (by omega) b π).comp_measurable
      (measurable_id.prodMk measurable_const)
  have hp : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  apply (integrable_norm_rpow_iff hM.aestronglyMeasurable hp (ENNReal.natCast_ne_top q)).1
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using
    (hC b hB π hπ.2.2 (fun _ hu => mem_Icc_of_isFlowPartition hπ hs ht hu) m hm1 hmk x).1

/-- **The derivatives `D^mφ^π`, `1 ≤ m ≤ k`, are uniformly `L^q`-Cauchy** along partitions of
`[s, t]` of small mesh, uniformly in the point. -/
theorem IsFlowDriverK.eLpNorm_iteratedFDeriv_cauchy [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ)
    (hs : s₀ ≤ s) (hst : s ≤ t) (ht : t ≤ Λ) {q : ℕ} (hq : 2 ≤ q) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ ε > (0 : ℝ),
      ∃ δ > (0 : ℝ), ∀ π ρ : List ℝ≥0, IsFlowPartition s t π → IsFlowPartition s t ρ →
      (mesh π : ℝ) ≤ δ → (mesh ρ : ℝ) ≤ δ → ∀ x : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => iteratedFDeriv ℝ m (flowEuler V b π ω) x -
        iteratedFDeriv ℝ m (flowEuler V b ρ ω) x) q P ≤ ENNReal.ofReal ε := by
  intro m
  induction m with
  | zero => intro h1; omega
  | succ n ih =>
    intro _ hnk ε hε
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨δ, hδ, hC⟩ := flowDriver_jacobian_cauchy h.toIsFlowDriver hκ hb hs hst ht hq hε
      exact ⟨δ, hδ, fun π ρ hπ hρ hπδ hρδ x =>
        (eLpNorm_congr_norm_ae ((aestronglyMeasurable_iteratedFDeriv h (by omega) b π x).sub
          (aestronglyMeasurable_iteratedFDeriv h (by omega) b ρ x))
          (((h.toIsFlowDriver.measurable_fderiv_flowEuler (b := b) π).comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable.sub
            ((h.toIsFlowDriver.measurable_fderiv_flowEuler (b := b) ρ).comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          (ae_of_all _ fun ω => norm_iteratedFDeriv_one_sub _ _ x)).trans_le
          (hC π ρ hπ hρ hπδ hρδ x)⟩
    · obtain ⟨B, hB⟩ := exists_bound_flowMultiplier (s₀ := s₀) (Λ := Λ) hκ hb
      obtain ⟨C, hC0, hrem⟩ := h.exists_eLpNorm_iteratedFDeriv_remainder_le B hq
      obtain ⟨δ, hδ, hδ'⟩ := exists_eLpNorm_fderiv_sub_le (P := P) (Q := IsFlowPartition s t)
        (μ := fun π => (mesh π : ℝ)) (F := fun π ω => iteratedFDeriv ℝ n (flowEuler V b π ω))
        (p := (q : ℝ≥0∞)) (by exact_mod_cast (show 1 ≤ q by omega))
        (fun π x => ((stronglyMeasurable_fderiv_iteratedFDeriv h (by omega) b π).comp_measurable
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (ih hn (by omega))
        ⟨C, hC0, fun π hπ x v => hrem b hB π hπ.2.2
          (fun _ hu => mem_Icc_of_isFlowPartition hπ hs ht hu) n hn hnk x v⟩ hε
      exact ⟨δ, hδ, fun π ρ hπ hρ hπδ hρδ x =>
        (eLpNorm_congr_norm_ae ((aestronglyMeasurable_iteratedFDeriv h (by omega : n + 1 ≤ k + 2) b π x).sub
          (aestronglyMeasurable_iteratedFDeriv h (by omega : n + 1 ≤ k + 2) b ρ x))
          (((stronglyMeasurable_fderiv_iteratedFDeriv h (by omega) b π).comp_measurable
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable.sub
            ((stronglyMeasurable_fderiv_iteratedFDeriv h (by omega) b ρ).comp_measurable
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          (ae_of_all _ fun ω => (norm_fderiv_iteratedFDeriv_sub _ _ n x x).symm)).trans_le (hδ' π ρ hπ hρ hπδ hρδ x)⟩

end MatrixChaos
