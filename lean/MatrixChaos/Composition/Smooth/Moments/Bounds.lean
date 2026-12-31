module

public import MatrixChaos.Composition.Smooth.Moments.Order
import MatrixChaos.Composition.Smooth.Moments.Norm
import MatrixChaos.Composition.Moments.Jacobian

/-! # Uniform `L^q` bounds on all derivatives of an Euler composition

For a flow driver `IsFlowDriverK k`, the derivatives `D^mφ^π(x)`, `1 ≤ m ≤ k + 1`, are bounded in
`L^q` uniformly over the multipliers (bounded by `B`), the partitions and the point: the case
`m = 1` is the Jacobian bound, and each higher order follows from the lower ones by
`flowMoment_jet_steps` (induction on `m`, with the exponent `m * q` for the lower orders).
-/

public section

open MeasureTheory Finset
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The operator norm of the `i`-th derivative of an Euler composition over a sequence of times is
measurable. -/
theorem IsFlowDriverK.measurable_norm_iteratedFDeriv_steps (h : IsFlowDriverK k P 𝓕 s₀ Λ V)
    {i : ℕ} (hi : i ≤ k + 2) {b : ℝ≥0 → ℝ≥0 → ℝ} {N : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : ∀ j < N, s₀ ≤ τ j ∧ τ j ≤ τ (j + 1) ∧ τ (j + 1) ≤ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω => ‖iteratedFDeriv ℝ i (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ := by
  have hVi : ∀ u ω, ContDiff ℝ (i : WithTop ℕ∞) (V u ω) := fun u ω =>
    (h.smooth_k u ω).of_le (by exact_mod_cast hi)
  have hL := measurable_jetArr_of (m := mΩ) (f := fun ω => flowEuler V b
    ((List.range (N + 1)).map τ) ω) (fun ω => contDiff_flowEuler hVi _ ω) le_rfl
    (fun y => ((h.toIsFlowDriver.measurable_flowEuler_steps hτ y N le_rfl).mono (h.le _)
      le_rfl).stronglyMeasurable) x
  exact measurable_norm_of_basisTuple
    ((measurable_pi_apply (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))).comp hL)

/-- The first derivative, from the Jacobian bound in the basis directions. -/
private theorem exists_moment_iteratedFDeriv_one_steps [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ j < N, s₀ ≤ τ j ∧ τ j ≤ τ (j + 1) ∧ τ (j + 1) ≤ Λ) → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ 1
        (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ 1 (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ q ∂P ≤ C := by
  obtain ⟨C, hC0, hC⟩ := flowMoment_fderiv_steps h.toIsFlowDriver B hq
  refine ⟨(Fintype.card (Fin 1 → Fin d) : ℝ) ^ q * (Fintype.card (Fin 1 → Fin d) * C),
    by positivity, fun b hb N τ hτ x => ?_⟩
  have key : ∀ a : Fin 1 → Fin d, MemLp (fun ω => iteratedFDeriv ℝ 1
      (flowEuler V b ((List.range (N + 1)).map τ) ω) x (basisTuple a)) q P ∧
      ∫ ω, ‖iteratedFDeriv ℝ 1 (flowEuler V b ((List.range (N + 1)).map τ) ω) x
        (basisTuple a)‖ ^ q ∂P ≤ C := fun a => by
    have := hC b hb N τ hτ x (EuclideanSpace.single (a 0) 1)
    simpa [iteratedFDeriv_one_apply, basisTuple] using this
  exact flowMoment_norm_pow_le_sum (P := P) (by omega)
    (T := fun ω => ‖iteratedFDeriv ℝ 1 (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖)
    (Y := fun (a : Fin 1 → Fin d) ω => iteratedFDeriv ℝ 1
      (flowEuler V b ((List.range (N + 1)).map τ) ω) x (basisTuple a))
    (h.measurable_norm_iteratedFDeriv_steps (by omega) hτ x).aestronglyMeasurable
    (fun ω => by rw [norm_norm]; exact flowJet_norm_le _) (fun a => (key a).1)
    (fun a => (key a).2) |> fun r => by simpa only [norm_norm] using r

/-- **Uniform `L^q` bounds on `D^mφ^π`, `1 ≤ m ≤ k + 1`**, along sequences of times. -/
theorem IsFlowDriverK.exists_moment_iteratedFDeriv_steps [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (B : ℝ) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → ∀ {q : ℕ}, 2 ≤ q →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ j < N, s₀ ≤ τ j ∧ τ j ≤ τ (j + 1) ∧ τ (j + 1) ≤ Λ) → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ m
        (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ m (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ q ∂P ≤ C := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm1 hmk q hq
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl : m = 1 := by omega
      exact exists_moment_iteratedFDeriv_one_steps h B hq
    · have hq' : 2 ≤ m * q := by nlinarith
      have hC : ∀ m' : ℕ, m' ∈ Ico 1 m → ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
          (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
          (∀ j < N, s₀ ≤ τ j ∧ τ j ≤ τ (j + 1) ∧ τ (j + 1) ≤ Λ) →
          ∀ x : EuclideanSpace ℝ (Fin d),
          Integrable (fun ω => ‖iteratedFDeriv ℝ m'
            (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ (m * q)) P ∧
          ∫ ω, ‖iteratedFDeriv ℝ m' (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ (m * q)
            ∂P ≤ C := fun m' hm' =>
        ih m' (mem_Ico.1 hm').2 (mem_Ico.1 hm').1 ((mem_Ico.1 hm').2.le.trans hmk) hq'
      choose! Cf hCf0 hCf using hC
      obtain ⟨C, hC0, hC⟩ := flowMoment_jet_steps h B hm hmk hq (∑ m' ∈ Ico 1 m, Cf m')
        (fun m' h1 h2 b hb N τ hτ x => ⟨(hCf m' (mem_Ico.2 ⟨h1, h2⟩) b hb N τ hτ x).1,
          (hCf m' (mem_Ico.2 ⟨h1, h2⟩) b hb N τ hτ x).2.trans
            (single_le_sum (f := Cf) (fun j hj => (hCf0 j hj)) (mem_Ico.2 ⟨h1, h2⟩))⟩)
      exact ⟨C, hC0, hC⟩

/-- **Uniform `L^q` bounds on `D^mφ^π`, `1 ≤ m ≤ k + 1`**, for the lists `π` increasing in
`[s₀, Λ]`. -/
theorem IsFlowDriverK.exists_moment_iteratedFDeriv_flowEuler_le [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, ∀ b : ℝ≥0 → ℝ≥0 → ℝ, (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → (∀ u ∈ π, u ∈ Set.Icc s₀ Λ) →
      ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ m (flowEuler V b π ω) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ m (flowEuler V b π ω) x‖ ^ q ∂P ≤ C := by
  have hC : ∀ m : ℕ, m ∈ Icc 1 (k + 1) → ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ j < N, s₀ ≤ τ j ∧ τ j ≤ τ (j + 1) ∧ τ (j + 1) ≤ Λ) → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ m
        (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ m (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ q ∂P ≤ C :=
    fun m hm => h.exists_moment_iteratedFDeriv_steps B m (mem_Icc.1 hm).1 (mem_Icc.1 hm).2 hq
  choose! Cf hCf0 hCf using hC
  refine ⟨∑ m ∈ Icc 1 (k + 1), Cf m, fun b hb π hπ hmem m hm1 hmk x => ?_⟩
  obtain ⟨N, τ, hτ, e⟩ := flowEuler_exists_steps (Ω := Ω) (d := d) hπ hmem
  have hm : m ∈ Icc 1 (k + 1) := mem_Icc.2 ⟨hm1, hmk⟩
  have := hCf m hm b hb N τ hτ x
  simp only [e]
  exact ⟨this.1, this.2.trans (single_le_sum (f := Cf) hCf0 hm)⟩

end MatrixChaos
