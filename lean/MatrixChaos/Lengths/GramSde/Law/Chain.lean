module

public import MatrixChaos.Lengths.GramSde.Law.Step

/-! # Two Gram chains driven by comparable noises stay close

`sections/06-pf-brownian.tex:47`. Let `X_{k+1} = √X_k R_k √X_k` and `Y_{k+1} = √Y_k R'_k √Y_k` with
`X_0 = Y_0`, where `R_k` and `R_k - R'_k` are centred and independent of the past `𝒢_k`. Localizing
at `A_k = {X_j, Y_j ∈ gramBox n, j ≤ k}` the one-step estimate `gramChain_step` and the grid
Gronwall recursion give `E|1_{A_k}(X_k - Y_k)|² ≤ 2d²n² q k exp(2dn² p k)`, where `p`, `q` bound
`E|R_k - 1|²`, `E|R_k - R'_k|²`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- The event that both chains stay in `gramBox n` up to step `k`. -/
@[expose] def gramChainEvent (n : ℝ) (X Y : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) : Set Ω :=
  {ω | ∀ j ≤ k, X j ω ∈ gramBox n ∧ Y j ω ∈ gramBox n}

theorem gramChainEvent_anti {n : ℝ} {X Y : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {j k : ℕ}
    (hjk : j ≤ k) : gramChainEvent n X Y k ⊆ gramChainEvent n X Y j :=
  fun _ hω i hi => hω i (hi.trans hjk)

theorem measurableSet_gramChainEvent {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢m : Monotone 𝒢) {n : ℝ}
    {X Y : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {k : ℕ} (hX : ∀ j ≤ k, Measurable[𝒢 j] (X j))
    (hY : ∀ j ≤ k, Measurable[𝒢 j] (Y j)) : MeasurableSet[𝒢 k] (gramChainEvent n X Y k) := by
  have he : gramChainEvent n X Y k = ⋂ j ∈ Finset.range (k + 1),
      ({ω | X j ω ∈ gramBox n} ∩ {ω | Y j ω ∈ gramBox n}) := by
    ext ω
    simp [gramChainEvent, forall_and]
  rw [he]
  refine Finset.measurableSet_biInter _ fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact (((hX j hj').mono (h𝒢m hj') le_rfl) (isClosed_gramBox n).measurableSet).inter
    (((hY j hj').mono (h𝒢m hj') le_rfl) (isClosed_gramBox n).measurableSet)

open EulerL2 in
/-- **Gronwall for two Gram chains.**  See the module docstring. -/
theorem gramChain_energy_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢m : Monotone 𝒢) (h𝒢 : ∀ k, 𝒢 k ≤ mΩ) {n : ℝ} (hn : 0 < n)
    {X Y R R' : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {N : ℕ}
    (hX : ∀ k ≤ N, Measurable[𝒢 k] (X k)) (hY : ∀ k ≤ N, Measurable[𝒢 k] (Y k)) (hX0 : X 0 = Y 0)
    (hXs : ∀ k < N, ∀ᵐ ω ∂P,
      X (k + 1) ω = CFC.sqrt (X k ω) * R k ω * CFC.sqrt (X k ω))
    (hYs : ∀ k < N, ∀ᵐ ω ∂P,
      Y (k + 1) ω = CFC.sqrt (Y k ω) * R' k ω * CFC.sqrt (Y k ω))
    (hU₁m : ∀ k < N, Measurable fun ω => R k ω - 1)
    (hU₁i : ∀ k < N, Indep (MeasurableSpace.comap (fun ω => R k ω - 1) inferInstance) (𝒢 k) P)
    (hU₁ : ∀ k < N, ∀ i j, MemLp (fun ω => (R k ω - 1) i j) 2 P)
    (hm₁ : ∀ k < N, ∀ i j, ∫ ω, (R k ω - 1) i j ∂P = 0)
    (hU₂m : ∀ k < N, Measurable fun ω => R k ω - R' k ω)
    (hU₂i : ∀ k < N,
      Indep (MeasurableSpace.comap (fun ω => R k ω - R' k ω) inferInstance) (𝒢 k) P)
    (hU₂ : ∀ k < N, ∀ i j, MemLp (fun ω => (R k ω - R' k ω) i j) 2 P)
    (hm₂ : ∀ k < N, ∀ i j, ∫ ω, (R k ω - R' k ω) i j ∂P = 0)
    {p q : ℝ} (hp : ∀ k < N, energy P (fun ω => R k ω - 1) ≤ p)
    (hq : ∀ k < N, energy P (fun ω => R k ω - R' k ω) ≤ q) :
    ∀ k ≤ N, energy P ((gramChainEvent n X Y k).indicator fun ω => X k ω - Y k ω) ≤
      2 * d ^ 2 * n ^ 2 * q * k * Real.exp (2 * d * n ^ 2 * p * k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have : (gramChainEvent n X Y 0).indicator (fun ω => X 0 ω - Y 0 ω) = 0 := by
      funext ω; simp [hX0]
    simp [this, energy, gramLaw_frobNorm_zero]
  | succ k ih =>
    intro hk
    have hkN : k < N := hk
    have ih := ih hkN.le
    have hp0 : 0 ≤ p := (energy_nonneg _).trans (hp k hkN)
    have hq0 : 0 ≤ q := (energy_nonneg _).trans (hq k hkN)
    obtain ⟨hmem, hstep⟩ := gramChain_step (h𝒢 k) hn
      (measurableSet_gramChainEvent h𝒢m (fun j hj => hX j (hj.trans hkN.le))
        (fun j hj => hY j (hj.trans hkN.le)))
      (hX k hkN.le) (hY k hkN.le) (fun ω hω => hω k le_rfl) (hU₁m k hkN) (hU₁i k hkN) (hU₁ k hkN)
      (hm₁ k hkN) (hU₂m k hkN) (hU₂i k hkN) (hU₂ k hkN) (hm₂ k hkN) (hp k hkN) (hq k hkN)
    have h1 : energy P ((gramChainEvent n X Y (k + 1)).indicator fun ω => X (k + 1) ω - Y (k + 1) ω) ≤
        energy P ((gramChainEvent n X Y k).indicator fun ω =>
          CFC.sqrt (X k ω) * R k ω * CFC.sqrt (X k ω) -
            CFC.sqrt (Y k ω) * R' k ω * CFC.sqrt (Y k ω)) := by
      unfold energy
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_sq_frobNorm hmem) ?_
      filter_upwards [hXs k hkN, hYs k hkN] with ω h1 h2
      by_cases hω : ω ∈ gramChainEvent n X Y (k + 1)
      · have hω' := gramChainEvent_anti (Nat.le_succ k) hω
        simp [Set.indicator_of_mem hω, Set.indicator_of_mem hω', h1, h2]
      · simp only [Set.indicator_of_notMem hω]
        rw [gramLaw_frobNorm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    refine h1.trans (hstep.trans ?_)
    set a := 2 * (d : ℝ) * n ^ 2 * p with ha
    set b := 2 * (d : ℝ) ^ 2 * n ^ 2 * q with hb
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have e1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have e2 : 1 ≤ Real.exp (a * ((k + 1 : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
    have e3 : Real.exp (a * (k : ℝ)) * Real.exp a = Real.exp (a * ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have h0 : 0 ≤ b * k * Real.exp (a * k) := by positivity
    calc _ ≤ (1 + a) * (b * k * Real.exp (a * k)) + b := by
          gcongr
      _ ≤ Real.exp a * (b * k * Real.exp (a * k)) + b := by gcongr
      _ ≤ b * ((k + 1 : ℕ) : ℝ) * Real.exp (a * ((k + 1 : ℕ) : ℝ)) := by
          have e4 : Real.exp a * (b * k * Real.exp (a * k)) =
              b * k * Real.exp (a * ((k + 1 : ℕ) : ℝ)) := by rw [← e3]; ring
          rw [e4]
          push_cast at e2 ⊢
          nlinarith [mul_le_mul_of_nonneg_left e2 hb0]

end MatrixChaos
