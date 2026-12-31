module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.One.Blocks.Restrict
public import ScalarMultifractal.One.Diff.Moments.Observable
public import ScalarMultifractal.One.Pair.CellLaw
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.One.Diff.Limit.Attainable
import ScalarMultifractal.Stationary.Laws.Typical

/-! # The two slopes agree (Section 14.2, Step 9)

Source: `sections/14b-one.tex:580-592`. The set of the states whose normalized measure lies in the closed set
`F_S` is closed, and the label of such a state is `D₀`. If the cells which miss `F_S` on a positive proportion
of the super-blocks have exponentially small mass (e.dif0.quenched), then every attainable law has the mean
entropy `D₀`, and both one-sided slopes at `q = 1` are `D₀`. -/

public section

open MeasureTheory Filter Topology Set PiNat Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open ScalarMultifractal.One.Pair ScalarMultifractal.One.Blocks ScalarMultifractal.One.Diff.Moments
open ScalarMultifractal.Stationary
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- The states whose normalized measure is in `F`. -/
private def goodStates (F : Set (Measure (Vec d))) : Set (State (Digit d) (ℤ → ShellField d)) :=
  {y | (y.1 : Measure (ℕ → Digit d)).map point ∈ F}

private theorem isClosed_goodStates {F : Set (Measure (Vec d))}
    (hF : IsClosed {p : ProbabilityMeasure (Vec d) | (p : Measure (Vec d)) ∈ F}) : IsClosed (goodStates F) :=
  hF.preimage ((ProbabilityMeasure.continuous_map continuous_point).comp continuous_fst)

/-- The mass of the addresses which miss `F` is the normalized mass of the points of `A_*` which miss `F`. -/
private theorem measure_missCount_eq {τ : Measure (Vec d)} [IsFiniteMeasure τ]
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) (h0 : τ (cube 0 (-2)) ≠ 0)
    (g : ℤ → ShellField d) (F : Set (Measure (Vec d))) {H B : ℕ} (M r : ℕ) {T : ℕ} (hT : T ≠ 0) (a : ℝ) :
    (triadicLaw τ h0 : Measure (ℕ → Digit d)).real {α | a * T <
        missCount (fun i ↦ childShells (digitVec i)) (triadicLaw τ h0, g) (goodStates F) H B M r T α} =
      (τ.real (cube 0 (-2)))⁻¹ * τ.real (cube 0 (-2) ∩
        {x | a < failedFraction (fun m z ↦ cellLaw τ m z ∉ F) H B M r T x}) := by
  classical
  let N (α : ℕ → Digit d) : ℕ := {t ∈ Finset.range T | ∀ j ∈ Finset.Ico (t * M) ((t + 1) * M),
    cellLaw τ (-2 - (r + j * H + B : ℕ)) (centre α (r + j * H + B)) ∉ F}.card
  have hN : Measurable N := by
    have h (m : ℕ) : Measurable fun α : ℕ → Digit d ↦ centre α m :=
      (continuous_of_dependsOn (n := m) fun α β h ↦
        (centre_eq_iff.2 fun i hi ↦ (h i hi).symm).symm).measurable
    have h2 : N = fun α ↦ ∑ t ∈ Finset.range T, if ∀ j ∈ Finset.Ico (t * M) ((t + 1) * M),
        cellLaw τ (-2 - (r + j * H + B : ℕ)) (centre α (r + j * H + B)) ∉ F then 1 else 0 :=
      funext fun α ↦ Finset.card_filter _ _
    rw [h2]
    refine Finset.measurable_sum _ fun t _ ↦ Measurable.ite ?_ measurable_const measurable_const
    have h3 : {α : ℕ → Digit d | ∀ j ∈ Finset.Ico (t * M) ((t + 1) * M),
        cellLaw τ (-2 - (r + j * H + B : ℕ)) (centre α (r + j * H + B)) ∉ F} =
        ⋂ j ∈ Finset.Ico (t * M) ((t + 1) * M), (fun α ↦ centre α (r + j * H + B)) ⁻¹'
          {z | cellLaw τ (-2 - (r + j * H + B : ℕ)) z ∉ F} := by ext; simp
    rw [h3]
    exact Finset.measurableSet_biInter _ fun j _ ↦ h _ (.of_discrete)
  have hD : MeasurableSet {α : ℕ → Digit d | a * T < N α} :=
    measurableSet_lt measurable_const (measurable_from_top.comp hN)
  have h1 : (triadicLaw τ h0 : Measure (ℕ → Digit d)).real {α | a * T <
        missCount (fun i ↦ childShells (digitVec i)) (triadicLaw τ h0, g) (goodStates F) H B M r T α} =
      (triadicLaw τ h0 : Measure (ℕ → Digit d)).real {α | a * T < N α} := by
    refine measureReal_congr ?_
    filter_upwards [ae_cylinder_ne_zero (triadicLaw τ h0)] with α hα
    have h2 (n : ℕ) : states (fun i ↦ childShells (digitVec i)) (triadicLaw τ h0, g) α n ∈ goodStates F ↔
        cellLaw τ (-2 - (n : ℤ)) (centre α n) ∈ F := by
      rw [goodStates, mem_ofPred_eq, states_fst, map_point_condLaw_triadicLaw hτ h0 (hα n)]
    have h3 : missCount (fun i ↦ childShells (digitVec i)) (triadicLaw τ h0, g) (goodStates F) H B M r T α = N α := by
      unfold missCount
      simp only [h2, N]
    exact congrArg (fun n : ℕ ↦ a * T < n) h3
  rw [h1, measureReal_def, triadicLaw_apply h0 hD, ENNReal.toReal_mul, ENNReal.toReal_inv]
  congr 2
  refine congrArg _ (Set.ext fun x ↦ and_congr_right fun hx ↦ ?_)
  have hx0 : cellOf (-2) x = 0 := by
    refine cellOf_eq_of_mem ?_
    rwa [show latticePt (d := d) (-2) 0 = 0 by ext i; simp [latticePt]]
  have h4 : (N (address x) : ℝ) / T = failedFraction (fun m z ↦ cellLaw τ m z ∉ F) H B M r T x := by
    unfold failedFraction
    simp only [N, centre_address hx0]
  change a * T < N (address x) ↔ a < _
  rw [← h4, lt_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hT))]

/-- **(e.dif0.quenched)**, for one realization of the trace measure `τ`: for every `k` there are `M` and `T₀` such
that for all shifts `r < M H` and all `T ≥ T₀` the points of `A_*` whose cells miss `F` throughout more than
`T / (k + 1)` of the first `T` super-blocks have at most the proportion `e^{-T}` of the mass of `A_*`. -/
@[expose] def RarelyMissed (τ : Measure (Vec d)) (F : Set (Measure (Vec d))) (H B : ℕ) : Prop :=
  ∀ k : ℕ, ∃ M T₀ : ℕ, 0 < M ∧ ∀ r < M * H, ∀ T ≥ T₀,
    τ.real (cube 0 (-2) ∩ {x | (k + 1 : ℝ)⁻¹ < failedFraction (fun m z ↦ cellLaw τ m z ∉ F) H B M r T x}) ≤
      Real.exp (-T) * τ.real (cube 0 (-2))

/-- One realization: under (e.dif0.quenched) the label of an attainable law is `D₀`. -/
private theorem integral_label_eq {τ : Measure (Vec d)} [IsFiniteMeasure τ]
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) (h0 : τ (cube 0 (-2)) ≠ 0)
    (g : ℤ → ShellField d) {F : Set (Measure (Vec d))} {D₀ : ℝ}
    (hF : IsClosed {p : ProbabilityMeasure (Vec d) | (p : Measure (Vec d)) ∈ F})
    (hdim : ∀ p ∈ F, IsProbabilityMeasure p → p {x | localDims p x = ((D₀ : EReal), (D₀ : EReal))} ≠ 0)
    {H B : ℕ} (hB : B < H) (hq : RarelyMissed τ F H B)
    {Q : ProbabilityMeasure (State (Digit d) (ℤ → ShellField d))}
    (hQ : IsAttainable (fun i ↦ childShells (digitVec i)) (triadicLaw τ h0, g) Q)
    {ψ : State (Digit d) (ℤ → ShellField d) → ℝ} (hψm : Measurable ψ)
    (hψ : ∀ᵐ y ∂(Q : Measure (State (Digit d) (ℤ → ShellField d))), ∀ᵐ α ∂(y.1 : Measure (ℕ → Digit d)),
      ∀ n, ψ (states (fun i ↦ childShells (digitVec i)) y α n) = ψ y)
    (hψdim : ∀ᵐ y ∂(Q : Measure (State (Digit d) (ℤ → ShellField d))),
      IsExactDimensional ((y.1 : Measure (ℕ → Digit d)).map point) (ψ y)) :
    ∫ y, ψ y ∂(Q : Measure (State (Digit d) (ℤ → ShellField d))) = D₀ := by
  have hψD : ∀ᵐ y ∂(Q : Measure (State (Digit d) (ℤ → ShellField d))), ψ y = D₀ := by
    refine ae_eq_of_missCount (fun i ↦ continuous_childShells _) hQ (isClosed_goodStates hF) hψm hψ ?_ hB
      fun k ↦ ?_
    · filter_upwards [hψdim] with y hy hyF
      have hpr : IsProbabilityMeasure ((y.1 : Measure (ℕ → Digit d)).map point) := inferInstance
      obtain ⟨x, hx, hx'⟩ := ((frequently_ae_mem_iff.2 (hdim _ hyF hpr)).and_eventually hy).exists
      exact EReal.coe_injective (hx'.1.symm.trans (congrArg Prod.fst hx))
    · obtain ⟨N, T₀, hN, h5⟩ := hq k
      refine ⟨N, T₀ + 1, hN, fun r hr T hT ↦ ?_⟩
      have hT0 : T ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le T₀.succ_pos hT)
      refine (measure_missCount_eq hτ h0 g F N r hT0 _).trans_le ?_
      have hpos : 0 < τ.real (cube 0 (-2)) := ENNReal.toReal_pos h0 (measure_ne_top _ _)
      rw [inv_mul_le_iff₀ hpos, mul_comm]
      exact h5 r hr T (Nat.le_of_succ_le hT)
  rw [integral_congr_ae hψD, integral_const, probReal_univ, one_smul]

/-- **Step 9.** If the cells of `A_*` rarely miss a closed set `F` whose laws charge the points with the local
dimensions `(D₀, D₀)`, with positive probability, then both one-sided derivatives of `μ_q` at `q = 1` are
`d - D₀`. -/
theorem exists_slopes_eq (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (μe : ℝ → ℝ) (mplus mminus : ℝ), (∀ q ∈ Icc (3 / 4 : ℝ) (5 / 4), IsDissipationExponent M q (μe q)) →
        HasDerivWithinAt μe mplus (Ioi 1) 1 → HasDerivWithinAt μe mminus (Iio 1) 1 → mminus ≤ mplus →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (D₀ : ℝ) (F : Set (Measure (Vec d))),
        IsClosed {p : ProbabilityMeasure (Vec d) | (p : Measure (Vec d)) ∈ F} →
        (∀ p ∈ F, IsProbabilityMeasure p → p {x | localDims p x = ((D₀ : EReal), (D₀ : EReal))} ≠ 0) →
      ∀ H B : ℕ, B < H → (∃ᵐ ω ∂M.P.toMeasure, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ≠ 0 ∧
        RarelyMissed (traceMeasure (μ ω) (hμ ω)) F H B) →
      d - mplus = D₀ ∧ d - mminus = D₀ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_typical_stationary d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μe mplus mminus hμe hp hm hpm μ hμE hμ D₀ F hF hdim
    H B hB hfreq ↦ ?_⟩
  obtain ⟨ω, ⟨h0, hq⟩, ⟨_, h1⟩, _, h2⟩ := (hfreq.and_eventually
    ((H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot μe mplus mminus hμe hp hm μ hμE).and
      (H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμE))).exists
  have hτ := (h2 none).2.1
  obtain ⟨-, h3, h4, -⟩ := h1 none h0
  -- every attainable law has the mean entropy `D₀`
  have key (t : ℝ) (ht : t ∈ Icc (d - mplus) (d - mminus)) : t = D₀ := by
    rw [← h4] at ht
    obtain ⟨Q, hQ, rfl⟩ := ht
    obtain ⟨-, ⟨ψ, hψm, -, hψ, hψdim, hψint⟩, -⟩ := h3 Q hQ
    exact hψint.symm.trans (integral_label_eq hτ h0 _ hF hdim hB hq hQ hψm hψ hψdim)
  exact ⟨key _ ⟨le_rfl, by linarith⟩, key _ ⟨by linarith, le_rfl⟩⟩

end ScalarMultifractal.One.Diff.Limit
