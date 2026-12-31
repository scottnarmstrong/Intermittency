module

public import LagrangianIntermittency.Frozen.Defs.windowOf
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
import LagrangianIntermittency.Frozen.windowOf_apply
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.Units

/-!
# The self-normalized window of a martingale (Corollary 3.20, `11-law.tex:85`)

The map `(f, a) ↦ f / √a` on windows, with the value `0` when `a` has no positive lower bound, and
its identification with the window `Θ_s = 𝖬_{sτ} A_{sτ}^{−1/2}` of the paper for a continuous `𝖬` and
a continuous nondecreasing finite `A`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

section Ratio

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- `s ↦ √(a s)`. -/
@[expose] noncomputable def llsim_sqrt (a : C(X, ℝ)) : C(X, ℝ) :=
  (⟨Real.sqrt, Real.continuous_sqrt⟩ : C(ℝ, ℝ)).comp a

/-- `f / √a`, and `0` if `a` is not positive everywhere (`11-law.tex:85`: the map on `𝒪` and off
it, in its first component). -/
@[expose] noncomputable def llsim_ratio (p : C(X, ℝ) × C(X, ℝ)) : C(X, ℝ) :=
  p.1 * Ring.inverse (llsim_sqrt p.2)

omit [CompactSpace X] in
private theorem llsim_isUnit_sqrt {a : C(X, ℝ)} : IsUnit (llsim_sqrt a) ↔ ∀ s, 0 < a s := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  exact forall_congr' fun s ↦ Real.sqrt_ne_zero'

omit [CompactSpace X] in
/-- On the set `𝒪` of the positive functions the map is the pointwise quotient. -/
theorem llsim_ratio_apply {f a : C(X, ℝ)} (ha : ∀ s, 0 < a s) (s : X) :
    llsim_ratio (f, a) s = f s / Real.sqrt (a s) := by
  have h := congrArg (fun φ : C(X, ℝ) ↦ φ s)
    (Ring.inverse_mul_cancel _ (llsim_isUnit_sqrt.2 ha))
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply] at h
  rw [llsim_ratio, ContinuousMap.mul_apply, div_eq_mul_inv,
    eq_inv_of_mul_eq_one_left h]
  rfl

omit [CompactSpace X] in
/-- Off `𝒪` the map vanishes. -/
theorem llsim_ratio_eq_zero (f : C(X, ℝ)) {a : C(X, ℝ)} {s : X} (hs : a s = 0) :
    llsim_ratio (f, a) = 0 := by
  rw [llsim_ratio, Ring.inverse_non_unit _ fun h ↦ (llsim_isUnit_sqrt.1 h s).ne' hs, mul_zero]

/-- The map is continuous at the points of `𝒪`. -/
theorem llsim_continuousAt_ratio {p : C(X, ℝ) × C(X, ℝ)} (hp : ∀ s, 0 < p.2 s) :
    ContinuousAt llsim_ratio p := by
  have hs : Continuous fun q : C(X, ℝ) × C(X, ℝ) ↦ llsim_sqrt q.2 :=
    (ContinuousMap.continuous_postcomp _).comp continuous_snd
  have h := NormedRing.inverse_continuousAt (llsim_isUnit_sqrt.2 hp).unit
  rw [IsUnit.unit_spec] at h
  exact continuous_fst.continuousAt.mul
    (ContinuousAt.comp (f := fun q : C(X, ℝ) × C(X, ℝ) ↦ llsim_sqrt q.2) (x := p) h hs.continuousAt)

/-- The map is measurable. -/
theorem llsim_measurable_ratio [MeasurableSpace C(X, ℝ)] [BorelSpace C(X, ℝ)]
    [SecondCountableTopology C(X, ℝ)] :
    Measurable (llsim_ratio : C(X, ℝ) × C(X, ℝ) → C(X, ℝ)) := by
  have hI : Measurable (Ring.inverse : C(X, ℝ) → C(X, ℝ)) := by
    classical
    have hS : MeasurableSet {a : C(X, ℝ) | IsUnit a} := Units.isOpen.measurableSet
    have hc : ContinuousOn (Ring.inverse : C(X, ℝ) → C(X, ℝ)) {a | IsUnit a} := fun a ha ↦ by
      have h := NormedRing.inverse_continuousAt (IsUnit.unit ha)
      rw [IsUnit.unit_spec] at h
      exact h.continuousWithinAt
    have h0 : ContinuousOn (Ring.inverse : C(X, ℝ) → C(X, ℝ)) {a | IsUnit a}ᶜ :=
      (continuousOn_const (c := (0 : C(X, ℝ)))).congr fun a ha ↦ Ring.inverse_non_unit a ha
    have h := hc.measurable_piecewise h0 hS
    rwa [Set.piecewise_same] at h
  exact measurable_fst.mul (hI.comp ((ContinuousMap.continuous_postcomp
    (⟨Real.sqrt, Real.continuous_sqrt⟩ : C(ℝ, ℝ))).measurable.comp measurable_snd))

end Ratio

/-- The inclusion of the window `[ε, t₀]` in `[0, t₀]`. -/
@[expose] def llsim_incl {ε t₀ : ℝ} (hε : 0 ≤ ε) : C(Set.Icc ε t₀, Set.Icc (0 : ℝ) t₀) :=
  ⟨Set.inclusion (Set.Icc_subset_Icc_left hε), continuous_inclusion _⟩

/-- `s ↦ (2s)⁻¹` on `[ε, t₀]`. -/
@[expose] noncomputable def llsim_weight {ε t₀ : ℝ} (hε : 0 < ε) : C(Set.Icc ε t₀, ℝ) :=
  ⟨fun s ↦ (2 * (s : ℝ))⁻¹, (continuous_const.mul continuous_subtype_val).inv₀ fun s ↦
    mul_ne_zero two_ne_zero (hε.trans_le s.2.1).ne'⟩

/-- The pair `(Θ, (A_{sτ}/(2sτσ))_s)` of Corollary 3.20 as a function of the rescaled windows
`M̃ = α M`, `Ã = α² A` of the paths `M`, `A`, with `α² τ σ' = 1`: continuity, the identity for `Θ`
and the identity for the dissipation window. -/
theorem llsim_window_eq {M : ℝ≥0 → ℝ} (hM : Continuous M) {A : ℝ≥0 → ℝ≥0∞} (hA : Monotone A)
    (hAfin : ∀ t, A t < ⊤) (hAc : Continuous A) {α τ σ σ' ε t₀ : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (hατ : α ^ 2 * τ * σ' = 1) (hσ' : σ' ≠ 0) (hε : 0 < ε) (hεt : ε < t₀) :
    let Mt : C(Set.Icc (0 : ℝ) t₀, ℝ) := windowOf 0 t₀ τ fun t ↦ α * M t
    let At : C(Set.Icc (0 : ℝ) t₀, ℝ) := windowOf 0 t₀ τ fun t ↦ α ^ 2 * (A t).toReal
    (Continuous (fun s : Set.Icc ε t₀ ↦
          (A ((s : ℝ) * τ).toNNReal).toReal / (2 * (((s : ℝ) * τ).toNNReal : ℝ) * σ)) ∧
        (0 < A (ε * τ).toNNReal → Continuous (fun s : Set.Icc ε t₀ ↦
          M ((s : ℝ) * τ).toNNReal / Real.sqrt (A ((s : ℝ) * τ).toNNReal).toReal))) ∧
      (if 0 < A (ε * τ).toNNReal then
          windowOf ε t₀ τ (fun t ↦ M t / Real.sqrt (A t).toReal) else 0) =
        llsim_ratio (Mt.comp (llsim_incl hε.le), At.comp (llsim_incl hε.le)) ∧
      windowOf ε t₀ τ (fun t ↦ (A t).toReal / (2 * (t : ℝ) * σ)) =
        (σ' / σ) • (At.comp (llsim_incl hε.le) * llsim_weight hε) := by
  intro Mt At
  have htime : Continuous fun s : Set.Icc (0 : ℝ) t₀ ↦ ((s : ℝ) * τ).toNNReal :=
    continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)
  have htime' : Continuous fun s : Set.Icc ε t₀ ↦ ((s : ℝ) * τ).toNNReal :=
    continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)
  have hAr : Continuous fun t ↦ (A t).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous hAc fun t ↦ (hAfin t).ne
  have hMt (s : Set.Icc ε t₀) : Mt (llsim_incl hε.le s) = α * M ((s : ℝ) * τ).toNNReal :=
    windowOf_apply (f := fun t ↦ α * M t) (continuous_const.mul (hM.comp htime)) _
  have hAt (s : Set.Icc ε t₀) :
      At (llsim_incl hε.le s) = α ^ 2 * (A ((s : ℝ) * τ).toNNReal).toReal :=
    windowOf_apply (f := fun t ↦ α ^ 2 * (A t).toReal) (continuous_const.mul (hAr.comp htime)) _
  have hpos (s : Set.Icc ε t₀) : 0 < ((s : ℝ) * τ) := mul_pos (hε.trans_le s.2.1) hτ
  have hcast (s : Set.Icc ε t₀) : ((((s : ℝ) * τ).toNNReal : ℝ≥0) : ℝ) = (s : ℝ) * τ :=
    Real.coe_toNNReal _ (hpos s).le
  have hD : Continuous fun s : Set.Icc ε t₀ ↦
      (A ((s : ℝ) * τ).toNNReal).toReal / (2 * (((s : ℝ) * τ).toNNReal : ℝ) * σ) := by
    rcases eq_or_ne σ 0 with h | h
    · simp only [h, mul_zero, div_zero, continuous_const]
    refine (hAr.comp htime').div ((continuous_const.mul
      (NNReal.continuous_coe.comp htime')).mul continuous_const) fun s ↦ ?_
    rw [hcast]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (hpos s).ne') h
  have hApos (h : 0 < A (ε * τ).toNNReal) (s : Set.Icc ε t₀) :
      0 < (A ((s : ℝ) * τ).toNNReal).toReal :=
    ENNReal.toReal_pos (h.trans_le (hA (Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_right s.2.1 hτ.le)))).ne' (hAfin _).ne
  have hΘ (h : 0 < A (ε * τ).toNNReal) : Continuous fun s : Set.Icc ε t₀ ↦
      M ((s : ℝ) * τ).toNNReal / Real.sqrt (A ((s : ℝ) * τ).toNNReal).toReal :=
    (hM.comp htime').div (hAr.comp htime').sqrt fun s ↦ (Real.sqrt_pos.2 (hApos h s)).ne'
  refine ⟨⟨hD, hΘ⟩, ?_, ?_⟩
  · split_ifs with h
    · ext s
      have ha (s : Set.Icc ε t₀) : 0 < At.comp (llsim_incl hε.le) s := by
        rw [ContinuousMap.comp_apply, hAt]
        exact mul_pos (pow_pos hα 2) (hApos h s)
      rw [windowOf_apply (hΘ h), llsim_ratio_apply ha, ContinuousMap.comp_apply,
        ContinuousMap.comp_apply, hMt, hAt, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le,
        mul_div_mul_left _ _ hα.ne']
    · refine (llsim_ratio_eq_zero _ (s := ⟨ε, le_rfl, hεt.le⟩) ?_).symm
      rw [ContinuousMap.comp_apply, hAt]
      change α ^ 2 * (A (ε * τ).toNNReal).toReal = 0
      rw [nonpos_iff_eq_zero.1 (not_lt.1 h), ENNReal.toReal_zero, mul_zero]
  · ext s
    rw [windowOf_apply hD, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      ContinuousMap.comp_apply, hAt, hcast, smul_eq_mul]
    change _ = σ' / σ * (α ^ 2 * (A ((s : ℝ) * τ).toNNReal).toReal * (2 * (s : ℝ))⁻¹)
    have hs : (s : ℝ) ≠ 0 := (hε.trans_le s.2.1).ne'
    have hτ' : τ = (α ^ 2 * σ')⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination hατ)
    rcases eq_or_ne σ 0 with h | h
    · simp only [h, mul_zero, div_zero, zero_mul]
    rw [hτ']
    field_simp

end LagrangianIntermittency.PathLaw
