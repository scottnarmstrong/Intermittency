module

public import ScalarMultifractal.Constancy.Fibre
import Mathlib.Probability.Independence.ZeroOne

/-! # The zero-one law for events decided by the small shells (Section 10.3)

Source: `sections/10-typical.tex:102`. If for almost every sample, and every `L`, the resampling of
the shells above the scale `3^{-L}` almost surely decides an event in the same way, then the event is
almost surely an event of the tail of the shells, and Kolmogorov's law applies. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

private theorem resample_resample (L : ℕ) (x y z : ℤ → ShellField d) :
    resample L (resample L x y) z = resample L x z := by
  funext k
  simp only [resample]
  split <;> rfl

/-- The `σ`-algebra of the shell `k`. -/
private noncomputable abbrev shellAlg (k : ℤ) : MeasurableSpace (ℤ → ShellField d) :=
  MeasurableSpace.comap (fun ω ↦ ω k) inferInstance

/-- **Zero-one law.** An event which the resampling of the large shells almost surely decides in the
same way, at every scale, has probability zero or one. -/
theorem zero_or_one_of_resample (M : ABKModel d) {A : Set (ℤ → ShellField d)} (hA : MeasurableSet A)
    (h : ∀ L : ℕ, 0 < L → ∀ᵐ x ∂M.P.toMeasure, (∀ᵐ y ∂M.P.toMeasure, resample L x y ∈ A) ∨
      ∀ᵐ y ∂M.P.toMeasure, resample L x y ∉ A) :
    M.P.toMeasure A = 0 ∨ M.P.toMeasure A = 1 := by
  let P := M.P.toMeasure
  have hres (L : ℕ) : Measurable fun p : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ resample L p.1 p.2 :=
    (measurePreserving_resample M L).measurable
  let B (L : ℕ) : Set (ℤ → ShellField d) := {x | P {y | resample L x y ∈ Aᶜ} = 0}
  have hBm (L : ℕ) : MeasurableSet (B L) :=
    (measurable_measure_prodMk_left (ν := P) (hres L hA.compl)) (measurableSet_singleton 0)
  have hBres (L : ℕ) (x y : ℤ → ShellField d) : resample L x y ∈ B L ↔ x ∈ B L := by
    simp only [B, mem_ofPred_eq, resample_resample]
  have hAB (L : ℕ) (hL : 0 < L) : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B L := by
    have hm : MeasurableSet {ω | ω ∈ A ↔ ω ∈ B L} := hA.iff (hBm L)
    have := (measurePreserving_resample M L).map_eq
    change ∀ᵐ ω ∂M.P.toMeasure, _
    rw [← this, ae_map_iff (hres L).aemeasurable hm]
    refine (Measure.ae_prod_iff_ae_ae (hres L hm)).2 ((h L hL).mono fun x hx ↦ ?_)
    rcases hx with hx | hx
    · filter_upwards [hx] with y hy
      rw [hBres]
      exact ⟨fun _ ↦ ae_iff.1 hx, fun _ ↦ hy⟩
    · filter_upwards [hx] with y hy
      rw [hBres]
      refine ⟨fun h' ↦ absurd h' hy, fun hB ↦ ?_⟩
      have hB' : ∀ᵐ y ∂P, resample L x y ∈ A := ae_iff.2 hB
      obtain ⟨z, hz, hz'⟩ := (hx.and hB').exists
      exact absurd hz' hz
  have hBt (L : ℕ) : MeasurableSet[⨆ k : ℤ, ⨆ _ : k ≤ -(L : ℤ), shellAlg k] (B L) := by
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure P
    have hm : @Measurable _ _ (⨆ k : ℤ, ⨆ _ : k ≤ -(L : ℤ), shellAlg k) _ fun x : ℤ → ShellField d ↦
        resample L x y := by
      refine @Measurable.of_eval _ _ _ (⨆ k : ℤ, ⨆ _ : k ≤ -(L : ℤ), shellAlg k) _ _ fun k ↦ ?_
      by_cases hk : -(L : ℤ) < k
      · simp only [resample, hk, ite_true]
        exact measurable_const
      · simp only [resample, hk, ite_false]
        exact (comap_measurable _).mono (le_iSup₂_of_le k (not_lt.1 hk) le_rfl) le_rfl
    have h := hm (hBm L)
    rwa [show (fun x : ℤ → ShellField d ↦ resample L x y) ⁻¹' B L = B L from ext fun x ↦ hBres L x y] at h
  have hTA : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ limsup B atTop := by
    filter_upwards [ae_all_iff.2 fun m : ℕ ↦ hAB (m + 1) m.succ_pos] with ω hω
    rw [← limsup_nat_add B 1, mem_limsup_iff_frequently_mem]
    simp only [← hω, frequently_const]
  have hT : MeasurableSet[limsup (shellAlg (d := d)) atBot] (limsup B atTop) := by
    rw [atBot_basis.limsup_eq_iInf_iSup]
    simp only [MeasurableSpace.measurableSet_iInf]
    intro k _
    rw [← limsup_nat_add B k.natAbs]
    refine @MeasurableSet.measurableSet_limsup _ (⨆ i ∈ Iic k, shellAlg i) _ fun n ↦ ?_
    have hle : (⨆ i : ℤ, ⨆ _ : i ≤ -((n + k.natAbs : ℕ) : ℤ), shellAlg (d := d) i) ≤ ⨆ i ∈ Iic k, shellAlg i :=
      iSup₂_le fun i hi ↦ le_iSup₂_of_le i (show i ≤ k by omega) le_rfl
    exact hle _ (hBt (n + k.natAbs))
  have hind : iIndep (shellAlg (d := d)) P := M.shellPrefix.independent
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atBot (μ := P)
    (fun k ↦ (measurable_pi_apply k).comap_le) hind hT
  rwa [← measure_congr (Filter.eventuallyEqSet_iff.2 hTA)] at h01

end ScalarMultifractal.Constancy
