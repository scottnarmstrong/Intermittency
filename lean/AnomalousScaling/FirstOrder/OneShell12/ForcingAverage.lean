module

public import AnomalousScaling.FirstOrder.OneShell12.CellSum
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.MeasureTheory.Integral.Prod

/-! # Averages of the partition forcing

Decomposition into cell integrals and application of the conditional concentration estimate
in AZ 13:306–308.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem integral_partitionForcing_eq_sum {xV : Vec d} {mV : ℤ} {B : Set (Vec d)}
    (hB : MeasurableSet B) (hBV : B ⊆ cube xV mV) {φ : Vec d → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (cube xV mV))) (j : ShellField d)
    (k : ℤ) (i : Fin d) {s : Finset (Fin d → ℤ)}
    (hs : ∀ y, (partitionSupport k y ∩ B).Nonempty → y ∈ s) :
    (∫ x in B, partitionForcing j k xV mV φ x i) =
      ∑ y ∈ s, ∫ x in B ∩ cube (latticePt k y) (k + 1),
        (φ x - volumeAverage (cube (latticePt k y) (k + 1) ∩ cube xV mV) φ) *
          partitionShell j k y x i := by
  let c (y : Fin d → ℤ) := volumeAverage (cube (latticePt k y) (k + 1) ∩ cube xV mV) φ
  let F (y : Fin d → ℤ) (x : Vec d) := (φ x - c y) * partitionShell j k y x i
  have hb : Bornology.IsBounded B := (cube_isDomain xV mV).2.1.subset hBV
  have hμ : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hFi (y : Fin d → ℤ) : IntegrableOn (F y) B := by
    have hcont : Continuous fun x ↦ partitionShell j k y x i :=
      (continuous_apply i).comp (chain_contDiff_partitionShell j k y).continuous
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    have hpart : MemLp (fun x ↦ partitionShell j k y x i) ⊤ (volume.restrict B) :=
      MemLp.of_bound hcont.aestronglyMeasurable C
        ((ae_restrict_mem hB).mono fun x hx ↦ hC x (subset_closure hx))
    have hsub := (hφ.mono_measure (Measure.restrict_mono hBV le_rfl)).sub (memLp_const (c y))
    exact (hsub.fun_mul (p := 2) (q := ⊤) (r := 2) hpart).integrable one_le_two
  have he : (fun x ↦ partitionForcing j k xV mV φ x i) =ᵐ[volume.restrict B]
      fun x ↦ ∑ y ∈ s, F y x := by
    filter_upwards [ae_restrict_mem hB] with x hx
    have hh := congrFun (chain_tsum_eq_sum j hs hx (fun y ↦ φ x - c y)) i
    simpa only [partitionForcing, c, F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh
  rw [integral_congr_ae he, integral_finsetSum s (fun y _ ↦ hFi y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let Q := cube (latticePt k y) (k + 1)
  have hQ : MeasurableSet Q := measurableSet_cube _ _
  rw [Set.inter_comm, ← Measure.restrict_restrict hQ]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hzero := partitionShell_eq_zero j (fun hs ↦ hx (partitionSupport_subset_cube k y hs))
  simp only [hzero, Pi.zero_apply, mul_zero]

/-- The conditional sub-Gaussian bound on the integral of the partition forcing over a
measurable subregion of the solution cube. The mass in each cell uses the cell constant of
the solution cube, as in AZ 13:306. -/
theorem exists_condPsi2Le_partitionForcing_integral (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}, G ≤ mΩ →
      ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) {K : Ω → ShellField d}, Measurable[mΩ] K →
        @Indep Ω G (MeasurableSpace.comap K inferInstance) mΩ μ →
        @Measure.map Ω (ShellField d) mΩ _ K μ =
          M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) →
        ∀ (xV : Vec d) (mV : ℤ) (i : Fin d) {B : Set (Vec d)},
          MeasurableSet B → B ⊆ cube xV mV →
          ∀ {φ : Ω × Vec d → ℝ}, Measurable[G.prod inferInstance] φ →
          (∀ ω, MemLp (fun x ↦ φ (ω, x)) 2 (volume.restrict (cube xV mV))) →
          ∃ s : Finset (Fin d → ℤ),
            (∀ y, y ∈ s ↔ (partitionSupport k y ∩ B).Nonempty) ∧
            @CondPsi2Le Ω ℝ _
              (fun ω ↦ ∫ x in B, partitionForcing (K ω) k xV mV (fun p ↦ φ (ω, p)) x i)
              (fun ω ↦ C * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ)) * √(∑ y ∈ s,
                (∫ x in B ∩ cube (latticePt k y) (k + 1),
                  |φ (ω, x) - volumeAverage
                    (cube (latticePt k y) (k + 1) ∩ cube xV mV) (fun p ↦ φ (ω, p))|) ^ 2))
              G mΩ μ := by
  obtain ⟨C, hC, HC⟩ := exists_condPsi2Le_partition_sum d
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ μ _ G hG M γ cstar hM k K hK hind hlaw xV mV i B hB hBV φ hφ hφL
  obtain ⟨s, hs⟩ := chain_exists_index k ((cube_isDomain xV mV).2.1.subset hBV)
  let Q (y : Fin d → ℤ) := cube (latticePt k y) (k + 1)
  let A (y : Fin d → ℤ) := B ∩ Q y
  let c (y : Fin d → ℤ) (ω : Ω) := volumeAverage (Q y ∩ cube xV mV) (fun x ↦ φ (ω, x))
  let F (y : Fin d → ℤ) (p : Ω × Vec d) := φ p - c y p.1
  have hc (y : Fin d → ℤ) : Measurable[G] (c y) := by
    let : MeasurableSpace Ω := G
    have h := hφ.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Q y ∩ cube xV mV))
    exact h.measurable.const_mul _
  have hF (y : Fin d → ℤ) : Measurable[G.prod inferInstance] (F y) :=
    hφ.sub ((hc y).comp measurable_fst)
  have hFi (ω : Ω) (y : Fin d → ℤ) : IntegrableOn (fun x ↦ F y (ω, x)) (A y) := by
    have hAV : A y ⊆ cube xV mV := Set.inter_subset_left.trans hBV
    have hfin : IsFiniteMeasure (volume.restrict (A y)) := isFiniteMeasure_restrict.2
      ((cube_isDomain xV mV).2.1.subset hAV).measure_lt_top.ne
    exact ((hφL ω).mono_measure (Measure.restrict_mono hAV le_rfl)).integrable one_le_two
      |>.sub (integrable_const (c y ω))
  refine ⟨s, hs, ?_⟩
  have h := @HC Ω mΩ μ _ G hG M γ cstar hM k K hK hind hlaw i s A F
    (fun y _ ↦ hB.inter (measurableSet_cube _ _)) (fun _ _ ↦ Set.inter_subset_right)
    (fun y _ ↦ hF y) (fun ω y _ ↦ hFi ω y)
  have he : (fun ω ↦ ∫ x in B, partitionForcing (K ω) k xV mV (fun p ↦ φ (ω, p)) x i) =
      fun ω ↦ ∑ y ∈ s, ∫ x in A y, F y (ω, x) * partitionShell (K ω) k y x i :=
    funext fun ω ↦ integral_partitionForcing_eq_sum hB hBV (hφL ω) (K ω) k i (fun y ↦ (hs y).2)
  rw [he]
  exact h

end AnomalousScaling.FirstOrder
