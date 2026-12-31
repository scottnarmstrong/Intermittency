module

public import AnomalousScaling.TwoLevel.B12.LocalizedPairing
public import AnomalousScaling.Prelim.Shell.Concentration
import AnomalousScaling.TwoLevel.Dipole.Representer
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional concentration over spatial cells

Apply the lattice coloring estimate to the localized pairings of one
shell. Each pairing depends only on the upper data and the restriction
of that shell to the corresponding enlarged cell.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SubGaussian
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem measurable_local_shell_pairing (k : ℤ)
    (G : MeasurableSpace (ℤ → ShellField d))
    {A V : Set (Vec d)} (hA : A ⊆ V) (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    {g : Vec d → Vec d} (hg : Measurable g)
    {F : (ℤ → ShellField d) × Vec d → Vec d} (hF : Measurable[G.prod inferInstance] F) :
    let J := MeasurableSpace.comap (fun (ω : ℤ → ShellField d) (x : V) ↦ ω k x) inferInstance
    Measurable[G ⊔ J] (fun ω ↦ ∫ x in A, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) := by
  intro J
  let Ω := ℤ → ShellField d
  let R (ω : Ω) (x : V) := ω k x
  have hR : Measurable[J] R := Measurable.of_comap_le le_rfl
  have hentry (i l : Fin d) : Measurable[(inferInstance : MeasurableSpace A).prod J]
      (fun p : A × Ω ↦ p.2 k p.1 i l) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := fun (x : A) (ω : Ω) ↦ ω k x i l)
      (fun ω ↦ ?_) fun x ↦ ?_
    · exact (continuous_apply l).comp
        ((continuous_apply i).comp ((ω k).contDiff_two.continuous.comp continuous_subtype_val))
    · exact (measurable_pi_apply l).comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply (⟨x.1, hA x.2⟩ : V)).comp hR))
  let : MeasurableSpace Ω := G ⊔ J
  have hf : Measurable fun p : Ω × A ↦ F (p.1, p.2) :=
    hF.comp (((measurable_id'' le_sup_left).comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))
  have hj (i l : Fin d) : Measurable fun p : Ω × A ↦ p.1 k p.2 i l := by
    have hm : @Measurable Ω Ω (G ⊔ J) J id := measurable_id'' le_sup_right
    have hh := (hentry i l).comp (measurable_snd.prodMk (hm.comp measurable_fst))
    exact hh
  have hm : Measurable fun p : Ω × A ↦ vecDot (g p.2) (matVecMul (p.1 k p.2) (F (p.1, p.2))) := by
    refine Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).comp
      (hg.comp (measurable_subtype_coe.comp measurable_snd))).mul ?_
    exact Finset.measurable_fun_sum _ fun l _ ↦ (hj i l).mul ((measurable_pi_apply l).comp hf)
  let ν : Measure A := Measure.comap Subtype.val volume
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have he := map_comap_subtype_coe (μ := volume) hAm
    rw [show ν Set.univ = (Measure.map Subtype.val ν) Set.univ from
        (Measure.map_apply measurable_subtype_coe MeasurableSet.univ).symm, he,
      Measure.restrict_apply_univ]
    exact hAb.measure_lt_top
  have he (ω : Ω) :
      ∫ x in A, vecDot (g x) (matVecMul (ω k x) (F (ω, x))) =
        ∫ x : A, vecDot (g x) (matVecMul (ω k x) (F (ω, x))) ∂ν :=
    (integral_subtype_comap hAm _).symm
  simp_rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem condCentred_smul_euclideanSingle {Ω : Type*} {m Ωm : MeasurableSpace Ω}
    {μ : @Measure Ω Ωm} {X : Ω → ℝ} (hX : CondCentred X m μ) (r : Fin d) :
    CondCentred (fun ω ↦ X ω • EuclideanSpace.single r (1 : ℝ)) m μ := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single r 1
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) r
  let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  intro S hS hi
  have he (ω : Ω) : P (X ω • e) = X ω := by simp [P, e]
  have hXi : IntegrableOn X S μ := (P.integrable_comp hi).congr (.of_forall he)
  change ∫ ω in S, T (X ω) ∂μ = 0
  rw [T.integral_comp_comm hXi, hX _ hS hXi, map_zero]

/-- Shell-scale cell integrals have a conditional sub-Gaussian norm bounded by the square sum
of their weighted (L^1) masses. -/
theorem exists_condPsi2Le_twoLevel_shellCellSum (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (G : MeasurableSpace (ℤ → ShellField d)), G ≤ MeasurableSpace.pi →
      Indep (_mΩ := MeasurableSpace.pi) G
        (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
        (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) →
      ∀ (s : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Set (Vec d)),
        (∀ z ∈ s, MeasurableSet (A z)) →
        (∀ z ∈ s, A z ⊆ cube ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) →
        ∀ (g : Vec d → Vec d), Measurable g →
        ∀ (F : (ℤ → ShellField d) × Vec d → Vec d), Measurable[G.prod inferInstance] F →
        (∀ ω z, z ∈ s → IntegrableOn (fun x ↦ vecNorm (g x) * vecNorm (F (ω, x))) (A z)) →
        CondPsi2Le (mΩ := MeasurableSpace.pi)
          (fun ω ↦ ∑ z ∈ s, ∫ x in A z, vecDot (g x) (matVecMul (ω k x) (F (ω, x))))
          (fun ω ↦ C * (3 : ℝ) ^ (γ * k) * √(∑ z ∈ s,
            (∫ x in A z, vecNorm (g x) * vecNorm (F (ω, x))) ^ 2))
          G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
  obtain ⟨C, hC, h⟩ := Prelim.Shell.exists_condPsi2Le_latticeShellSum d
  refine ⟨2 * C, by positivity, ?_⟩
  intro M γ cstar hM k G hG hind s A hAm hA g hg F hF hi
  let Ω := ℤ → ShellField d
  let r : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single r 1
  let y (z : Fin d → ℤ) : Vec d := (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)
  let V (z : Fin d → ℤ) := cube (y z) (k + 1)
  let X (z : Fin d → ℤ) (ω : Ω) :=
    ∫ x in A z, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))
  let Y (z : Fin d → ℤ) (ω : Ω) := X z ω • e
  let a (z : Fin d → ℤ) (ω : Ω) := 2 * (3 : ℝ) ^ (M.gamma * k) *
    ∫ x in A z, vecNorm (g x) * vecNorm (F (ω, x))
  have he : ‖e‖ = 1 := by simp [e]
  have hY (z : Fin d → ℤ) (hz : z ∈ s) :
      Measurable[G ⊔ MeasurableSpace.comap (fun (ω : Ω) (x : V z) ↦ ω k x) inferInstance] (Y z) := by
    have hsub : cube (y z) k ⊆ V z := by
      rw [show cube (y z) k = Metric.ball (y z) ((3 : ℝ) ^ k / 2) from azDipole_cube_eq_ball _ _,
        show V z = Metric.ball (y z) ((3 : ℝ) ^ (k + 1) / 2) from azDipole_cube_eq_ball _ _]
      exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
    have hm := measurable_local_shell_pairing k G ((hA z hz).trans hsub) (hAm z hz)
      ((cube_isDomain (y z) k).2.1.subset (hA z hz)) hg hF
    exact hm.smul_const e
  let μ : @Measure Ω MeasurableSpace.pi := @ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P
  have h0 (z : Fin d → ℤ) (_hz : z ∈ s) : CondCentred (mΩ := MeasurableSpace.pi) (Y z) G μ :=
    condCentred_smul_euclideanSingle (condCentred_twoLevel_shell_pairing M k G hG hind hg hF) r
  have ha (z : Fin d → ℤ) (hz : z ∈ s) : CondPsi2Le (mΩ := MeasurableSpace.pi) (Y z) (a z) G μ := by
    have hh := condPsi2Le_twoLevel_local_shell_pairing M k (y z) G hG hind
      (hA z hz) (hAm z hz) hg hF (fun ω ↦ hi ω z hz)
    refine hh.mono (.of_forall fun ω ↦ ?_) hh.1 (.of_forall fun _ ↦ le_rfl)
    rw [show Y z ω = X z ω • e from rfl, norm_smul, he, mul_one]
  have hsum := h M γ cstar hM k G hG hind s Y a hY h0 ha
  have hsum' : CondPsi2Le (mΩ := MeasurableSpace.pi) (fun ω ↦ ∑ z ∈ s, X z ω)
      (fun ω ↦ C * √(∑ z ∈ s, a z ω ^ 2)) G μ := by
    refine hsum.mono (.of_forall fun ω ↦ ?_) hsum.1 (.of_forall fun _ ↦ le_rfl)
    rw [show (∑ z ∈ s, Y z ω) = (∑ z ∈ s, X z ω) • e
      from Finset.sum_smul.symm, norm_smul, he, mul_one]
  convert hsum' using 1
  funext ω
  have hc : 0 ≤ 2 * (3 : ℝ) ^ (M.gamma * k) := by positivity
  dsimp only [a]
  simp_rw [mul_pow (2 * (3 : ℝ) ^ (M.gamma * k)), ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc, hM.1]
  ring

end AnomalousScaling.TwoLevel
