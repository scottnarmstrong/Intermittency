module

public import AZCondensed.Defs.Interface.ObservationAverage
public import AZCondensed.Frozen.Defs.IsNormalizedPair
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.Slopes.SecondRemainder.PairAlgebra
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Grid.Partition
import Homogenization.Sobolev.Foundations.H1Graph

/-! Continuity of the normalization and convergence of the two finite readouts. -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise Topology RealInnerProductSpace

namespace AZCondensed.Maximal

variable {d : ℕ} {U : Set (Vec d)}

theorem tendsto_oscillationScaled_of_toScalarL2
    {ι : Type*} {l : Filter ι} [IsFiniteMeasure (volumeMeasureOn U)]
    (j : ℤ) {u : H1Function U} {v : ι → H1Function U}
    (h : Tendsto (fun k ↦ (v k).toScalarL2) l (𝓝 u.toScalarL2)) :
    Tendsto (fun k ↦ oscillationScaled j U (v k).toFun) l
      (𝓝 (oscillationScaled j U u.toFun)) := by
  have he (f : H1Function U) :
      oscillationScaled j U f.toFun =
        (3 : ℝ) ^ (-j) * Real.sqrt (volume U).toReal⁻¹ * ‖f.subAverage.toScalarL2‖ := by
    have hc : ∫ x in U, (f x - volumeAverage U f.toFun) ^ 2 =
        ‖f.subAverage.toScalarL2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [f.subAverage.coeFn_toScalarL2] with x hx
      rw [hx]
      change (f x - volumeAverage U f.toFun) ^ 2 = ⟪f.subAverage x, f.subAverage x⟫
      rw [RCLike.inner_apply, H1Function.subAverage_apply]
      simp only [pow_two, starRingEnd_apply, star_trivial]
      rfl
    unfold oscillationScaled normalizedL2On volumeAverage
    rw [show (∫ x in U, (f.toFun x - (volume U).toReal⁻¹ * ∫ z in U, f.toFun z) ^ 2) =
      ‖f.subAverage.toScalarL2‖ ^ 2 from hc, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _), mul_assoc]
  simp only [he]
  exact (H1Function.tendsto_toScalarL2_subAverage_of_tendsto_toScalarL2 h).norm.const_mul _

private theorem cell_readout_eq_inner [IsFiniteMeasure (volumeMeasureOn U)]
    {S : Set (Vec d)} (hS : MeasurableSet S) (hSU : S ⊆ U) (e' : Vec d) (u : H1Function U) :
    vecDot e' (volumeAverageVec S u.grad) =
      (volume S).toReal⁻¹ *
        ⟪(indicatorConstLp 2 hS (measure_ne_top (volumeMeasureOn U) S) (HilbertVec.ofVec e') :
          HilbertVectorL2 U), u.gradToHilbertVectorL2⟫ := by
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ, Measure.restrict_restrict hS,
    Set.inter_eq_left.2 hSU]
  have hm := Measure.restrict_mono hSU (le_refl (volume : Measure (Vec d)))
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_of_le _ hm
  have hg (i : Fin d) : Integrable (fun x ↦ e' i * u.grad x i) (volume.restrict S) :=
    (((u.grad_memL2 i).mono_measure hm).integrable (by norm_num)).const_mul _
  calc
    _ = (volume S).toReal⁻¹ * ∑ i, ∫ x in S, e' i * u.grad x i := by
      unfold vecDot volumeAverageVec volumeAverage
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul]; ring
    _ = _ := ?_
  rw [← integral_finsetSum _ (fun i _ ↦ hg i)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU u.coeFn_gradToHilbertVectorL2] with x hx
  rw [show u.gradToHilbertVectorL2 x = _ from hx, HilbertVec.inner_def, HilbertVec.toVec_ofVec,
    HilbertVec.toVec_ofVec]
  rfl

/-- The selected finite spatial readout converges under strong gradient convergence
and pointwise convergence of the interior representatives. -/
theorem tendsto_observationAverage {ι : Type*} {l : Filter ι}
    {n j : ℤ} (hj : n + 2 ≤ j) {y e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n) {p : ℝ} (hp : 0 ≤ p)
    {u : H1Function (cube y j)} {v : ι → H1Function (cube y j)}
    {f : Vec d → ℝ} {F : ι → Vec d → ℝ}
    (hval : ∀ x ∈ cube y j, Tendsto (fun k ↦ F k x) l (𝓝 (f x)))
    (hgrad : Tendsto (fun k ↦ (v k).gradToHilbertVectorL2) l (𝓝 u.gradToHilbertVectorL2)) :
    Tendsto (fun k ↦ observationAverage n e' obs p y j (F k) (v k).grad) l
      (𝓝 (observationAverage n e' obs p y j f u.grad)) := by
  classical
  let : IsFiniteMeasure (volumeMeasureOn (cube y j)) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain y j).2.1.measure_lt_top.ne
  have hfin : (cellIndex d n (j - 2)).Finite := Set.finite_of_ncard_ne_zero (by
    rw [Prelim.ncard_cellIndex (by omega : n ≤ j - 2)]
    positivity)
  simp only [observationAverage, latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (tendsto_finsetSum _ fun b hb ↦ ?_).div_const _
  let x := y + (3 : ℝ) ^ n • fun i ↦ (b i : ℝ)
  have hx : x ∈ cube y (j - 2) := Set.mem_vadd_set.2 ⟨_, hfin.mem_toFinset.1 hb, rfl⟩
  have ht : Tendsto (fun k ↦ observationValue n e' obs x (F k) (v k).grad) l
      (𝓝 (observationValue n e' obs x f u.grad)) := by
    have hsub := Slopes.observation_cube_subset hj hx
    cases obs with
    | none =>
      have hsub' : cube x n ⊆ cube x (n + 1) := by
        rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hs := (Model.cube_isDomain x n).1.measurableSet
      simp only [observationValue]
      have hh (w : H1Function (cube y j)) := cell_readout_eq_inner hs (hsub'.trans hsub) e' w
      let e : HilbertVectorL2 (cube y j) :=
        indicatorConstLp 2 hs (measure_ne_top (volumeMeasureOn (cube y j)) (cube x n)) (HilbertVec.ofVec e')
      have h := (tendsto_const_nhds (x := e)).inner (𝕜 := ℝ) hgrad
      have h' := h.const_mul (volume (cube x n)).toReal⁻¹
      change Tendsto (fun k ↦ (volume (cube x n)).toReal⁻¹ * ⟪e, (v k).gradToHilbertVectorL2⟫)
        l (𝓝 ((volume (cube x n)).toReal⁻¹ * ⟪e, u.gradToHilbertVectorL2⟫)) at h'
      have ht' := h'.congr (fun k ↦ (hh (v k)).symm)
      exact (hh u).symm ▸ ht'
    | some rv =>
      obtain ⟨hx₁, hx₂⟩ := Slopes.observation_offset_mem (y := x) he' rv
      exact ((hval _ (hsub hx₂)).sub (hval _ (hsub hx₁))).div_const _
  exact ht.abs.rpow_const (Or.inr hp)

end AZCondensed.Maximal
