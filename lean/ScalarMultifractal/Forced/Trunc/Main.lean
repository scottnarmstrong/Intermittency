module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Defs.Seminorms
public import LagrangianIntermittency.Frozen.truncateShells_mem_omegaReg
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import ScalarMultifractal.Forced.Resolvent.Local
import ScalarMultifractal.Forced.Trunc.Stability
import SpontaneousStochasticity.Viscous.Data.Series

/-!
# The viscous resolvent with finitely many large shells

`sections/14-forced.tex:19-32`. The estimates of the cutoff fields `a_K` are uniform in the top `K`.
Let `θ^{ν,K}` be the viscous resolvent for the sample without its shells above `K`. On a cube it
solves the equation of the field `a_K`, with the load of `viscousResolvent_local`, and
`θ^{ν,K} → θ^ν` in `H¹(ℝ^d)` as `K → ∞`. So the estimates pass to the viscous resolvent for the
field with all shells. For this step the last two theorems have the averages of the gradient and the
energies on a set.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support AnomalousScaling
  LagrangianIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

variable {d : ℕ}

open scoped Matrix.Norms.Elementwise in
/-- The streams of the samples without the shells above `K` converge locally uniformly to the stream
with all shells. -/
theorem tendsto_anchoredStream_truncateShells {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {ω : ShellSequence d}
    (hω : ω ∈ OmegaReg d γ) :
    TendstoLocallyUniformly
      (fun K : ℤ ↦ anchoredStream hγ ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩)
      (anchoredStream hγ ⟨ω, hω⟩) atTop := by
  have hT : Tendsto Int.toNat atTop atTop := tendsto_atTop_atTop.2 fun n ↦ ⟨n, fun K hK ↦ by omega⟩
  have hs := Viscous.anchoredStream_smooth_tendstoLocallyUniformly hγ ⟨ω, hω⟩
  refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x ↦ ?_
  obtain ⟨t, ht, h⟩ := Metric.tendstoLocallyUniformly_iff.1 hs ε hε x
  refine ⟨t, ht, ?_⟩
  filter_upwards [hT.eventually h, eventually_ge_atTop 0] with K hK hK0 y hy
  have hl (k : ℤ) (hk : k ≤ K) : truncateShells K ω k = ω k := ite_eq_left hk
  have hrough : ∑' m : ℕ, truncateShells K ω (-(m : ℤ)) y = ∑' m : ℕ, ω (-(m : ℤ)) y :=
    tsum_congr fun m ↦ by rw [hl _ (by omega)]
  have hsmooth : ∑' m : ℕ,
    (truncateShells K ω ((m : ℤ) + 1) y - truncateShells K ω ((m : ℤ) + 1) 0) =
      ∑ m ∈ Finset.range K.toNat, (ω ((m : ℤ) + 1) y - ω ((m : ℤ) + 1) 0) := by
    rw [tsum_eq_sum (s := Finset.range K.toNat) fun m hm ↦ ?_]
    · exact Finset.sum_congr rfl fun m hm ↦ by rw [hl _ (by have := Finset.mem_range.1 hm; omega)]
    · have hz : truncateShells K ω ((m : ℤ) + 1) = zeroShell :=
        ite_eq_right (by have := mt Finset.mem_range.2 hm; omega)
      rw [hz]
      exact sub_self _
  change dist (_ + _) ((∑' m : ℕ, truncateShells K ω (-(m : ℤ)) y) +
    ∑' m : ℕ, (truncateShells K ω ((m : ℤ) + 1) y - truncateShells K ω ((m : ℤ) + 1) 0)) < ε
  rw [hrough, hsmooth, dist_add_left]
  exact hK y hy

/-- **Removal of the top shells.** At fixed `ν > 0` the viscous resolvents for the shells up to `K`,
with their gradients, converge in `L²(ℝ^d)` to the viscous resolvent for all shells, as `K → ∞`. -/
theorem tendsto_viscousResolvent_truncateShells (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ) (ν : {v : ℝ // 0 < v}) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hu : isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ ν lam f u)
    (w : ℤ → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hw : ∀ K, isWholeSpaceWeakResolvent hγ
      ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩ ν lam f (w K)) :
    Tendsto w atTop (𝓝 u) :=
  tendsto_viscousResolvent_of_stream hd hγ (tendsto_anchoredStream_truncateShells hγ hω) ν
    hlam f hw hu

/-- On a cube of scale `m` the viscous resolvent for the shells up to `K` solves the equation of the
cutoff field `a_K = ν Id + k_K`, with a load of Hölder-`1/2` seminorm at most `C(d) 3^{m/2} c` if
`|f| ≤ c`, uniformly in `K`. -/
theorem viscousResolvent_truncateShells_local (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ω : ShellSequence d}
      (hω : ω ∈ OmegaReg d γ)
      (ν : {v : ℝ // 0 < v}) {lam c : ℝ}, 0 < lam → 0 ≤ c → ∀ (K : ℤ)
      (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      isWholeSpaceWeakResolvent hγ ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩
        ν lam f u →
      (∀ᵐ x, |f x| ≤ c) → ∀ (y : Vec d) (m : ℤ),
      ∃ (U : H1Function (cube y m)) (F : Vec d → Vec d),
        U.toFun =ᵐ[volume.restrict (cube y m)] u.1 ∧
        U.grad =ᵐ[volume.restrict (cube y m)] (fun x ↦ WithLp.ofLp (u.2 x)) ∧
        MemVectorL2 (cube y m) F ∧
        IsDivFormWeakSolutionOn (coeffField ν.1 K ω) (cube y m) U F ∧
        holderHalfSeminorm (cube y m) F ≤ ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) / 2) * c) := by
  obtain ⟨C, hC, H⟩ := viscousResolvent_local hd
  refine ⟨C, hC, fun {γ} hγ {ω} hω ν {lam c} hlam hc K f u hu hf y m ↦ ?_⟩
  obtain ⟨U, F, hU, hUg, hF, hw, hhol⟩ := H hγ _ ν hlam hc f u hu hf y m
  refine ⟨U, F, hU, hUg, hF, ?_, hhol⟩
  obtain ⟨S, hS, hcoeff⟩ := coeffField_eq_anchoredStream_truncateShells hγ ν.1 K hω
  have hS' : matTranspose (-S) = -(-S) := (Matrix.transpose_neg S).trans (congrArg Neg.neg hS)
  have hQ := cube_isDomain y m
  have : IsFiniteMeasure (volume.restrict (cube y m)) :=
    isFiniteMeasure_restrict.2 hQ.2.1.measure_lt_top.ne
  have hell := (coeffField_isUniformlyElliptic ν.2 K ω hQ.2.1).add_constant_skew hS'
  have he (x : Vec d) : coeffField ν.1 K ω x + -S = ν.1 • (1 : Mat d) +
      anchoredStream hγ ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩ x := by
    rw [show coeffField ν.1 K ω x = _ from hcoeff x, add_neg_cancel_right]
  simp only [he] at hell
  have h := FirstOrder.isDivFormWeakSolutionOn_sub_const_skew (compare_cube_domain y m).1
    hell hS' hw
  simp only [← he, sub_neg_eq_add, neg_add_cancel_right] at h
  exact h

/-- Averages over a set of finite measure of the gradients converge if the gradients converge in
`L²(ℝ^d)`. -/
theorem tendsto_volumeAverageVec_of_tendsto_L2 {ι : Type*} {l : Filter ι}
    {v : ι → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    {v₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))} (hv : Tendsto v l (𝓝 v₀))
    {Q : Set (Vec d)} (hQm : MeasurableSet Q) (hQ : volume Q ≠ ⊤) :
    Tendsto (fun i ↦ volumeAverageVec Q fun x ↦ WithLp.ofLp (v i x)) l
      (𝓝 (volumeAverageVec Q fun x ↦ WithLp.ofLp (v₀ x))) := by
  refine tendsto_pi_nhds.2 fun i ↦ Tendsto.const_mul _ ?_
  have he (y : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
      inner ℝ (indicatorConstLp 2 hQm hQ (EuclideanSpace.single i (1 : ℝ))) y =
        ∫ x in Q, y x i := by
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    exact integral_congr_ae (.of_forall fun x ↦
      (EuclideanSpace.inner_single_left i (1 : ℝ) (y x)).trans (by rw [map_one, one_mul]))
  simp only [← he]
  exact tendsto_const_nhds.inner hv

/-- Energies on a set converge if the gradients converge in `L²(ℝ^d)`. -/
theorem tendsto_setIntegral_norm_sq_of_tendsto_L2 {ι : Type*} {l : Filter ι}
    {v : ι → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    {v₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))} (hv : Tendsto v l (𝓝 v₀))
    (Q : Set (Vec d)) :
    Tendsto (fun i ↦ ∫ x in Q, ‖v i x‖ ^ 2) l (𝓝 (∫ x in Q, ‖v₀ x‖ ^ 2)) := by
  have he (y : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
      ∫ x in Q, ‖y x‖ ^ 2 = ‖LpToLpRestrictCLM (Vec d)
        (EuclideanSpace ℝ (Fin d)) ℝ volume 2 Q y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((LpToLpRestrictCLM_coeFn ℝ Q y).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, real_inner_self_eq_norm_sq]
  simp only [he]
  exact ((((LpToLpRestrictCLM _ _ ℝ _ _ Q).continuous.tendsto _).comp hv).norm).pow 2

end ScalarMultifractal.Forced
