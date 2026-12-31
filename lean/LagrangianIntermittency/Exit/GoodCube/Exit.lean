module

public import AnomalousScaling.Exports.LagrangianP2
public import AnomalousScaling.Exports.LagrangianP2Exit
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
import LagrangianIntermittency.ABK5.Package.Carrier
import LagrangianIntermittency.Exit.GoodCube.Barrier
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary

/-!
# Exit from a good cube (Lemma 10.3, 07:86–103)

On ABK's event `Q(z + □_l, ε₀)` the mean exit time `w(x) = 𝔼^x_ω[T(z + □_l)]` of the cutoff
diffusion (cutoff `m ≥ l`) is the continuous solution of `-∇·a_m ∇w = 1` with zero boundary
values. ABK26 (5.13) compares it with the solution of `-σ̄_l Δv = 1`, and quadratic barriers for
`v` give `τ_l/(36 d) ≤ w ≤ τ_l/4`. The Laplace transform of the exit time at rate `τ_l⁻¹` is then
at most a number `q < 1` depending on `d` only.

The constants `Creg, CA` of the event `Q` are arbitrary (the accuracy `ε₀` depends on them), so that
they can be those of `liabk5_P45_ingredients`.
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Process.ContinuousPath (discountedStoppingWeight)
open Homogenization MeasureTheory MarkovProcess AnomalousScaling SpontaneousStochasticity Set
open DivergenceFormProcess.Form
open SpontaneousStochasticity.Gridholder (gridholder_cubeSetAt_eq_openCube)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.Exit

variable {d : ℕ}

/-- The mean exit time `x ↦ 𝔼^x_ω[T(z + □_l)]` has a continuous representative `W` which solves
`-∇·a_m ∇W = 1` with zero boundary values on `z + □_l` (07:94). -/
private theorem ljgood_mean_exit (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m l : ℤ) (ω : Cutoff.CutoffSample d) (hω : ω.1 ∈ OmegaReg d γ) (z : Vec d) :
    ∃ (W : Vec d → ℝ) (u : H1Function (cubeSetAt z l)), Continuous W ∧
      W =ᵐ[volume.restrict (cubeSetAt z l)] u.toFun ∧
      IsDirichletSolutionAt (Cutoff.coefficientCutoff M.nu m ω).toCoeffField z l u
        (linearAxisDatum ⟨0, by omega⟩) ∧
      ∀ x ∈ cubeSetAt z l,
        ∫⁻ p, ContinuousPath.exitTime (cubeSetAt z l) p
          ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure = ENNReal.ofReal (W x) := by
  have : NeZero d := ⟨by omega⟩
  have hr : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) l
  let j : OmegaReg d γ := ⟨truncateShells m ω.1, truncateShells_mem_omegaReg m hω⟩
  have hL : IsViscousPathFamily hγ j ⟨M.nu, M.nu_pos⟩
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1) :=
    ((cutoffDiffusion_spec hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1).1 hω).1
  obtain ⟨K, hK, hcoeff⟩ :=
    coeffField_eq_anchoredStream_truncateShells hγ M.nu m (ω := ω.1) hω
  have hcf : (Cutoff.coefficientCutoff M.nu m ω).toCoeffField =
      fun x => (Viscous.viscousAnalyticData hγ j ⟨M.nu, M.nu_pos⟩ hd).a x + K := by
    rw [← liabk5_coeffField_eq]
    exact funext hcoeff
  let f : openCube z (3 ^ l) →ᵇ ℝ := BoundedContinuousFunction.const _ 1
  obtain ⟨-, u, hu, hweak⟩ := Viscous.viscousCubeRep_spec hγ j ⟨M.nu, M.nu_pos⟩ hd z hr 0 le_rfl
    (Viscous.extendCubeDatum (openCube z (3 ^ l)) f) (Viscous.measurable_extendCubeDatum z _ f)
    (Viscous.abs_extendCubeDatum_le_norm z _ f)
  have hload : ∀ᵐ x ∂volume.restrict (openCube z (3 ^ l)),
      Viscous.extendCubeDatum (openCube z (3 ^ l)) f x - 0 * u.toH1Function.toFun x = 1 := by
    filter_upwards [ae_restrict_mem (Viscous.viscousCube_domain z _).isOpen.measurableSet] with x hx
    rw [Viscous.extendCubeDatum_apply, dite_eq_left hx, zero_mul, sub_zero]
    rfl
  have hsol := (Resolvent.killedWeak_add_skew_const hK).2
    (hweak.congr_datum (hload.mono fun x hx => hx.symm))
  rw [← hcf] at hsol
  have hmean := fun x (hx : x ∈ openCube z (3 ^ l)) =>
    Viscous.viscous_mean_exit_eq_cubeRep hd hL z hr hx
  have hfin := fun x (hx : x ∈ openCube z (3 ^ l)) =>
    Viscous.viscous_mean_exit_finite hL z hr hx
  have htransport : ∀ Q : Set (Vec d), openCube z (3 ^ l) = Q → ∃ u' : H10Function Q,
      u'.toH1Function.toFun = u.toH1Function.toFun ∧
        IsScalarForcedWeakSolution (Cutoff.coefficientCutoff M.nu m ω).toCoeffField Q
          (fun _ => 1) u'.toH1Function := by
    rintro Q rfl
    exact ⟨u, rfl, hsol⟩
  have hQ := (gridholder_cubeSetAt_eq_openCube z l).symm
  obtain ⟨u', hu', hsol'⟩ := htransport _ hQ
  refine ⟨_, u'.toH1Function, ContinuousMap.continuous _, by rw [hu', ← hQ]; exact hu.symm,
    ⟨⟨u', fun _ => rfl, fun _ => rfl⟩, (isDivFormWeakSolutionOn_linearAxisDatum_iff _).2
      fun φ => by simpa only [one_mul] using hsol'.2 φ⟩, fun x hx => ?_⟩
  rw [← hQ] at hx ⊢
  have hm := ContinuousPath.measurable_exitTime _
    (Viscous.viscousCube_domain z ((3 : ℝ) ^ l)).isOpen
  rw [hmean x hx, integral_toReal hm.aemeasurable (ae_lt_top hm (hfin x hx).ne),
    ENNReal.ofReal_toReal (hfin x hx).ne]

/-- The comparator `v` of ABK26 (5.5) at the datum `x₁ e₁`, with the barrier bounds
`τ_l/(18 d) ≤ v` on `z + □_{l-1}` and `v ≤ τ_l/8` on `z + □_l` (07:96–98). -/
private theorem ljgood_comparator (hd : 2 ≤ d) (M : ABKModel d) (l : ℤ) (z : Vec d) :
    ∃ (v : H1Function (cubeSetAt z l)) (V : Vec d → ℝ),
      IsDirichletSolutionAt (fun _ => (Annealed.sigmaBar M l : ℝ) • (1 : Mat d)) z l v
        (linearAxisDatum ⟨0, by omega⟩) ∧
      IsCubeRepresentative z l v V ∧
      (∀ x ∈ cubeSetAt z l, V x ≤ diffusiveTime M l / 8) ∧
      ∀ x ∈ openCube z (3 ^ (l - 1)), diffusiveTime M l / (18 * d) ≤ V x := by
  have : NeZero d := ⟨by omega⟩
  have hr : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) l
  obtain ⟨C, -, hcomp⟩ := exists_lipschitzRepresentative_comparator d hd
  obtain ⟨v, V, Ksup, -, hv, -, -, -, -, -, hae, hLip, -, -⟩ := hcomp M l z _ _
    (holderSeminormBoundOn_linearAxisDatum ⟨0, by omega⟩ z l)
  set σ : ℝ := (Annealed.sigmaBar M l : ℝ)
  have hσ : 0 < σ := Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M l
  obtain ⟨⟨v0, hv0, hv0'⟩, heq⟩ := (isDirichletSolutionAt_linearAxisDatum_iff _).1 hv
  have h : ∃ v0 : H10Function (cubeSetAt z l),
      (∀ φ : H10Function (cubeSetAt z l),
        σ * ∫ x in cubeSetAt z l, vecDot (v0.toH1Function.grad x) (φ.toH1Function.grad x) =
          ∫ x in cubeSetAt z l, φ.toH1Function.toFun x) ∧
      V =ᵐ[volume.restrict (cubeSetAt z l)] v0.toH1Function.toFun := by
    refine ⟨v0, fun φ => ?_, hae.symm.trans (Filter.Eventually.of_forall hv0)⟩
    rw [← heq φ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [← hv0', matVecMul, vecDot, Matrix.one_apply, Finset.mul_sum, mul_assoc]
  rw [gridholder_cubeSetAt_eq_openCube] at h
  obtain ⟨v1, hv1, hae1⟩ := h
  obtain ⟨hup, hlow⟩ := ljgood_torsion_bounds z hr v1 hv1 (V := V)
    hLip.continuous.continuousOn hae1
  have hτ : diffusiveTime M l = ((3 : ℝ) ^ l) ^ 2 / σ := by
    rw [diffusiveTime, mul_comm, zpow_mul]
    norm_cast
  refine ⟨v, V, hv, ⟨hae.symm, hLip.continuous.continuousOn⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [gridholder_cubeSetAt_eq_openCube] at hx
    rw [hτ, div_right_comm, le_div_iff₀ hσ, mul_comm]
    exact hup x hx
  · rw [zpow_sub_one₀ (by norm_num), ← div_eq_mul_inv] at hx
    rw [hτ, div_right_comm, div_le_iff₀ hσ, mul_comm (V x)]
    exact hlow x hx

/-- **Lemma 10.3, exit from a good cube** (07:88–103). There is `q < 1` depending on `d` only such
that, for all constants `Creg, CA` of ABK's event `Q`, there are `ε₀ ∈ (0, 1/4]` and `γ₁` (depending
on `d, c*, Creg, CA`) with the following: if `γ ≤ γ₁`, `ω ∈ Ω_♮` lies in `Q(z + □_l, ε₀)` and
`l ≤ m`, then `τ_l/(36 d) ≤ 𝔼^x_ω[T(z + □_l)]` on `z + □̄_{l-1}`, `𝔼^x_ω[T(z + □_l)] ≤ τ_l/4` on
`z + □_l`, and `𝔼^x_ω[exp(-T(z + □_l)/τ_l)] ≤ q` on `z + □̄_{l-1}` (`e.diff.cube`). -/
theorem ljgood_exit_from_good_cube (d : ℕ) (hd : 2 ≤ d) :
    ∃ q : ℝ≥0∞, q < 1 ∧
    ∀ cstar : ℝ, 0 < cstar → ∀ Creg CA : ℝ, 0 < Creg → 0 < CA →
    ∃ ε₀ γ₁ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, M.gamma = γ → Disorder.cstar M = cstar →
    ∀ ω : Cutoff.CutoffSample d, ω.1 ∈ OmegaReg d γ →
    ∀ (m l : ℤ), l ≤ m → ∀ z : Vec d, ω ∈ qEvent M Creg CA l z ε₀ →
      (∀ x ∈ closure (cube z (l - 1)),
        ENNReal.ofReal (diffusiveTime M l / (36 * d)) ≤
          ∫⁻ p, ContinuousPath.exitTime (cube z l) p
            ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure) ∧
      (∀ x ∈ cube z l,
        ∫⁻ p, ContinuousPath.exitTime (cube z l) p
            ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure ≤
          ENNReal.ofReal (diffusiveTime M l / 4)) ∧
      ∀ x ∈ closure (cube z (l - 1)),
        ∫⁻ p, discountedStoppingWeight (diffusiveTime M l)⁻¹
            (ContinuousPath.exitTime (cube z l)) p
            ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure ≤ q := by
  have : NeZero d := ⟨by omega⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨q, hq, hlap⟩ := SpontaneousStochasticity.Goodexit.exit_one_cube_laplace (d := d)
    (1 / 4) (36 * d : ℝ≥0)⁻¹ (inv_pos.2 (mul_pos (by norm_num) (Nat.cast_pos.2 (by omega))))
  refine ⟨q, hq, fun cstar hcstar Creg CA hCreg hCA => ?_⟩
  obtain ⟨gE, Cev, C, c, hgE, hCev, hC, -, hexit⟩ :=
    Algsuperdiff.Section5.Provider.exit_time_homogenization_on_good_cube d hd cstar hcstar
      Creg hCreg
  let b : ℝ := min (1 / 4) (36 * d * C)⁻¹
  have hb : 0 < b := lt_min (by norm_num) (inv_pos.2 (by positivity))
  let k : ℝ := max 1 (Cev / CA)
  have hk : 0 < k := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hε₀b : b / k ≤ b := div_le_self hb.le (le_max_left _ _)
  refine ⟨b / k, min gE (1 / 32), div_pos hb hk, hε₀b.trans (min_le_left _ _),
    lt_min hgE (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγ₁ M hMγ hcs ω hω m l hlm z hQev
  -- the event `Q` at `(CA, b / k)` lies in the one of ABK's exit theorem at `(Cev, b)`
  have hmem : ω ∈ goodCubeEvent M Creg l z b ∩
      largeScaleEvent M l z (Cev⁻¹ * b * (Real.sqrt M.gamma)⁻¹) := by
    refine ⟨goodCubeEvent_mono M l z le_rfl hε₀b hQev.1,
      largeScaleEvent_mono M l z ?_ hQev.2⟩
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
    have h : b / k ≤ b / (Cev / CA) :=
      div_le_div_of_nonneg_left hb.le (div_pos hCev hCA) (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hCA.le)).trans_eq ?_
    field_simp
  obtain ⟨W, u, hWc, hWu, hu, hE⟩ := ljgood_mean_exit hd hγ M m l ω hω z
  obtain ⟨v, V, hv, hVrep, hVup, hVlow⟩ := ljgood_comparator hd M l z
  obtain ⟨-, uRep, huRep, hdiff, -⟩ := hexit M hcs (hMγ ▸ hγ₁.trans (min_le_left _ _)) b
    ⟨hb, min_le_left _ _⟩ l z ⟨0, by omega⟩ ω hmem m hlm u v V hu hv hVrep
  have hrep : EqOn uRep W (cubeSetAt z l) :=
    isCubeRepresentative_eqOn Filter.EventuallyEq.rfl huRep ⟨hWu, hWc.continuousOn⟩
  set τ : ℝ := diffusiveTime M l with hτdef
  have hτ : 0 < τ := div_pos (zpow_pos (by norm_num) _)
    (Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M l)
  have hτ' : exitTimeScale M l = τ := by
    rw [hτdef, diffusiveTime, mul_comm, zpow_mul, exitTimeScale]
    norm_cast
  have herr : C * b * τ ≤ τ / (36 * d) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
      hτ.le).trans_eq ?_
    field_simp
  have hclose (x : Vec d) (hx : x ∈ cubeSetAt z l) : |W x - V x| ≤ τ / (36 * d) := by
    rw [← hrep hx]
    exact (hdiff x hx).trans (hτ' ▸ herr)
  have hcube : cube z l = cubeSetAt z l := rfl
  have hQ := gridholder_cubeSetAt_eq_openCube z l
  have hmid : closure (cube z (l - 1)) = closure (openCube z (3 ^ (l - 1))) := by
    rw [← gridholder_cubeSetAt_eq_openCube]
    rfl
  have hsub : closure (openCube z (3 ^ (l - 1))) ⊆ cubeSetAt z l :=
    hQ ▸ SpontaneousStochasticity.Goodexit.exit_closed_middle_subset z l
  have hWup (x : Vec d) (hx : x ∈ cubeSetAt z l) : W x ≤ τ / 4 := by
    have h1 := (abs_sub_le_iff.1 (hclose x hx)).1
    have h2 : τ / (36 * d) ≤ τ / 8 :=
      div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith)
    linarith only [h1, h2, hVup x hx]
  have hWlow (x : Vec d) (hx : x ∈ closure (openCube z (3 ^ (l - 1)))) : τ / (36 * d) ≤ W x := by
    refine le_on_closure (fun y hy => ?_) continuousOn_const hWc.continuousOn hx
    have h1 := (abs_sub_le_iff.1 (hclose y (hsub (subset_closure hy)))).2
    have h2 : τ / (18 * d) = τ / (36 * d) + τ / (36 * d) := by ring
    linarith only [h1, h2, hVlow y hy]
  have hlow : ∀ x ∈ closure (cube z (l - 1)), ENNReal.ofReal (τ / (36 * d)) ≤
      ∫⁻ p, ContinuousPath.exitTime (cube z l) p
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure := by
    intro x hx
    rw [hmid] at hx
    rw [hcube, hE x (hsub hx)]
    exact ENNReal.ofReal_le_ofReal (hWlow x hx)
  have hup : ∀ x ∈ cube z l, ∫⁻ p, ContinuousPath.exitTime (cube z l) p
      ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure ≤ ENNReal.ofReal (τ / 4) :=
    fun x hx => (hE x hx).trans_le (ENNReal.ofReal_le_ofReal (hWup x hx))
  refine ⟨hlow, hup, fun x hx => ?_⟩
  have hL := ((cutoffDiffusion_spec hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1).1 hω).1
  obtain ⟨K, hK⟩ := hL.1
  have hT : (τ.toNNReal : ℝ) = τ := Real.coe_toNNReal _ hτ.le
  have h1 : (((1 / 4 : ℝ≥0) * τ.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (τ / 4) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, hT]
    congr 1
    push_cast
    ring
  have h2 : (((36 * d : ℝ≥0)⁻¹ * τ.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (τ / (36 * d)) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, hT]
    congr 1
    push_cast
    ring
  have h := hlap _ K hK (cube z l) (hcube ▸ hQ ▸ (Viscous.viscousCube_domain z _).isOpen)
    τ.toNNReal (Real.toNNReal_pos.2 hτ) (fun y hy => h1 ▸ hup y hy) x (h2 ▸ hlow x hx)
  rwa [hT] at h

end LagrangianIntermittency.Exit
