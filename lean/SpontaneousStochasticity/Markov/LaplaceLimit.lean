module

public import SpontaneousStochasticity.Markov.DualityCube
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.TietzeExtension

/-! # Exhaustion of the adjoint cube limits and the selected one-gap tests -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory Pairing Pathtest Resolvent Set
open Interfaces.Closed Interfaces.Lpselect
open scoped BoundedContinuousFunction NNReal Topology

private theorem markov_eventually_in_cubes {d : ℕ} {S : Set (Vec d)} (hS : IsCompact S) :
    ∀ᶠ n : ℕ in atTop, S ⊆ triadicCube d n.succPNat := by
  obtain ⟨B, hB⟩ := hS.isBounded.exists_norm_le
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  have hn := (tendsto_atTop_atTop_of_monotone (f := Nat.succ) (fun _ _ h => Nat.succ_le_succ h)
    fun b => ⟨b, Nat.le_succ b⟩)
  filter_upwards [(hp.comp hn).eventually_gt_atTop (2 * B)] with n hlarge
  intro x hx
  change x ∈ openCube 0 ((3 : ℝ) ^ n.succ)
  rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right]
  change 2 * B < (3 : ℝ) ^ n.succ at hlarge
  exact (hB x hx).trans_lt (by linarith only [hlarge])

private theorem markov_closed_load_ae {d : ℕ} (f : Vec d →ᵇ ℝ) (M : ℕ+) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ M.val)
    (Closed.closedCubeContinuousLoad 0 (3 ^ M.val)
      (f.toContinuousMap.restrict (closure Q))).1 =ᵐ[volume.restrict Q] (f : Vec d → ℝ) := by
  intro Q
  filter_upwards [Closed.closedCubeContinuousLoad_ae 0 (3 ^ M.val)
    (f.toContinuousMap.restrict (closure Q)),
    ae_restrict_mem (μ := volume) (triadicCube d M).isOpen.measurableSet] with x hx hxQ
  rw [hx, pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
  rfl

private theorem markov_centered_limit_existsUnique {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {cc : Set (ShellSequence d)} (hcc : isClosedCubeEvent hd hg P cc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ cc) (M : ℕ+) (lam : Ioi (0 : ℝ))
    (a : C(closure (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)), ℝ)) :
    ∃! u, isClosedCubeIterateLimit hd hg j false (0 : Vec d)
      (r := (3 : ℝ) ^ M.val) (pow_pos zero_lt_three M.val) lam
      (Closed.closedCubeContinuousLoad 0 (3 ^ M.val) a) [] u := by
  have he := hcc.2.2.2 j hj ((M : ℕ) : ℤ) (fun _ => 0) 0
  have hz : (fun _ : Fin d => (3 : ℝ) ^ (((M : ℕ) : ℤ) - 2) * ((0 : ℤ) : ℝ)) = 0 := by
    funext i
    simp only [Int.cast_zero, mul_zero, Pi.zero_apply]
  dsimp only at he
  rw [hz] at he
  simp only [zpow_natCast] at he
  obtain ⟨u, hu, huniq⟩ := he lam Fin.elim0 (Closed.closedCubeContinuousLoad 0 (3 ^ M.val) a)
    Fin.elim0 ⟨a, Closed.closedCubeContinuousLoad_ae 0 (3 ^ M.val) a⟩
    (fun i => nomatch i) false
  rw [List.ofFn_zero] at hu huniq
  exact ⟨u, hu, huniq⟩

private theorem markov_cube_extension_measurable {d : ℕ} {Q : Set (Vec d)}
    (u : C(closure Q, ℝ)) : Measurable (pairingClosedMapExtension u) := by
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq (s := closure Q) isClosed_closure u
  have he : pairingClosedMapExtension u = (closure Q).indicator v := by
    classical
    funext x
    by_cases hx : x ∈ closure Q
    · rw [pairingClosedMapExtension, dite_eq_left hx, indicator_of_mem hx]
      exact (DFunLike.congr_fun hv ⟨x, hx⟩).symm
    · rw [pairingClosedMapExtension, dite_eq_right hx, indicator_of_notMem hx]
  rw [he]
  exact v.continuous.measurable.indicator isClosed_closure.measurableSet

private theorem markov_centered_limit_pointwise {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) (hId : selectedTestIdentification hd hg j L)
    (lam : Ioi (0 : ℝ)) (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f)
    (load : ∀ M : ℕ+, KilledBoundedLoad (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)))
    (hload : ∀ M : ℕ+, (load M).1 =ᵐ[volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ M.val))] (f : Vec d → ℝ))
    (u : ∀ M : ℕ+, C(closure (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)), ℝ))
    (hu : ∀ M : ℕ+, isClosedCubeIterateLimit hd hg j false (0 : Vec d)
      (r := (3 : ℝ) ^ M.val) (pow_pos zero_lt_three M.val)
      lam (load M) [] (u M))
    (x : Vec d) :
    Tendsto (fun n : ℕ => pairingClosedMapExtension (U := openCube (0 : Vec d) ((3 : ℝ) ^ n.succPNat.val)) (u n.succPNat) x) atTop
      (𝓝 (∫ w, pathTest (fun _ : Fin 1 => lam.1) (fun _ => f) w ∂(L x).toMeasure)) := by
  let I := {M : ℕ+ | x ∈ triadicCube d M ∧
    ∀ _i : Fin ((1 : ℕ+).val), tsupport (f : Vec d → ℝ) ⊆ triadicCube d M}
  obtain ⟨v, hv, hlim⟩ := hId 1 (fun _ => lam) (fun _ => f) (fun _ => hf) x
  have hcov : ∀ᶠ n : ℕ in atTop, n.succPNat ∈ I := by
    filter_upwards [markov_eventually_in_cubes (isCompact_singleton (x := x)),
      markov_eventually_in_cubes hf] with n hx hn
    exact ⟨hx (mem_singleton x), fun _ => hn⟩
  have hcofinal : Tendsto Nat.succPNat atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.succ_le_succ h)
      (fun a => ⟨a.val, Nat.le_succ a.val⟩)
  have he (M : I) : v M = u M.1 := by
    obtain ⟨data, hdata, hprofile⟩ := hv M
    have hprofile' : isClosedCubeIterateLimit hd hg j false (0 : Vec d)
        (r := (3 : ℝ) ^ M.1.val) (pow_pos zero_lt_three M.1.val) lam (data 0) [] (v M) := by
      let tail : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube (0 : Vec d) ((3 : ℝ) ^ M.1.val))) :=
        (List.ofFn (fun i : Fin ((1 : ℕ+).val) => (lam, data i))).tail
      change isClosedCubeIterateLimit hd hg j false (0 : Vec d)
        (r := (3 : ℝ) ^ M.1.val) (pow_pos zero_lt_three M.1.val) lam (data 0) tail (v M) at hprofile
      have ht : tail = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [show tail = _ from rfl, List.length_tail, List.length_ofFn]
        rfl
      rw [ht] at hprofile
      exact hprofile
    exact markov_cubeLimit_unique hd hg j 0 (pow_pos zero_lt_three M.1.val) lam _ _
      ((hdata 0).trans (hload M.1).symm) _ _ hprofile' (hu M.1)
  apply tendsto_def.mpr
  intro S hS
  obtain ⟨J, hJ, hsub⟩ := mem_comap.mp (tendsto_def.mp hlim S hS)
  filter_upwards [hcov, hcofinal hJ] with n hn hnJ
  let M : I := ⟨n.succPNat, hn⟩
  have hSM := hsub (show M ∈ Subtype.val ⁻¹' J from hnJ)
  change v M ⟨x, subset_closure M.2.1⟩ ∈ S at hSM
  rw [he M] at hSM
  have hx : x ∈ closure (openCube (0 : Vec d) ((3 : ℝ) ^ n.succPNat.val)) :=
    subset_closure M.2.1
  change pairingClosedMapExtension (U := openCube (0 : Vec d) ((3 : ℝ) ^ n.succPNat.val))
    (u n.succPNat) x ∈ S
  rw [pairingClosedMapExtension, dite_eq_left hx]
  exact hSM

private theorem markov_centered_limit_integral {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) (hId : selectedTestIdentification hd hg j L)
    (lam : Ioi (0 : ℝ)) (f g : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) (hg₀ : HasCompactSupport g)
    (load : ∀ M : ℕ+, KilledBoundedLoad (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)))
    (hload : ∀ M : ℕ+, (load M).1 =ᵐ[volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ M.val))] (f : Vec d → ℝ))
    (u : ∀ M : ℕ+, C(closure (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)), ℝ))
    (hu : ∀ M : ℕ+, isClosedCubeIterateLimit hd hg j false (0 : Vec d)
      (r := (3 : ℝ) ^ M.val) (pow_pos zero_lt_three M.val)
      lam (load M) [] (u M)) :
    Tendsto (fun n : ℕ => ∫ x, g x * pairingClosedMapExtension (U := openCube (0 : Vec d) ((3 : ℝ) ^ n.succPNat.val)) (u n.succPNat) x)
      atTop (𝓝 (∫ x, g x * (∫ w, pathTest (fun _ : Fin 1 => lam.1)
        (fun _ => f) w ∂(L x).toMeasure))) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ((lam : ℝ)⁻¹ * ‖f‖))
  · intro n
    exact (g.continuous.measurable.mul (markov_cube_extension_measurable (u n.succPNat))).aestronglyMeasurable
  · exact (g.continuous.integrable_of_hasCompactSupport hg₀).norm.mul_const _
  · intro n
    have hboundLoad : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ n.succPNat.val)),
        |(load n.succPNat).1 x| ≤ ‖f‖ := (hload n.succPNat).mono fun x hx => by
      rw [hx, ← Real.norm_eq_abs]
      exact f.norm_coe_le_norm x
    have hbound := markov_cubeLimit_bound hd hg j 0 (pow_pos zero_lt_three n.succPNat.val)
      lam _ _ (hu n.succPNat) ‖f‖ (norm_nonneg _) hboundLoad
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)
  · exact ae_of_all _ fun x => (tendsto_const_nhds (x := g x)).mul
      (markov_centered_limit_pointwise hd hg j L hId lam f hf load hload u hu x)

private theorem markov_whole_integral_eq_cube {d : ℕ} {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    (g : Vec d →ᵇ ℝ) (u : C(closure Q, ℝ))
    (hu : ∀ x : closure Q, (x : Vec d) ∉ Q → u x = 0) :
    (∫ x, g x * pairingClosedMapExtension u x) = ∫ x in Q, g x * pairingClosedMapExtension u x := by
  rw [← integral_indicator hQ]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ Q
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    have hzero : pairingClosedMapExtension u x = 0 := by
      by_cases hx' : x ∈ closure Q
      · rw [pairingClosedMapExtension, dite_eq_left hx', hu ⟨x, hx'⟩ hx]
      · rw [pairingClosedMapExtension, dite_eq_right hx']
    change g x * pairingClosedMapExtension u x = 0
    rw [hzero, mul_zero]

/-- At each positive discount the compact signed Laplace pairings agree.
This uses the one-gap case of the selected-test identification. -/
theorem markov_selected_laplace_pairing {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {cc : Set (ShellSequence d)} (hcc : isClosedCubeEvent hd hg P cc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ cc) (hj' : (Gauge.negateOmegaReg j).1 ∈ cc)
    (L R : Vec d → PathLaw d)
    (hId : selectedTestIdentification hd hg j L)
    (hId' : selectedTestIdentification hd hg (Gauge.negateOmegaReg j) R)
    (f g : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) (hg₀ : HasCompactSupport g)
    (lam : Ioi (0 : ℝ)) :
    (∫ x, g x * (∫ w, pathTest (fun _ : Fin 1 => lam.1) (fun _ => f) w ∂(L x).toMeasure)) =
      ∫ x, f x * (∫ w, pathTest (fun _ : Fin 1 => lam.1) (fun _ => g) w ∂(R x).toMeasure) := by
  let Q (M : ℕ+) := openCube (0 : Vec d) ((3 : ℝ) ^ M.val)
  let fa (M : ℕ+) := f.toContinuousMap.restrict (closure (Q M))
  let ga (M : ℕ+) := g.toContinuousMap.restrict (closure (Q M))
  let hp M := markov_centered_limit_existsUnique hd hg hcc j hj M lam (fa M)
  let hm M := markov_centered_limit_existsUnique hd hg hcc (Gauge.negateOmegaReg j) hj' M lam (ga M)
  let u M := (hp M).choose
  let v M := (hm M).choose
  have hu (M : ℕ+) := (hp M).choose_spec.1
  have hv (M : ℕ+) := (hm M).choose_spec.1
  have hpair (n : ℕ) : (∫ x, g x * pairingClosedMapExtension (U := openCube (0 : Vec d) ((3 : ℝ) ^ n.succPNat.val)) (u n.succPNat) x) =
      ∫ x, f x * pairingClosedMapExtension (v n.succPNat) x := by
    let M := n.succPNat
    have hQ : MeasurableSet (Q M) := (triadicCube d M).isOpen.measurableSet
    rw [markov_whole_integral_eq_cube hQ g _ (hu M).2,
      markov_whole_integral_eq_cube hQ f _ (hv M).2]
    have hp' := markov_cubeLimit_pairing hd hg j 0 (pow_pos zero_lt_three M.val)
      lam _ _ _ _ (hu M) (hv M)
    have hfg := integral_congr_ae ((markov_closed_load_ae g M).mono
      fun x hx => congrArg (· * pairingClosedMapExtension (u M) x) hx)
    have hgf := integral_congr_ae ((markov_closed_load_ae f M).mono
      fun x hx => congrArg (· * pairingClosedMapExtension (v M) x) hx)
    exact hfg.symm.trans (hp'.trans hgf)
  have hleft := markov_centered_limit_integral hd hg j L hId lam f g hf hg₀
    (fun M => Closed.closedCubeContinuousLoad 0 (3 ^ M.val) (fa M))
    (markov_closed_load_ae f) u hu
  have hright := markov_centered_limit_integral hd hg (Gauge.negateOmegaReg j) R hId' lam g f hg₀ hf
    (fun M => Closed.closedCubeContinuousLoad 0 (3 ^ M.val) (ga M))
    (markov_closed_load_ae g) v hv
  exact tendsto_nhds_unique (hleft.congr hpair) hright

end SpontaneousStochasticity.Markov
