module

public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Classical.CubeGeometry
import MarkovProcess.Path.ExitTimeShift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exit-transform limits and early-exit probabilities -/

public section

namespace SpontaneousStochasticity.Tight

open Filter Homogenization MarkovProcess MeasureTheory Resolvent Set
open Interfaces Interfaces.Tight
open scoped ENNReal NNReal Topology

/-- Markov's inequality for the exit transform, including paths that never exit. -/
theorem tight_measure_early_exit_le {d : ℕ} (P : PathLaw d) (Q : Set (Vec d))
    (hQ : IsOpen Q) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ≥0) (a : ℝ)
    (h : (∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
        Real.exp (-lam * (ContinuousPath.exitTime Q w).toReal) ∂P.toMeasure) ≤ Real.exp a) :
    P.toMeasure {w | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (lam * (t : ℝ) + a)) := by
  let τ := ContinuousPath.exitTime Q
  let f (w) := if τ w = ⊤ then 0 else Real.exp (-lam * (τ w).toReal)
  let c := Real.exp (lam * (t : ℝ))
  have hτ : Measurable τ := ContinuousPath.measurable_exitTime Q hQ
  have hf : Measurable f := Measurable.ite (measurableSet_eq_fun hτ measurable_const)
    measurable_const (Real.continuous_exp.measurable.comp (measurable_const.mul hτ.ennreal_toReal))
  have hf₀ (w) : 0 ≤ f w := by
    dsimp only [f]
    split <;> positivity
  have hf₁ (w) : f w ≤ 1 := by
    dsimp only [f]
    split
    · exact zero_le_one
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hlam) ENNReal.toReal_nonneg)
  have hi : Integrable f P.toMeasure := (integrable_const (1 : ℝ)).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ w)]
      exact hf₁ w)
  have hc : 0 < c := Real.exp_pos _
  refine ((hi.const_mul c).measure_le_integral
    (Eventually.of_forall fun w => mul_nonneg hc.le (hf₀ w)) ?_).trans ?_
  · intro w hw
    have hfin : τ w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hw
    have htime : (τ w).toReal ≤ (t : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hw
    change 1 ≤ c * f w
    simp only [f, ite_eq_right hfin, c]
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith only [mul_nonneg hlam (sub_nonneg.mpr htime)]
  · rw [integral_const_mul, Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hc.le)

private theorem tight_closed_inner_subset {d : ℕ} (z : Vec d) (m : ℤ) :
    closure (openCube z ((3 : ℝ) ^ (m - 1))) ⊆ openCube z ((3 : ℝ) ^ m) := by
  rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall _ (by positivity),
    SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity)]
  have hs : (3 : ℝ) ^ (m - 1) < (3 : ℝ) ^ m :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  exact Metric.closedBall_subset_ball (div_lt_div_of_pos_right hs (by norm_num))

private theorem tight_continuous_closed_inner_bound {d : ℕ} (z : Vec d) (m : ℤ)
    (f : C(closure (openCube z ((3 : ℝ) ^ m)), ℝ)) {a : ℝ}
    (h : ∀ (x : Vec d) (hx : x ∈ openCube z ((3 : ℝ) ^ (m - 1))),
      f ⟨x, subset_closure (tight_closed_inner_subset z m (subset_closure hx))⟩ ≤ a) :
    ∀ x : closure (openCube z ((3 : ℝ) ^ m)),
      x.1 ∈ closure (openCube z ((3 : ℝ) ^ (m - 1))) → f x ≤ a := by
  have hsub := tight_closed_inner_subset z m
  have hemb := Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ closure (openCube z ((3 : ℝ) ^ m)))
  let I := {x : closure (openCube z ((3 : ℝ) ^ m)) | x.1 ∈ openCube z ((3 : ℝ) ^ (m - 1))}
  have hI : Subtype.val '' I = openCube z ((3 : ℝ) ^ (m - 1)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, subset_closure (hsub (subset_closure hx))⟩, hx, rfl⟩
  intro x hx
  have hx' : x ∈ closure I := by
    rw [hemb.closure_eq_preimage_closure_image, hI]
    exact hx
  exact closure_minimal (fun y hy => h y.1 hy)
    (isClosed_le f.continuous continuous_const) hx'

private noncomputable def tightDyadicViscosity (gamma : ℝ) (n : ℤ) (l : ℕ+) : Ioi (0 : ℝ) :=
  ⟨(2 : ℝ) ^ (-(l.val : ℤ)) * (3 : ℝ) ^ (gamma * n), by change 0 < _; positivity⟩

private theorem tight_dyadic_viscosity_tendsto (gamma : ℝ) (n : ℤ) :
    Tendsto (tightDyadicViscosity gamma n) atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  rw [tendsto_comap_iff, tendsto_nhdsWithin_iff]
  constructor
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
      tendsto_PNat_val_atTop_atTop
    simpa only [Function.comp_def, tightDyadicViscosity, zpow_neg, zpow_natCast,
      inv_pow, zero_mul] using h.mul_const ((3 : ℝ) ^ (gamma * n))
  · exact Eventually.of_forall fun l => (tightDyadicViscosity gamma n l).2

private theorem tight_dyadic_viscosity_le (gamma : ℝ) (n : ℤ) (l : ℕ+) :
    (tightDyadicViscosity gamma n l).1 ≤ (3 : ℝ) ^ (gamma * n) := by
  apply mul_le_of_le_one_left (by positivity)
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

private theorem tight_uniform_upper_of_frequently {d : ℕ} (z : Vec d) (m n : ℤ)
    (gamma : ℝ) (V : Ioi (0 : ℝ) → C(closure (openCube z ((3 : ℝ) ^ m)), ℝ))
    (v : C(closure (openCube z ((3 : ℝ) ^ m)), ℝ)) {a b : ℝ} (hab : a < b)
    (hV : Tendsto V (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 v))
    (hseq : ∃ᶠ l : ℕ+ in atTop,
      ∀ (x : Vec d) (hx : x ∈ openCube z ((3 : ℝ) ^ (m - 1))),
        V (tightDyadicViscosity gamma n l)
          ⟨x, subset_closure (tight_closed_inner_subset z m (subset_closure hx))⟩ ≤ a) :
    (∀ x : closure (openCube z ((3 : ℝ) ^ m)),
      x.1 ∈ closure (openCube z ((3 : ℝ) ^ (m - 1))) → v x ≤ a) ∧
    ∀ᶠ nu in comap Subtype.val (𝓝[>] (0 : ℝ)),
      ∀ x : closure (openCube z ((3 : ℝ) ^ m)),
        x.1 ∈ closure (openCube z ((3 : ℝ) ^ (m - 1))) → V nu x ≤ b := by
  have hpoint (x : closure (openCube z ((3 : ℝ) ^ m)))
      (hx : x.1 ∈ closure (openCube z ((3 : ℝ) ^ (m - 1)))) : v x ≤ a := by
    apply le_of_tendsto_of_frequently
      (((continuous_eval_const x).tendsto v).comp (hV.comp (tight_dyadic_viscosity_tendsto gamma n)))
    exact hseq.mono fun l hl => tight_continuous_closed_inner_bound z m _ hl x hx
  refine ⟨hpoint, ?_⟩
  let : CompactSpace (closure (openCube z ((3 : ℝ) ^ m))) :=
    isCompact_iff_compactSpace.mp (by
      rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
      exact isCompact_closedBall _ _)
  have hunif := ContinuousMap.tendsto_iff_tendstoUniformly.mp hV
  filter_upwards [Metric.tendstoUniformly_iff.mp hunif (b - a) (sub_pos.mpr hab)] with nu hnu x hx
  have hd := hnu x
  rw [Real.dist_eq, abs_lt] at hd
  linarith only [hd.1, hd.2, hpoint x hx]

/-- Given the closed-cube event and a frequent signed transform bound along the
dyadic viscosities, the limiting transform satisfies that bound on the closed
inner cube. A single viscosity cutoff works for every start and both signs.
The hypothesis is the statement of `p.closed.cube` (exit transform). -/
theorem tight_transform_limit_cond
    (h_exit : Interfaces.Closed.closedCubeExitTransformStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma cstar : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (cc : Set (ShellSequence d))
    (hcc : letI : NeZero d := ⟨by omega⟩; Closed.isClosedCubeEvent hd hg P cc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ cc) (m n : ℤ)
    (p : Fin d → ℤ) {a b : ℝ} (hab : a < b) :
    letI : NeZero d := ⟨by omega⟩
    let z : Vec d := fun i => (3 : ℝ) ^ (m - 2) * (p i : ℝ)
    let r := (3 : ℝ) ^ m
    let Q := openCube z r
    let inner := openCube z ((3 : ℝ) ^ (m - 1))
    let lam := tightnessDiscount gamma n
    ∀ E : Set ℕ+, (∃ᶠ l in atTop, l ∈ E) →
      (∀ l ∈ E, ∀ (negative : Bool) (x : Vec d), x ∈ inner →
        let sample := if negative then Gauge.negateOmegaReg j else j
        let nu : Ioi (0 : ℝ) :=
          ⟨(2 : ℝ) ^ (-(l.val : ℤ)) * (3 : ℝ) ^ (gamma * n), by change 0 < _; positivity⟩
        (∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
          Real.exp (-lam * (ContinuousPath.exitTime Q w).toReal)
          ∂(Viscous.livePathLawFor hd hg sample nu x).toMeasure) ≤ a) →
      (∀ negative : Bool,
        ∃ (f : KilledBoundedLoad Q) (v : C(closure Q, ℝ)),
          (f.1 : Vec d → ℝ) =ᵐ[volume.restrict Q] (fun _ => (1 : ℝ)) ∧
          Closed.isClosedCubeIterateLimit hd hg j negative z (zpow_pos zero_lt_three m)
            ⟨lam, by change 0 < tightnessDiscount gamma n; unfold tightnessDiscount; positivity⟩
            f [] v ∧
          ∀ x : closure Q, (x : Vec d) ∈ closure inner → 1 - lam * v x ≤ a) ∧
      ∃ nu₀ : ℝ, 0 < nu₀ ∧ nu₀ ≤ (3 : ℝ) ^ (gamma * n) ∧
        ∀ (negative : Bool) (x : Vec d), x ∈ closure inner →
          ∀ nu : Ioi (0 : ℝ), nu.1 ≤ nu₀ →
          let sample := if negative then Gauge.negateOmegaReg j else j
          (∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
            Real.exp (-lam * (ContinuousPath.exitTime Q w).toReal)
            ∂(Viscous.livePathLawFor hd hg sample nu x).toMeasure) ≤ b := by
  classical
  intro z r Q inner lam E hE hbound
  let : NeZero d := ⟨by omega⟩
  have hr : 0 < r := zpow_pos zero_lt_three m
  have hlam : 0 < lam := by dsimp [lam, tightnessDiscount]; positivity
  let l : Ioi (0 : ℝ) := ⟨lam, hlam⟩
  let : IsFiniteMeasure (volume.restrict Q) :=
    (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  let f : KilledBoundedLoad Q :=
    ⟨Lp.const 2 (volume.restrict Q) (1 : ℝ),
      (memLp_const (p := ∞) (μ := volume.restrict Q) (1 : ℝ)).ae_eq
        (Lp.coeFn_const 2 (volume.restrict Q) (1 : ℝ)).symm⟩
  have hf : (f.1 : Vec d → ℝ) =ᵐ[volume.restrict Q] (fun _ => (1 : ℝ)) :=
    Lp.coeFn_const 2 (volume.restrict Q) 1
  have hQ : IsOpen Q := by
    change IsOpen (openCube z r)
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hr]
    exact Metric.isOpen_ball
  have hfext : ∃ g : C(closure Q, ℝ),
      (f.1 : Vec d → ℝ) =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension g := by
    refine ⟨1, ?_⟩
    filter_upwards [hf, ae_restrict_mem hQ.measurableSet] with x hx hxQ
    rw [hx, Pairing.pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
    rfl
  have hsign (negative : Bool) :
      (∃ v : C(closure Q, ℝ),
        Closed.isClosedCubeIterateLimit hd hg j negative z hr l f [] v ∧
        ∀ x : closure Q, x.1 ∈ closure inner → 1 - lam * v x ≤ a) ∧
      ∀ᶠ nu : Ioi (0 : ℝ) in comap Subtype.val (𝓝[>] (0 : ℝ)),
        ∀ (x : Vec d), x ∈ closure inner →
          let sample := if negative then Gauge.negateOmegaReg j else j
          (∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
            Real.exp (-lam * (ContinuousPath.exitTime Q w).toReal)
            ∂(Viscous.livePathLawFor hd hg sample nu x).toMeasure) ≤ b := by
    have hc := (hcc.2.2.2 j hj m p 0 l Fin.elim0 f Fin.elim0 hfext
      (fun i => Fin.elim0 i) negative).exists
    obtain ⟨v, hv⟩ := hc
    have hv' : Closed.isClosedCubeIterateLimit hd hg j negative z hr l f [] v := by
      simpa only [List.ofFn_zero] using hv
    obtain ⟨heq, hlim⟩ := h_exit d hd gamma cstar hg P hP cc hcc j hj m p l negative v hv'
    let sample := if negative then Gauge.negateOmegaReg j else j
    let V (nu : Ioi (0 : ℝ)) : C(closure Q, ℝ) :=
      1 - lam • killedResolventRep hd hg sample z hr nu.property hlam.le f.1 f.2
    have hlim' : Tendsto V (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (1 - lam • v)) := hlim
    have heq' (nu : Ioi (0 : ℝ)) (x : Q) :
        V nu ⟨x.1, subset_closure x.2⟩ =
          ∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
            Real.exp (-lam * (ContinuousPath.exitTime Q w).toReal)
            ∂(Viscous.livePathLawFor hd hg sample nu x.1).toMeasure :=
      heq nu _ (Viscous.livePathLawFor_isViscousPathFamily ..) x
    obtain ⟨hvbound, hev⟩ := tight_uniform_upper_of_frequently z m n gamma V
      (1 - lam • v) hab hlim' (hE.mono fun index hindex x hx => by
        rw [heq' _ ⟨x, tight_closed_inner_subset z m (subset_closure hx)⟩]
        exact hbound index hindex negative x hx)
    refine ⟨⟨v, hv', ?_⟩, ?_⟩
    · simpa only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
        smul_eq_mul] using hvbound
    · filter_upwards [hev] with nu hnu x hx
      let xQ : Q := ⟨x, tight_closed_inner_subset z m hx⟩
      exact (heq' nu xQ).symm.le.trans (hnu _ hx)
  refine ⟨fun negative => ?_, ?_⟩
  · obtain ⟨v, hv, hpoint⟩ := (hsign negative).1
    exact ⟨f, v, hf, hv, hpoint⟩
  · have hal := eventually_all.mpr fun negative => (hsign negative).2
    obtain ⟨e, he, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_comap.mp hal)
    let nu₀ := min (e / 2) ((3 : ℝ) ^ (gamma * n))
    have hnu₀ : 0 < nu₀ := lt_min (half_pos he) (by positivity)
    refine ⟨nu₀, hnu₀, min_le_right _ _, ?_⟩
    intro negative x hx nu hnu
    exact hcut ⟨nu.2, hnu.trans_lt ((min_le_left _ _).trans_lt (half_lt_self he))⟩ nu rfl
      negative x hx

end SpontaneousStochasticity.Tight
