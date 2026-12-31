module

public import SpontaneousStochasticity.Resolvent.Killed.Iterated
public import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Resolvent.Killed.ContinuousIterated
import SpontaneousStochasticity.Iterlip.Single
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # The finite iterated killed resolvent estimate in viscosity -/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Set (Vec d)}

private noncomputable def loadSize (f : KilledBoundedLoad Q) : ℝ :=
  (eLpNorm f.1 ∞ (volume.restrict Q)).toReal

omit [NeZero d] in
private theorem load_abs_le (f : KilledBoundedLoad Q) :
    ∀ᵐ x ∂volume.restrict Q, |f.1 x| ≤ loadSize f := by
  filter_upwards [ae_le_eLpNormEssSup (f := f.1) (μ := volume.restrict Q)] with x hx
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  exact ENNReal.toReal_mono f.2.eLpNorm_ne_top (by rwa [eLpNorm_exponent_top f.2.aestronglyMeasurable])

omit [NeZero d] in
private theorem multiplier_norm_le (f : KilledBoundedLoad Q) (g : ScalarL2 Q) :
    ‖killedLoadMultiplier f g‖ ≤ loadSize f * ‖g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [killedLoadMultiplier_ae f g, load_abs_le f] with x hx hf
  rw [hx, norm_mul, Real.norm_eq_abs (f.1 x)]
  exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)

omit [NeZero d] in
private theorem cube_l2_of_bound (z : Vec d) (r : ℝ) (g : ScalarL2 (openCube z r))
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ᵐ x ∂volume.restrict (openCube z r), |g x| ≤ M) :
    ‖g‖ ≤ Real.sqrt (volume.real (openCube z r)) * M := by
  let := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  have h := Lp.norm_le_of_ae_bound (p := (2 : ENNReal)) hM
    (hg.mono fun x hx => (Real.norm_eq_abs (g x)).symm ▸ hx)
  have he : (↑(measureUnivNNReal (volume.restrict (openCube z r))) : ℝ) =
      volume.real (openCube z r) := by
    change (volume.restrict (openCube z r)).real Set.univ = _
    exact measureReal_restrict_apply_univ _
  rw [Real.sqrt_eq_rpow, ← he]
  simpa only [ENNReal.toReal_ofNat, one_div] using h

private theorem bounded_resolvent_abs_le
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r)) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂volume.restrict (openCube z r), |f.1 x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (openCube z r),
      |(killedBoundedResolvent hgamma j z r nu lam f).1 x| ≤ (lam : ℝ)⁻¹ * M := by
  obtain ⟨u, hclass, hu⟩ :=
    killedResolvent_exists_weak_lift hgamma j z r nu.property lam.property.le f.1
  change ∀ᵐ x ∂volume.restrict (openCube z r),
    |toL2 (killedResolvent hgamma j z r nu.property lam.property.le f.1) x| ≤ _
  rw [← hclass, toL2_ofH10Function]
  filter_upwards [u.toH1Function.coeFn_toScalarL2, killedWeak_abs_le (killed_openCube_domain z r)
    nu.property lam.property (Filter.Eventually.of_forall (killed_anchoredStream_skew hgamma j))
    u hu hM hf] with x hx h
  rwa [hx]

private noncomputable def iterateFactor (p : Set.Ioi (0 : ℝ) × KilledBoundedLoad Q) : ℝ :=
  loadSize p.2 / (p.1 : ℝ)

omit [NeZero d] in
private theorem iterateFactor_nonneg (p : Set.Ioi (0 : ℝ) × KilledBoundedLoad Q) :
    0 ≤ iterateFactor p :=
  div_nonneg ENNReal.toReal_nonneg p.1.property.le

private theorem viscosity_peel
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu mu lam : Set.Ioi (0 : ℝ))
    (f g : KilledBoundedLoad (openCube z r)) :
    ‖(killedBoundedResolvent hgamma j z r nu lam f).1 -
      (killedBoundedResolvent hgamma j z r mu lam g).1‖ ≤
      (lam : ℝ)⁻¹ * ‖f.1 - g.1‖ +
      (lam : ℝ)⁻¹ * (|(nu : ℝ) - mu| / (4 * Real.sqrt ((nu : ℝ) * mu))) * ‖g.1‖ := by
  let R (v : Set.Ioi (0 : ℝ)) (F : ScalarL2 (openCube z r)) :=
    toL2 (killedResolvent hgamma j z r v.property lam.property.le F)
  change ‖R nu f.1 - R mu g.1‖ ≤ _
  have h₁ := killedResolvent_sub_norm_le hgamma j z r nu.property lam.property f.1 g.1
  have h₂ := killedResolvent_viscosity_difference hgamma j z r nu.property mu.property lam.property g.1
  have he : |(nu : ℝ) - mu| / (4 * (lam : ℝ) * Real.sqrt ((nu : ℝ) * mu)) =
      (lam : ℝ)⁻¹ * (|(nu : ℝ) - mu| / (4 * Real.sqrt ((nu : ℝ) * mu))) := by ring
  rw [he] at h₂
  calc
    ‖R nu f.1 - R mu g.1‖ ≤ ‖R nu f.1 - R nu g.1‖ + ‖R nu g.1 - R mu g.1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h₁ h₂

private theorem iterated_load_bounds
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu mu : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    let F v := (killedIteratedLoad hgamma j z r v f tail).1
    let B := loadSize f * (tail.map iterateFactor).prod
    let V := Real.sqrt (volume.real (openCube z r))
    let D := |(nu : ℝ) - mu| / (4 * Real.sqrt ((nu : ℝ) * mu))
    (∀ v, ∀ᵐ x ∂volume.restrict (openCube z r), |F v x| ≤ B) ∧
      ‖F nu - F mu‖ ≤ (tail.length : ℝ) * V * D * B := by
  let V := Real.sqrt (volume.real (openCube z r))
  let D := |(nu : ℝ) - mu| / (4 * Real.sqrt ((nu : ℝ) * mu))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  induction tail generalizing f with
  | nil =>
    simp only [killedIteratedLoad, List.map_nil, List.prod_nil, mul_one, List.length_nil,
      Nat.cast_zero, zero_mul, sub_self, norm_zero, le_refl, and_true]
    exact fun _ => load_abs_le f
  | cons p tail ih =>
    let F v := killedIteratedLoad hgamma j z r v p.2 tail
    let B := loadSize p.2 * (tail.map iterateFactor).prod
    have hB : 0 ≤ B := mul_nonneg ENNReal.toReal_nonneg
      (List.prod_nonneg (fun a ha => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
        exact iterateFactor_nonneg b))
    let R v := killedBoundedResolvent hgamma j z r v p.1 (F v)
    obtain ⟨hF, hdiff⟩ := ih p.2
    have hM : 0 ≤ loadSize f := ENNReal.toReal_nonneg
    have hL : 0 ≤ (p.1 : ℝ)⁻¹ := inv_nonneg.mpr p.1.property.le
    have hprod : loadSize f * ((p.1 : ℝ)⁻¹ * B) =
        loadSize f * (((p :: tail).map iterateFactor).prod) := by
      simp only [B, List.map_cons, List.prod_cons, iterateFactor, div_eq_mul_inv]
      ring
    constructor
    · intro v
      change ∀ᵐ x ∂volume.restrict (openCube z r),
        |killedLoadMultiplier f (R v).1 x| ≤ _
      rw [← hprod]
      filter_upwards [killedLoadMultiplier_ae f (R v).1, load_abs_le f,
        bounded_resolvent_abs_le hgamma j z r v p.1 (F v) hB (hF v)] with x hx hf hu
      rw [hx, abs_mul]
      exact mul_le_mul hf hu (abs_nonneg _) hM
    · change ‖killedLoadMultiplier f (R nu).1 - killedLoadMultiplier f (R mu).1‖ ≤
        ((p :: tail).length : ℝ) * V * D * _
      rw [← map_sub, ← hprod]
      have hR : ‖(R nu).1 - (R mu).1‖ ≤
          (p.1 : ℝ)⁻¹ * ((tail.length : ℝ) * V * D * B) + (p.1 : ℝ)⁻¹ * D * (V * B) :=
        (viscosity_peel hgamma j z r nu mu p.1 (F nu) (F mu)).trans
          (add_le_add (mul_le_mul_of_nonneg_left hdiff hL)
            (mul_le_mul_of_nonneg_left (cube_l2_of_bound z r (F mu).1 hB (hF mu))
              (mul_nonneg hL hD)))
      apply (multiplier_norm_le f _).trans ((mul_le_mul_of_nonneg_left hR hM).trans_eq _)
      simp only [List.length_cons, Nat.cast_succ]
      ring

/-- The factor in the iterated viscosity estimate is one datum norm divided by
its discount for each pair in the list. -/
theorem killedIteratedResolvent_viscosity_difference
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)))
    (nu mu : Set.Ioi (0 : ℝ)) :
    ‖toL2 (killedIteratedResolvent hgamma j z r nu lam f tail) -
      toL2 (killedIteratedResolvent hgamma j z r mu lam f tail)‖ ≤
      ((tail.length + 1 : ℕ) : ℝ) * Real.sqrt (volume.real (openCube z r)) *
        |(nu : ℝ) - mu| / (4 * Real.sqrt ((nu : ℝ) * mu)) *
        (((lam, f) :: tail).map fun p =>
          (eLpNorm p.2.1 ∞ (volume.restrict (openCube z r))).toReal / (p.1 : ℝ)).prod := by
  let F v := killedIteratedLoad hgamma j z r v f tail
  let V := Real.sqrt (volume.real (openCube z r))
  let D := |(nu : ℝ) - mu| / (4 * Real.sqrt ((nu : ℝ) * mu))
  let B := loadSize f * (tail.map iterateFactor).prod
  have hB : 0 ≤ B := mul_nonneg ENNReal.toReal_nonneg
    (List.prod_nonneg (fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      exact iterateFactor_nonneg b))
  have hL : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.mpr lam.property.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨hF, hdiff⟩ := iterated_load_bounds hgamma j z r nu mu f tail
  change ‖(killedBoundedResolvent hgamma j z r nu lam (F nu)).1 -
    (killedBoundedResolvent hgamma j z r mu lam (F mu)).1‖ ≤ _
  apply (viscosity_peel hgamma j z r nu mu lam (F nu) (F mu)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hdiff hL)
    (mul_le_mul_of_nonneg_left (cube_l2_of_bound z r (F mu).1 hB (hF mu))
      (mul_nonneg hL hD))).trans_eq
  change (lam : ℝ)⁻¹ * ((tail.length : ℝ) * V * D * B) + (lam : ℝ)⁻¹ * D * (V * B) = _
  simp only [Nat.cast_add, Nat.cast_one, List.map_cons, List.prod_cons]
  change _ = _ * (loadSize f / (lam : ℝ) * (tail.map iterateFactor).prod)
  dsimp only [V, D, B]
  ring

/-- The nonempty iterate is locally Lipschitz in viscosity as an L² class. -/
theorem killedIteratedResolvent_viscosity_lipschitz
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)))
    (nu mu : Set.Ioi (0 : ℝ)) {a : ℝ} (ha : 0 < a) (hnu : a ≤ (nu : ℝ)) (hmu : a ≤ (mu : ℝ)) :
    ‖toL2 (killedIteratedResolvent hgamma j z r nu lam f tail) -
      toL2 (killedIteratedResolvent hgamma j z r mu lam f tail)‖ ≤
      ((tail.length + 1 : ℕ) : ℝ) * Real.sqrt (volume.real (openCube z r)) *
        |(nu : ℝ) - mu| / (4 * a) *
        (((lam, f) :: tail).map fun p =>
          (eLpNorm p.2.1 ∞ (volume.restrict (openCube z r))).toReal / (p.1 : ℝ)).prod := by
  apply (killedIteratedResolvent_viscosity_difference hgamma j z r lam f tail nu mu).trans
  apply mul_le_mul_of_nonneg_right
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (killed_viscosity_floor_le_sqrt ha.le hnu hmu)
      (by positivity)
  · change 0 ≤ ((((lam, f) :: tail).map iterateFactor).prod)
    apply List.prod_nonneg
    intro b hb
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hb
    exact iterateFactor_nonneg p

/-- The finite iterate in L², including the constant terminal value of line 257
when the list is empty. The nonempty case uses the existing killed iterate. -/
@[expose] noncomputable def killedFiniteIterateL2
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Set.Ioi (0 : ℝ)) :
    List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)) → ScalarL2 (openCube z r)
  | [] =>
    letI := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
    (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  | (lam, f) :: tail => toL2 (killedIteratedResolvent hgamma j z r nu lam f tail)

/-- The empty iterate has the constant-one representative. -/
theorem killedFiniteIterateL2_nil_ae
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Set.Ioi (0 : ℝ)) :
    ⇑(killedFiniteIterateL2 hgamma j z r nu []) =ᵐ[volume.restrict (openCube z r)]
      fun _ => 1 := by
  let := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  exact (memLp_const (1 : ℝ)).coeFn_toLp

/-- The displayed estimate of Section 7, line 252, for either sign of the
anchored stream. Negating the sample negates the coefficient by
`killed_anchoredStream_negate`. -/
theorem killedFiniteIterate_viscosity_difference
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ)
    (tests : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)))
    (negative : Bool) (nu mu : Set.Ioi (0 : ℝ)) :
    let s := if negative then killedNegateSample j else j
    ‖killedFiniteIterateL2 hgamma s z r nu tests - killedFiniteIterateL2 hgamma s z r mu tests‖ ≤
      (tests.length : ℝ) * Real.sqrt (volume.real (openCube z r)) *
        |(nu : ℝ) - mu| / (4 * Real.sqrt ((nu : ℝ) * mu)) *
        (tests.map fun p =>
          (eLpNorm p.2.1 ∞ (volume.restrict (openCube z r))).toReal / (p.1 : ℝ)).prod := by
  dsimp only
  cases tests with
  | nil => simp [killedFiniteIterateL2]
  | cons p tail =>
    obtain ⟨lam, f⟩ := p
    exact killedIteratedResolvent_viscosity_difference hgamma _ z r lam f tail nu mu

/-- The nonempty iterate is represented on the closed cube by the continuous Dirichlet
representative, for either sign of the stream. -/
theorem killedFiniteIterate_closedCube
    (hd : 2 ≤ d) (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) (negative : Bool) :
    let s := if negative then killedNegateSample j else j
    let V nu := killedIteratedResolventRep hd hgamma s z hr nu lam f tail
    (Continuous (fun p : Set.Ioi (0 : ℝ) × closure (openCube z r) => V p.1 p.2)) ∧
      (∀ nu (x : closure (openCube z r)), (x : Vec d) ∉ openCube z r → V nu x = 0) ∧
      (∀ nu, ∀ᵐ x ∂volume.restrict (openCube z r), ∀ hx : x ∈ closure (openCube z r),
        killedFiniteIterateL2 hgamma s z r nu ((lam, f) :: tail) x = V nu ⟨x, hx⟩) := by
  exact ⟨killedIteratedResolventRep_continuous hd hgamma _ z hr lam f tail,
    fun nu => (killedIteratedResolventRep_spec hd hgamma _ z hr nu lam f tail).1,
    fun nu => (killedIteratedResolventRep_spec hd hgamma _ z hr nu lam f tail).2⟩

end SpontaneousStochasticity.Resolvent
