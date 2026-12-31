module

public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Strongrate.SampleBounds
import SpontaneousStochasticity.Strongrate.IteratedSplit
import SpontaneousStochasticity.Strongrate.CellTests
import SpontaneousStochasticity.Strongrate.UnitCells

/-! # Bounds for the three terms of the iterated split -/

public section

namespace SpontaneousStochasticity.Strongrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter
open Resolvent DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal BigOperators

/-- The load of an iterated resolvent is controlled by the outer datum
times the essential suprema and inverse discounts of all inner factors. -/
private theorem strongrate_iterated_load_bound {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    let Q := openCube z r
    let A (g : KilledBoundedLoad Q) := (eLpNorm g.1 ∞ (volume.restrict Q)).toReal
    A (killedIteratedLoad hg j z r nu f tail) ≤ A f *
      (tail.map fun p => (p.1 : ℝ)⁻¹ * A p.2).prod := by
  intro Q A
  induction tail generalizing f with
  | nil => simp only [killedIteratedLoad, List.map_nil, List.prod_nil, mul_one, le_refl]
  | cons p tail ih =>
    obtain ⟨discount, g⟩ := p
    let b := killedIteratedLoad hg j z r nu g tail
    let u := killedBoundedResolvent hg j z r nu discount b
    change A (killedLoadProduct f u) ≤
      A f * (((discount : ℝ)⁻¹ * A g) * (tail.map fun p => (p.1 : ℝ)⁻¹ * A p.2).prod)
    have hU : A u ≤ (discount : ℝ)⁻¹ * A b := by
      exact strongrate_toReal_eLpNorm_top_le u.2.aestronglyMeasurable (by
        dsimp only [A]
        exact mul_nonneg (inv_nonneg.mpr discount.property.le) ENNReal.toReal_nonneg)
        (strongrate_resolvent_abs_le hg j z r nu discount b)
    have hinv := inv_nonneg.mpr discount.property.le
    refine (strongrate_load_product_bound f u).trans ?_
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact (hU.trans (mul_le_mul_of_nonneg_left (ih g) hinv)).trans_eq (by ring)

/-- The iterated solution has the same maximum bound with its own
inverse discount also included. -/
private theorem strongrate_iterated_abs_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    let Q := openCube z r
    let A (g : KilledBoundedLoad Q) := (eLpNorm g.1 ∞ (volume.restrict Q)).toReal
    ∀ᵐ x ∂volume.restrict Q, |toL2 (killedIteratedResolvent hg j z r nu lam f tail) x| ≤
      (lam : ℝ)⁻¹ * (A f * (tail.map fun p => (p.1 : ℝ)⁻¹ * A p.2).prod) := by
  intro Q A
  have hb := strongrate_iterated_load_bound hg j z r nu f tail
  exact (strongrate_resolvent_abs_le hg j z r nu lam (killedIteratedLoad hg j z r nu f tail)).mono
    fun _ h => h.trans (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr lam.property.le))

/-- The iterated class with a fixed sign, viscosity and load list is
measurable on the full sample space. -/
theorem strongrate_measurable_iterated {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (adjoint : Bool) (nu lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    Measurable (fun j : ShellSequence d =>
      toL2 (killedIteratedResolventOnSamples hg
        (if adjoint then ShellField.negateSequence j else j) z r nu lam f tail)) := by
  have hN : Measurable (fun j : ShellSequence d =>
      if adjoint then ShellField.negateSequence j else j) := by
    cases adjoint
    · exact measurable_id
    · exact ShellField.measurable_negateSequence
  let Q := openCube z r
  let I := ShellSequence d × Set.Ioi (0 : ℝ)
  let F (j : ShellSequence d) : I :=
    (if adjoint then ShellField.negateSequence j else j, nu)
  have hF : Measurable F := hN.prodMk (measurable_const (a := nu))
  let G (p : I) := killedIteratedResolventOnSamples hg p.1 z r p.2 lam f tail
  have hG : Measurable G := killedIteratedResolventOnSamples_measurable hg z r lam f tail
  change Measurable ((toL2 (U := Q)) ∘ G ∘ F)
  exact (toL2 (U := Q)).continuous.measurable.comp (hG.comp hF)

/-- On the regularity event the signed zero extension is the corresponding
sample's iterate. -/
theorem strongrate_iterated_on_regular {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (adjoint : Bool) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    killedIteratedResolventOnSamples hg
        (if adjoint then ShellField.negateSequence j.1 else j.1) z r nu lam f tail =
      killedIteratedResolvent hg (if adjoint then killedNegateSample j else j)
        z r nu lam f tail := by
  let j' := if adjoint then killedNegateSample j else j
  have hcoe : (j' : ShellSequence d) = if adjoint then ShellField.negateSequence j.1 else j.1 := by
    cases adjoint <;> rfl
  change _ = killedIteratedResolvent hg j' z r nu lam f tail
  rw [← hcoe]
  unfold killedIteratedResolventOnSamples killedExtendRegular
  exact dite_eq_left j'.2

/-- The empty tail agrees with one step on the full sample space. -/
theorem strongrate_iterated_nil {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : ShellSequence d)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r)) :
    killedIteratedResolventOnSamples hg j z r nu lam f [] =
      killedResolventOnSamples hg j z r nu.property lam.property.le f.1 := by
  classical
  unfold killedIteratedResolventOnSamples killedExtendRegular killedResolventOnSamples
  by_cases hj : j ∈ OmegaReg d gamma
  · rw [dite_eq_left hj, dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj, dite_eq_right hj]


/-- The deterministic three-term estimate at a regular sample. The final
term uses the half-Hölder seminorm of the actual inner solution. -/
theorem strongrate_iterated_pathwise {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (mu nu lam discount : Set.Ioi (0 : ℝ))
    (f g : KilledBoundedLoad (openCube (0 : Vec d) 3))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube (0 : Vec d) 3)))
    (m : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hholder :
      let Q := openCube (0 : Vec d) 3
      let b := killedIteratedLoad hg j 0 3 nu g tail
      let v := killedResolventRep hd hg j 0 zero_lt_three nu.property discount.property.le b.1 b.2
      Pairing.pairingHolderSeminormOn (closure Q) (1 / 2) (Pairing.pairingClosedMapExtension v) ≤
        ENNReal.ofReal H * eLpNorm b.1 ∞ (volume.restrict Q)) :
    let Q := openCube (0 : Vec d) 3
    let T := originCube d 1
    let S := descendantsAtDepth T m
    let A (b : KilledBoundedLoad Q) := (eLpNorm b.1 ∞ (volume.restrict Q)).toReal
    let B := A g * (tail.map fun p => (p.1 : ℝ)⁻¹ * A p.2).prod
    letI : IsFiniteMeasure (volume.restrict Q) := (killed_openCube_domain 0 3).isFiniteMeasure_restrict_volume
    let e (i : Homogenization.TriadicCube d) := indicatorConstLp (μ := volume.restrict Q)
      2 (measurableSet_openCubeSet i) (measure_ne_top _ _) (1 : ℝ)
    let u := fun t => toL2 (killedIteratedResolvent hg j 0 3 t discount g tail)
    let U := fun t => toL2 (killedIteratedResolvent hg j 0 3 t lam f ((discount, g) :: tail))
    let R := fun t : Set.Ioi (0 : ℝ) => fun h : ScalarL2 Q =>
      toL2 (killedResolvent hg j 0 3 t.property lam.property.le h)
    ‖U mu - U nu‖ ≤ (lam : ℝ)⁻¹ * A f * ‖u mu - u nu‖ +
      ((discount : ℝ)⁻¹ * B) * (∑ i ∈ S, ‖R mu (killedLoadMultiplier f (e i)) -
        R nu (killedLoadMultiplier f (e i))‖) +
      (2 * (lam : ℝ)⁻¹ * A f *
        Real.sqrt (Real.sqrt (d : ℝ) * (cubeScaleFactor T / (3 : ℝ) ^ m) * cubeVolume T) * B) * H := by
  classical
  intro Q T S A B e u U R
  let c (i : S) := volumeAverage (openCubeSet i.1) (u nu)
  let w := ∑ i : S, c i • e i.1
  let K := killedLoadMultiplier f
  let L := (lam : ℝ)⁻¹
  have hL : 0 ≤ L := inv_nonneg.mpr lam.property.le
  have hAf : 0 ≤ A f := ENNReal.toReal_nonneg
  have hQ : Q = openCubeSet T := strongrate_unitCube_eq d
  have hs := strongrate_iterated_split hg j 0 3 mu nu lam discount
    (fun i : S => openCubeSet i.1) (fun i => measurableSet_openCubeSet i.1) f g tail
  have hsplit : U mu - U nu = R mu (K (u mu - u nu)) +
      (∑ i : S, c i • (R mu (K (e i.1)) - R nu (K (e i.1)))) +
      (R mu (K (u nu - w)) - R nu (K (u nu - w))) := hs
  obtain ⟨Rm, hRm, heRm⟩ := strongrate_exists_resolvent_operator hg j 0 3 mu lam
  obtain ⟨Rn, hRn, heRn⟩ := strongrate_exists_resolvent_operator hg j 0 3 nu lam
  have hML (v : ScalarL2 Q) : ‖K v‖ ≤ A f * ‖v‖ :=
    strongrate_multiplier_norm_le f v
  have hfirst (v : ScalarL2 Q) : ‖R mu (K v)‖ ≤ L * A f * ‖v‖ := by
    change ‖toL2 (killedResolvent hg j 0 3 mu.property lam.property.le (K v))‖ ≤ _
    rw [← heRm]
    exact ((Rm.le_opNorm _).trans (mul_le_mul hRm (hML v) (norm_nonneg _) hL)).trans_eq (by ring)
  have hlast (v : ScalarL2 Q) : ‖R nu (K v)‖ ≤ L * A f * ‖v‖ := by
    change ‖toL2 (killedResolvent hg j 0 3 nu.property lam.property.le (K v))‖ ≤ _
    rw [← heRn]
    exact ((Rn.le_opNorm _).trans (mul_le_mul hRn (hML v) (norm_nonneg _) hL)).trans_eq (by ring)
  have hmax := strongrate_iterated_abs_le hg j 0 3 nu discount g tail
  have hmean (i : S) : |c i| ≤ (discount : ℝ)⁻¹ * B := by
    have hsub : openCubeSet i.1 ⊆ Q := hQ ▸ openCubeSet_subset_of_mem_descendantsAtDepth i.2
    exact strongrate_abs_cell_mean_le i.1 (hmax.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hsub)))
  have hmiddle :
      ‖∑ i : S, c i • (R mu (K (e i.1)) - R nu (K (e i.1)))‖ ≤
        ((discount : ℝ)⁻¹ * B) * ∑ i ∈ S, ‖R mu (K (e i)) - R nu (K (e i))‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_attach S]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hmean i) (norm_nonneg _)
  let b := killedIteratedLoad hg j 0 3 nu g tail
  let v := killedResolventRep hd hg j 0 zero_lt_three nu.property discount.property.le b.1 b.2
  let V := Pairing.pairingClosedMapExtension v
  have hb : A b ≤ B := strongrate_iterated_load_bound hg j 0 3 nu g tail
  have hB : 0 ≤ B := ENNReal.toReal_nonneg.trans hb
  have hV : V =ᵐ[volume.restrict Q] u nu := by
    have h := ((killedResolventRep_spec hd hg j 0 zero_lt_three nu.property discount.property.le
      b.1 b.2 v).2 rfl).2
    filter_upwards [h, ae_restrict_mem (killed_openCube_domain (0 : Vec d) 3).isOpen.measurableSet]
      with x hx hxQ
    change Pairing.pairingClosedMapExtension v x = _
    rw [Pairing.pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
    exact (hx (subset_closure hxQ)).symm
  have hseminorm : Pairing.pairingHolderSeminormOn (closure Q) (1 / 2) V ≤ ENNReal.ofReal (H * B) := by
    dsimp only at hholder
    rw [← ENNReal.ofReal_toReal b.2.eLpNorm_ne_top, ← ENNReal.ofReal_mul hH] at hholder
    exact hholder.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb hH))
  have hcont := strongrate_rep_holder v (mul_nonneg hH hB) hseminorm
  have hVL : MemLp V 2 (volume.restrict (openCubeSet T)) := by
    rw [← hQ]
    exact (Lp.memLp (u nu)).ae_eq hV.symm
  have hsub : openCubeSet T ⊆ closure Q := hQ ▸ subset_closure
  have hosc := strongrate_cell_oscillation T m hVL (mul_nonneg hH hB)
    (fun x hx y hy => hcont x (hsub hx) y (hsub hy))
  have herr := strongrate_cell_residual_sq T m hQ (u nu) V hV
  let D := Real.sqrt (d : ℝ) * (cubeScaleFactor T / (3 : ℝ) ^ m) * cubeVolume T
  have hside : 0 ≤ cubeScaleFactor T / (3 : ℝ) ^ m :=
    div_nonneg (zpow_nonneg (by norm_num) _) (by positivity)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hside) (cubeVolume_pos T).le
  have hres : ‖u nu - w‖ ≤ Real.sqrt D * (H * B) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hD]
    exact (show ‖u nu - w‖ ^ 2 = _ from herr).trans_le hosc
  have hfinal := (norm_sub_le (R mu (K (u nu - w))) (R nu (K (u nu - w)))).trans
    (add_le_add (hfirst (u nu - w)) (hlast (u nu - w)))
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (hfirst _) hmiddle) (hfinal.trans ?_))
  calc
    _ = (2 * L * A f) * ‖u nu - w‖ := by ring
    _ ≤ (2 * L * A f) * (Real.sqrt D * (H * B)) :=
      mul_le_mul_of_nonneg_left hres (by positivity)
    _ = _ := by dsimp only [D, L]; ring

end SpontaneousStochasticity.Strongrate
