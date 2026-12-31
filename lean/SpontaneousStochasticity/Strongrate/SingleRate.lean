module

public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Strongrate.HolderMoments
import SpontaneousStochasticity.Strongrate.SignedPairing
import SpontaneousStochasticity.Strongrate.AnnealedNorm
import SpontaneousStochasticity.Strongrate.CellTests
import SpontaneousStochasticity.Strongrate.SampleBounds
import SpontaneousStochasticity.Strongrate.UnitCells
import SpontaneousStochasticity.Strongrate.RateScales
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The strong annealed rate for a single killed resolvent -/

public section

namespace SpontaneousStochasticity.Strongrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter Set
open Resolvent DivergenceFormProcess.Form ZeroTraceSobolev
open Interfaces
open scoped ENNReal BigOperators

private theorem strongrate_resolvent_extension_ae {d : ℕ} [NeZero d] {gamma : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (nu lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z 3)) :
    Pairing.pairingClosedMapExtension
        (killedResolventRep hd hg j z zero_lt_three nu.property lam.property.le f.1 f.2) =ᵐ[
          volume.restrict (openCube z 3)]
      toL2 (killedResolvent hg j z 3 nu.property lam.property.le f.1) := by
  classical
  let v := killedResolventRep hd hg j z zero_lt_three nu.property lam.property.le f.1 f.2
  have h := ((killedResolventRep_spec hd hg j z zero_lt_three nu.property lam.property.le f.1 f.2 v).2 rfl).2
  filter_upwards [h, ae_restrict_mem (killed_openCube_domain z 3).isOpen.measurableSet] with x hx hxQ
  rw [Pairing.pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
  exact (hx (subset_closure hxQ)).symm

private theorem strongrate_single_sample_sq {d : ℕ} [NeZero d] {gamma : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (mu nu lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube (0 : Vec d) 3))
    (m : ℕ) {Hmu Hnu : ℝ} (hHmu : 0 ≤ Hmu) (hHnu : 0 ≤ Hnu)
    (hH : ∀ (t : Set.Ioi (0 : ℝ)) (H : ℝ), (t = mu ∧ H = Hmu ∨ t = nu ∧ H = Hnu) →
      let v := killedResolventRep hd hg j (0 : Vec d) zero_lt_three t.property lam.property.le f.1 f.2
      Pairing.pairingHolderSeminormOn (closure (openCube (0 : Vec d) 3)) (1 / 2)
        (Pairing.pairingClosedMapExtension v) ≤
          ENNReal.ofReal H * eLpNorm f.1 ∞ (volume.restrict (openCube (0 : Vec d) 3))) :
    let Q := openCube (0 : Vec d) 3
    let T := originCube d 1
    let A := (eLpNorm f.1 ∞ (volume.restrict Q)).toReal
    let u := fun t : Set.Ioi (0 : ℝ) =>
      toL2 (killedResolvent hg j (0 : Vec d) 3 t.property lam.property.le f.1)
    let w := u mu - u nu
    ‖w‖ ^ 2 ≤
      Real.sqrt (d : ℝ) * (cubeScaleFactor T / (3 : ℝ) ^ m) * cubeVolume T *
          A ^ 2 * (Hmu + Hnu) ^ 2 +
        (2 * (lam : ℝ)⁻¹ * A) *
          ∑ R ∈ descendantsAtDepth T m, |∫ x in openCubeSet R, w x| := by
  intro Q T A u w
  let v (t : Set.Ioi (0 : ℝ)) := killedResolventRep hd hg j (0 : Vec d) zero_lt_three t.property lam.property.le f.1 f.2
  let F t := Pairing.pairingClosedMapExtension (v t)
  let W := fun x => F mu x - F nu x
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hiv (t : Set.Ioi (0 : ℝ)) : F t =ᵐ[volume.restrict Q] u t :=
    strongrate_resolvent_extension_ae hd hg j 0 t lam f
  have hW : W =ᵐ[volume.restrict Q] w :=
    ((hiv mu).sub (hiv nu)).trans (Lp.coeFn_sub (u mu) (u nu)).symm
  have hm := strongrate_resolvent_abs_le hg j 0 3 mu lam f
  have hn := strongrate_resolvent_abs_le hg j 0 3 nu lam f
  have hb : ∀ᵐ x ∂volume.restrict Q, |w x| ≤ 2 * (lam : ℝ)⁻¹ * A := by
    filter_upwards [Lp.coeFn_sub (u mu) (u nu), hm, hn] with x hx h1 h2
    rw [show w x = _ from hx, Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hh (t : Set.Ioi (0 : ℝ)) (H : ℝ) (hp : 0 ≤ H)
      (ht : t = mu ∧ H = Hmu ∨ t = nu ∧ H = Hnu) :
      ∀ x ∈ closure Q, ∀ y ∈ closure Q,
        |F t x - F t y| ≤ (H * A) * euclideanDist x y ^ (1 / 2 : ℝ) := by
    have hh := hH t H ht
    rw [← ENNReal.ofReal_toReal f.2.eLpNorm_ne_top, ← ENNReal.ofReal_mul hp] at hh
    exact strongrate_rep_holder (v t) (mul_nonneg hp hA) hh
  have hhW (x : Vec d) (hx : x ∈ Q) (y : Vec d) (hy : y ∈ Q) :
      |W x - W y| ≤ ((Hmu + Hnu) * A) * euclideanDist x y ^ (1 / 2 : ℝ) := by
    have he : W x - W y = (F mu x - F mu y) - (F nu x - F nu y) := by dsimp only [W]; ring
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add
      (hh mu Hmu hHmu (Or.inl ⟨rfl, rfl⟩) x (subset_closure hx) y (subset_closure hy))
      (hh nu Hnu hHnu (Or.inr ⟨rfl, rfl⟩) x (subset_closure hx) y (subset_closure hy))).trans_eq ?_)
    ring
  refine (strongrate_cell_energy T m (strongrate_unitCube_eq d) w W hW (by positivity) hb hhW).trans_eq ?_
  ring

private theorem strongrate_pairing_only {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (adjoint : Bool) (M : ℕ+) (lam : Set.Ioi (0 : ℝ)) (kappa C : ℝ)
    (hpair : Common.signedResolventPairingBound hg P adjoint M lam kappa C)
    (r : ℝ) (hr : r = (3 : ℝ) ^ (M : ℕ))
    (f g : KilledBoundedLoad (openCube (0 : Vec d) r))
    (mu nu : Set.Ioi (0 : ℝ)) (hmn : (mu : ℝ) ≤ nu) (hn : (nu : ℝ) ≤ 1) :
    let Q := openCube (0 : Vec d) r
    let R := fun t (j : ShellSequence d) =>
      toL2 (killedResolventOnSamples hg (if adjoint then ShellField.negateSequence j else j)
        0 r t.property lam.property.le f.1)
    let G := fun j => |inner ℝ g.1 (R mu j - R nu j)|
    AEMeasurable G P.toMeasure ∧
      (∫⁻ j, ENNReal.ofReal (G j) ∂P.toMeasure) ≤
        ENNReal.ofReal (C * (nu : ℝ) ^ kappa *
          (eLpNorm f.1 ∞ (volume.restrict Q)).toReal *
          (eLpNorm g.1 ∞ (volume.restrict Q)).toReal) := by
  subst r
  obtain ⟨_, hm, hb⟩ := hpair f g mu nu hmn hn
  exact ⟨hm, (le_add_of_nonneg_left zero_le).trans hb⟩

private theorem strongrate_single_measurable {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (adjoint : Bool) (t lam : Set.Ioi (0 : ℝ)) (f : ScalarL2 (openCube z r)) :
    Measurable (fun j : ShellSequence d =>
      toL2 (killedResolventOnSamples hg (if adjoint then ShellField.negateSequence j else j)
        z r t.property lam.property.le f)) := by
  let Q := openCube z r
  let I := ShellSequence d × Set.Ioi (0 : ℝ) × ScalarL2 Q
  let N := fun j : ShellSequence d => if adjoint then ShellField.negateSequence j else j
  have hN : Measurable N := by
    cases adjoint
    · exact measurable_id
    · exact ShellField.measurable_negateSequence
  let F (j : ShellSequence d) : I := (N j, t, f)
  have hF : Measurable F := hN.prodMk (measurable_const (a := (t, f)))
  let G (p : I) := killedResolventOnSamples hg p.1 z r p.2.1.property lam.property.le p.2.2
  have hG : Measurable G := killedResolventOnSamples_measurable hg z r lam.property.le
  change Measurable ((toL2 (U := Q)) ∘ G ∘ F)
  exact (toL2 (U := Q)).continuous.measurable.comp (hG.comp hF)

/-- The annealed norm for a single resolvent decays with exponent
`kappa / (2 (d + 1))`. The two signs use the same constant. -/
theorem strongrate_single_rate (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ kappa : ℝ, Common.isResolventRateExponent d cstar kappa →
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0) (lam : Set.Ioi (0 : ℝ)),
        ∃ C : ℝ, 0 < C ∧ ∀ (P : ProbabilityMeasure (ShellSequence d)),
          ShellLaw d gamma cstar P →
          let z : Vec d := 0
          let Q := openCube z 3
          ∀ (adjoint : Bool) (f : KilledBoundedLoad Q) (mu nu : Set.Ioi (0 : ℝ)),
            (mu : ℝ) ≤ nu → (nu : ℝ) ≤ 1 →
            let R := fun t (j : ShellSequence d) =>
              toL2 (killedResolventOnSamples ⟨hg, hsmall.trans hcap⟩
                (if adjoint then ShellField.negateSequence j else j) z 3 t.property lam.property.le f.1)
            let w := fun j => ‖R mu j - R nu j‖
            AEMeasurable w P.toMeasure ∧
              eLpNorm w 2 P.toMeasure ≤ ENNReal.ofReal (C * (nu : ℝ) ^ (kappa / (2 * ((d : ℝ) + 1)))) *
                eLpNorm f.1 ∞ (volume.restrict Q) := by
  intro kappa hk
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨CH, gh, hCH, hgh, hghcap, hholder⟩ := holderMomentsStmt_cond d cstar hd hcstar
  obtain ⟨gp, hgp, _, hpair⟩ := strongRateSignedPairingStmt_cond d cstar hd hcstar kappa hk
  let gamma0 := min gh gp
  have hgh' : gamma0 ≤ gh := min_le_left _ _
  have hgp' : gamma0 ≤ gp := min_le_right _ _
  refine ⟨gamma0, lt_min hgh hgp, hgh'.trans hghcap, ?_⟩
  intro gamma hg hsmall lam
  have hgam : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg, (hsmall.trans hgh').trans hghcap⟩
  obtain ⟨CP, hCP, hp⟩ := hpair gamma hg (hsmall.trans hgp') 1 lam
  let T := originCube d 1
  let D := Real.sqrt (d : ℝ) * cubeVolume T
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (cubeVolume_pos T).le
  let L := (lam : ℝ)⁻¹
  have hL : 0 < L := inv_pos.mpr lam.property
  let E := 2 * (CH * (1 + L))
  have hE : 0 < E := by positivity
  let B := D * E ^ 2 + 2 * L * (((3 : ℝ) ^ d) ^ 2 * CP)
  have hB : 0 < B := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  refine ⟨Real.sqrt B, Real.sqrt_pos.mpr hB, ?_⟩
  intro P hP z Q adjoint f mu nu hmunu hnu R w
  let A := (eLpNorm f.1 ∞ (volume.restrict Q)).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hmule : (mu : ℝ) ≤ 1 := hmunu.trans hnu
  obtain ⟨Hμ, hHμ, hHμ1, hHμN, hHμbd⟩ := hholder gamma hg (hsmall.trans hgh') P hP mu lam hmule
  obtain ⟨Hν, hHν, hHν1, hHνN, hHνbd⟩ := hholder gamma hg (hsmall.trans hgh') P hP nu lam hnu
  let H := Hμ + Hν
  have hHm : Measurable H := hHμ.add hHν
  have hHN : eLpNorm H 2 P.toMeasure ≤ ENNReal.ofReal E := by
    refine (eLpNorm_add_le (f := Hμ) (g := Hν) (μ := P.toMeasure) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    have h1 := (strongrate_eLpNorm_two_le (f := Hμ) (P := P.toMeasure) hd).trans hHμN
    have h2 := (strongrate_eLpNorm_two_le (f := Hν) (P := P.toMeasure) hd).trans hHνN
    exact (add_le_add h1 h2).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
  obtain ⟨n, hn, hside, hmesh⟩ := exists_strongrate_single_scale d hk.1 nu.property hnu
  let m := (1 - n).toNat
  let S := descendantsAtDepth T m
  have hgeom := strongrate_unitCells_scale d n hn
  have hq : Q = openCubeSet T := strongrate_unitCube_eq d
  let : IsFiniteMeasure (volume.restrict Q) := (killed_openCube_domain z 3).isFiniteMeasure_restrict_volume
  let e (i : Homogenization.TriadicCube d) : KilledBoundedLoad Q := by
    let he := strongrate_indicator_eLpNorm (Q := Q) (measurableSet_openCubeSet i)
      (measure_ne_top (volume.restrict Q) (openCubeSet i))
    exact ⟨_, he.1⟩
  let G (i : Homogenization.TriadicCube d) (j : ShellSequence d) :=
    |inner ℝ (e i).1 (R mu j - R nu j)|
  have hG (i : Homogenization.TriadicCube d) :
      AEMeasurable (G i) P.toMeasure ∧
      (∫⁻ j, ENNReal.ofReal (G i j) ∂P.toMeasure) ≤
        ENNReal.ofReal (CP * (nu : ℝ) ^ kappa * A) := by
    obtain ⟨hm, hb⟩ := strongrate_pairing_only _ P adjoint 1 lam kappa CP
      (hp P hP adjoint) 3 (pow_one (3 : ℝ)).symm f (e i) mu nu hmunu hnu
    refine ⟨hm, hb.trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    have hei := (strongrate_indicator_eLpNorm (Q := Q) (measurableSet_openCubeSet i)
      (measure_ne_top (volume.restrict Q) (openCubeSet i))).2
    have hEi := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hei
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hCP.le (Real.rpow_nonneg nu.property.le _)) hA)
      (by simpa only [ENNReal.toReal_one] using hEi)
  have hRm (t : Set.Ioi (0 : ℝ)) : Measurable (R t) :=
    strongrate_single_measurable hgam z 3 adjoint t lam f.1
  have hwM : Measurable w := ((hRm mu).sub (hRm nu)).norm
  refine ⟨hwM.aemeasurable, ?_⟩
  have henergy : ∀ᵐ j ∂P.toMeasure, w j ^ 2 ≤
      (D * (3 : ℝ) ^ n * A ^ 2) * H j ^ 2 + (2 * L * A) * ∑ i ∈ S, G i j := by
    filter_upwards [hHμbd, hHνbd] with j hjμ hjν
    obtain ⟨hj, hμ⟩ := hjμ
    obtain ⟨_, hν⟩ := hjν
    let j' : OmegaReg d gamma := if adjoint then killedNegateSample ⟨j, hj⟩ else ⟨j, hj⟩
    have hR (t : Set.Ioi (0 : ℝ)) : R t j =
        toL2 (killedResolvent hgam j' z 3 t.property lam.property.le f.1) := by
      have hcoe : (j' : ShellSequence d) = if adjoint then ShellField.negateSequence j else j := by
        cases adjoint <;> rfl
      change toL2 (killedResolventOnSamples hgam _ z 3 t.property lam.property.le f.1) = _
      rw [← hcoe]
      unfold killedResolventOnSamples
      rw [dite_eq_left j'.2]
    have hh (t : Set.Ioi (0 : ℝ)) (J : ℝ)
        (ht : t = mu ∧ J = Hμ j ∨ t = nu ∧ J = Hν j) :
        let v := killedResolventRep hd hgam j' z zero_lt_three t.property lam.property.le f.1 f.2
        Pairing.pairingHolderSeminormOn (closure Q) (1 / 2)
          (Pairing.pairingClosedMapExtension v) ≤ ENNReal.ofReal J * eLpNorm f.1 ∞ (volume.restrict Q) := by
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (le_add_of_nonneg_left zero_le).trans (hμ adjoint f)
      · exact (le_add_of_nonneg_left zero_le).trans (hν adjoint f)
    have h := strongrate_single_sample_sq hd hgam j' mu nu lam f m
      (zero_le_one.trans (hHμ1 j)) (zero_le_one.trans (hHν1 j)) hh
    dsimp only at h
    rw [← hR mu, ← hR nu, hgeom.1] at h
    change ‖R mu j - R nu j‖ ^ 2 ≤ _
    refine h.trans_eq ?_
    have hsum : ∑ i ∈ S, |∫ x in openCubeSet i, (R mu j - R nu j) x| = ∑ i ∈ S, G i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      exact (strongrate_inner_indicator (measurableSet_openCubeSet i)
        (hq ▸ openCubeSet_subset_of_mem_descendantsAtDepth hi)
        (measure_ne_top (volume.restrict Q) (openCubeSet i)) _).symm
    rw [hsum]
    dsimp only [D, H, Pi.add_apply]
    ring
  have hInt := strongrate_lintegral_sq_le_sum (S := S) (f := w) (H := H) (e := G)
    (a := D * (3 : ℝ) ^ n * A ^ 2) (b := 2 * L * A) (by positivity) (by positivity)
    hHm (fun i _ => (hG i).1) (Eventually.of_forall fun j i _ => abs_nonneg _) henergy
  have hSum : (∑ i ∈ S, ∫⁻ j, ENNReal.ofReal (G i j) ∂P.toMeasure) ≤
      ENNReal.ofReal (((3 : ℝ) ^ d * (3 : ℝ) ^ (-(d : ℤ) * n)) * (CP * (nu : ℝ) ^ kappa * A)) := by
    refine (Finset.sum_le_sum (fun i _ => (hG i).2)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      hgeom.2]
  let a := kappa / ((d : ℝ) + 1)
  have hbase : 0 ≤ (nu : ℝ) ^ a := Real.rpow_nonneg nu.property.le a
  have hcoef1 : D * (3 : ℝ) ^ n * A ^ 2 * E ^ 2 ≤ D * E ^ 2 * (nu : ℝ) ^ a * A ^ 2 := by
    convert mul_le_mul_of_nonneg_left hside (show 0 ≤ D * A ^ 2 * E ^ 2 by positivity) using 1 <;> ring
  have hcoef2 : 2 * L * A * ((3 : ℝ) ^ d * (3 : ℝ) ^ (-(d : ℤ) * n) *
        (CP * (nu : ℝ) ^ kappa * A)) ≤
      (2 * L * (((3 : ℝ) ^ d) ^ 2 * CP)) * (nu : ℝ) ^ a * A ^ 2 := by
    calc
      _ = (2 * L * CP * A ^ 2) * ((3 : ℝ) ^ d * ((3 : ℝ) ^ (-(d : ℤ) * n) * (nu : ℝ) ^ kappa)) := by ring
      _ ≤ (2 * L * CP * A ^ 2) * ((3 : ℝ) ^ d * ((3 : ℝ) ^ d * (nu : ℝ) ^ a)) := by
        -- The cell count includes the factor from parent level one.
        gcongr
      _ = _ := by ring
  have hInt' : (∫⁻ j, ENNReal.ofReal (w j ^ 2) ∂P.toMeasure) ≤
      ENNReal.ofReal (B * (nu : ℝ) ^ a * A ^ 2) := by
    refine hInt.trans ((add_le_add (mul_le_mul_right (pow_le_pow_left' hHN 2) _)
      (mul_le_mul_right hSum _)).trans ?_)
    rw [← ENNReal.ofReal_pow hE.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine (add_le_add (ENNReal.ofReal_le_ofReal hcoef1) (ENNReal.ofReal_le_ofReal hcoef2)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [B]
    ring
  have hbscale : kappa / (2 * ((d : ℝ) + 1)) = a / 2 := by
    dsimp only [a]
    rw [div_div, mul_comm 2]
  have hrp : 0 ≤ (nu : ℝ) ^ (a / 2) := Real.rpow_nonneg nu.property.le _
  have hroot : 0 ≤ Real.sqrt B * (nu : ℝ) ^ (a / 2) := mul_nonneg (Real.sqrt_nonneg _) hrp
  rw [hbscale, ← ENNReal.ofReal_toReal f.2.eLpNorm_ne_top, ← ENNReal.ofReal_mul hroot]
  apply strongrate_eLpNorm_two_le_of_sq hwM.aestronglyMeasurable (mul_nonneg hroot hA)
  convert hInt' using 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hB.le, ← Real.rpow_mul_natCast nu.property.le]
  congr 3
  ring

end SpontaneousStochasticity.Strongrate
