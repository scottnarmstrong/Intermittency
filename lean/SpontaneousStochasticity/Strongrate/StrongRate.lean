module

public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Strongrate.SingleRate
import SpontaneousStochasticity.Strongrate.IteratedBounds
import SpontaneousStochasticity.Strongrate.HolderMoments
import SpontaneousStochasticity.Strongrate.AnnealedNorm
import SpontaneousStochasticity.Strongrate.AnnealedStep
import SpontaneousStochasticity.Strongrate.RateScales
import SpontaneousStochasticity.Strongrate.UnitCells
import SpontaneousStochasticity.Strongrate.CellTests
import SpontaneousStochasticity.Strongrate.SampleBounds
import Mathlib.Basic.ENNReal.BigOperators

/-! # The strong annealed rate for iterated killed resolvents -/

public section

namespace SpontaneousStochasticity.Strongrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter
open Resolvent DivergenceFormProcess.Form ZeroTraceSobolev
open Interfaces
open scoped ENNReal BigOperators

private theorem strongrate_single_exponent_eq (d : ℕ) (kappa : ℝ) :
    kappa / (2 * ((d : ℝ) + 1)) =
      (2 * (d : ℝ) + 1) * Interfaces.Strongrate.strongRateExponent d kappa := by
  unfold Interfaces.Strongrate.strongRateExponent
  have hd : 0 < (2 : ℝ) * d + 1 := by positivity
  field_simp [hd.ne']

private theorem strongrate_fin_prod_load {d k : ℕ} {Q : Set (Vec d)}
    (f : Fin k → KilledBoundedLoad Q) :
    ENNReal.ofReal (∏ i, (eLpNorm (f i).1 ∞ (volume.restrict Q)).toReal) =
      ∏ i, eLpNorm (f i).1 ∞ (volume.restrict Q) := by
  rw [← ENNReal.toReal_prod]
  exact ENNReal.ofReal_toReal (ENNReal.prod_ne_top fun i _ => (f i).2.eLpNorm_ne_top)

private theorem strongrate_scale_oscillation {D s r : ℝ} (hD : 0 ≤ D)
    (h : s ^ (1 / 2 : ℝ) ≤ r) :
    Real.sqrt (D * s) ≤ Real.sqrt D * r := by
  rw [Real.sqrt_mul hD, Real.sqrt_eq_rpow s]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

private theorem strongrate_combine_induction {x y z : ℝ≥0∞}
    {L J A W F D r CH CI CS N : ℝ}
    (hL : 0 ≤ L) (hJ : 0 ≤ J) (hA : 0 ≤ A) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hCH : 0 ≤ CH) (hCI : 0 ≤ CI) (hCS : 0 ≤ CS)
    (hx : x ≤ ENNReal.ofReal (CI * r * F))
    (hy : y ≤ ENNReal.ofReal (N ^ 2 * CS * r * A))
    (hz : z ≤ ENNReal.ofReal (CH * (1 + J))) :
    ENNReal.ofReal (L * A) * x + ENNReal.ofReal (J * (W * F)) * y +
      ENNReal.ofReal (2 * L * A * D * r * (W * F)) * z ≤
    ENNReal.ofReal ((L * CI + J * W * N ^ 2 * CS + 2 * L * D * W * (CH * (1 + J))) *
      r * A * F) := by
  refine (add_le_add (add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _))
    (mul_le_mul_right hz _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The iterated annealed strong rate. The only rate input is the forward
admissibility of `kappa` already quantified in this statement, from `p.rate`(ii). Both signs and all
data use one constant at the given discounts. -/
theorem strongRateStmt_cond : Interfaces.Strongrate.strongRateStmt := by
  intro d cstar hd hcstar kappa hk
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨gh, hgh, hghcap, hsingle⟩ := strongrate_single_rate d cstar hd hcstar kappa hk
  obtain ⟨CH, gr, hCH, hgr, hgrcap, hholder⟩ := holderMomentsStmt_cond d cstar hd hcstar
  let gamma0 := min gh gr
  have hgh' : gamma0 ≤ gh := min_le_left _ _
  have hgr' : gamma0 ≤ gr := min_le_right _ _
  refine ⟨gamma0, lt_min hgh hgr, hgh'.trans hghcap, ?_⟩
  intro gamma hg hsmall k
  let hgam : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg, (hsmall.trans hgh').trans hghcap⟩
  let beta := Interfaces.Strongrate.strongRateExponent d kappa
  have hbeta : 0 < beta := by
    have := hk.1
    dsimp [beta, Interfaces.Strongrate.strongRateExponent]
    positivity
  induction k with
  | zero =>
    intro lam discounts
    obtain ⟨C, hC, hsingle⟩ := hsingle gamma hg (hsmall.trans hgh') lam
    refine ⟨C, hC, ?_⟩
    intro P hP z Q adjoint f data mu nu hmn hnu tail U w
    have ht : tail = [] := List.ofFn_zero
    have hw : w = fun j =>
        ‖toL2 (killedResolventOnSamples hgam (if adjoint then ShellField.negateSequence j else j)
            z 3 mu.property lam.property.le f.1) -
          toL2 (killedResolventOnSamples hgam (if adjoint then ShellField.negateSequence j else j)
            z 3 nu.property lam.property.le f.1)‖ := by
      funext j
      simp only [w, U, ht]
      rw [strongrate_iterated_nil hgam _ z 3 mu lam f,
        strongrate_iterated_nil hgam _ z 3 nu lam f]
    rw [hw]
    obtain ⟨hm, hh⟩ := hsingle P hP adjoint f mu nu hmn hnu
    refine ⟨hm, hh.trans ?_⟩
    rw [Fin.prod_univ_zero, mul_one]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow_of_exponent_ge nu.property hnu
    rw [strongrate_single_exponent_eq]
    exact le_mul_of_one_le_left hbeta.le (le_add_of_nonneg_left (by positivity))
  | succ k ih =>
    intro lam discounts
    let discount := discounts 0
    let discounts' := fun i : Fin k => discounts i.succ
    obtain ⟨CI, hCI, hinner⟩ := ih discount discounts'
    obtain ⟨CS, hCS, hsingle'⟩ := hsingle gamma hg (hsmall.trans hgh') lam
    let L := (lam : ℝ)⁻¹
    let J := (discount : ℝ)⁻¹
    let W := ∏ i : Fin k, ((discounts' i : ℝ))⁻¹
    let T := originCube d 1
    let D := Real.sqrt (Real.sqrt (d : ℝ) * cubeVolume T)
    have hL : 0 < L := inv_pos.mpr lam.property
    have hJ : 0 < J := inv_pos.mpr discount.property
    have hW : 0 ≤ W := Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (discounts' i).property.le)
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    let C₁ := L * CI
    let C₂ := J * W * ((3 : ℝ) ^ d) ^ 2 * CS
    let C₃ := 2 * L * D * W * (CH * (1 + J))
    have hC₁ : 0 < C₁ := mul_pos hL hCI
    have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
    refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
    intro P hP z Q adjoint f data mu nu hmn hnu tail U w
    let g := data 0
    let data' := fun i : Fin k => data i.succ
    let tail' := List.ofFn fun i => (discounts' i, data' i)
    have ht : tail = (discount, g) :: tail' := List.ofFn_succ
    let U' (t : Set.Ioi (0 : ℝ)) (j : ShellSequence d) :=
      toL2 (killedIteratedResolventOnSamples hgam
        (if adjoint then ShellField.negateSequence j else j) z 3 t discount g tail')
    let w' := fun j => ‖U' mu j - U' nu j‖
    have hwM : Measurable w := ((strongrate_measurable_iterated hgam z 3 adjoint mu lam f tail).sub
      (strongrate_measurable_iterated hgam z 3 adjoint nu lam f tail)).norm
    refine ⟨hwM.aemeasurable, ?_⟩
    let A (b : KilledBoundedLoad Q) := (eLpNorm b.1 ∞ (volume.restrict Q)).toReal
    let F := A g * ∏ i : Fin k, A (data' i)
    have hA (b : KilledBoundedLoad Q) : 0 ≤ A b := ENNReal.toReal_nonneg
    have hF : 0 ≤ F := mul_nonneg (hA g) (Finset.prod_nonneg fun i _ => hA (data' i))
    have hWeight : A g * (tail'.map fun p => (p.1 : ℝ)⁻¹ * A p.2).prod = W * F := by
      rw [show tail' = List.ofFn (fun i => (discounts' i, data' i)) from rfl, List.map_ofFn,
        List.prod_ofFn]
      change A g * (∏ i : Fin k, ((discounts' i : ℝ))⁻¹ * A (data' i)) = W * F
      rw [Finset.prod_mul_distrib]
      dsimp only [W, F]
      ring
    have hF' : ENNReal.ofReal F = eLpNorm g.1 ∞ (volume.restrict Q) *
        ∏ i : Fin k, eLpNorm (data' i).1 ∞ (volume.restrict Q) := by
      rw [ENNReal.ofReal_mul (hA g), ENNReal.ofReal_toReal g.2.eLpNorm_ne_top,
        strongrate_fin_prod_load]
    let r := (nu : ℝ) ^ beta
    have hr : 0 ≤ r := Real.rpow_nonneg nu.property.le _
    have hI : eLpNorm w' 2 P.toMeasure ≤ ENNReal.ofReal (CI * r * F) := by
      obtain ⟨_, h⟩ := hinner P hP adjoint g data' mu nu hmn hnu
      rw [ENNReal.ofReal_mul (mul_nonneg hCI.le hr), hF', ← mul_assoc]
      exact h
    obtain ⟨H, hH, hHone, hHmom, hHbd⟩ :=
      hholder gamma hg (hsmall.trans hgr') P hP nu discount hnu
    have hH2 := (strongrate_eLpNorm_two_le (f := H) (P := P.toMeasure) hd).trans hHmom
    obtain ⟨n, hn, hside, hmesh⟩ := exists_strongrate_induction_scale d hk.1 nu.property hnu
    let m := (1 - n).toNat
    let S := descendantsAtDepth T m
    have hgeom := strongrate_unitCells_scale d n hn
    let : IsFiniteMeasure (volume.restrict Q) := (killed_openCube_domain z 3).isFiniteMeasure_restrict_volume
    let e (i : Homogenization.TriadicCube d) : KilledBoundedLoad Q := by
      let h := strongrate_indicator_eLpNorm (Q := Q) (measurableSet_openCubeSet i)
        (measure_ne_top (volume.restrict Q) (openCubeSet i))
      exact ⟨_, h.1⟩
    let b := fun i => killedLoadProduct f (e i)
    let G (i : Homogenization.TriadicCube d) (j : ShellSequence d) :=
      let j' := if adjoint then ShellField.negateSequence j else j
      ‖toL2 (killedResolventOnSamples hgam j' z 3 mu.property lam.property.le (b i).1) -
        toL2 (killedResolventOnSamples hgam j' z 3 nu.property lam.property.le (b i).1)‖
    let p := (nu : ℝ) ^ ((2 * (d : ℝ) + 1) * beta)
    have hp : 0 ≤ p := Real.rpow_nonneg nu.property.le _
    have hG (i : Homogenization.TriadicCube d) :
        eLpNorm (G i) 2 P.toMeasure ≤ ENNReal.ofReal (CS * p * A f) := by
      obtain ⟨_, hh⟩ := hsingle' P hP adjoint (b i) mu nu hmn hnu
      have hei := (strongrate_indicator_eLpNorm (Q := Q) (measurableSet_openCubeSet i)
        (measure_ne_top (volume.restrict Q) (openCubeSet i))).2
      have hE : A (e i) ≤ 1 := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hei
      have hbf := (strongrate_load_product_bound f (e i)).trans
        (mul_le_of_le_one_right (hA f) hE)
      have hh' : eLpNorm (G i) 2 P.toMeasure ≤
          ENNReal.ofReal (CS * p) * eLpNorm (b i).1 ∞ (volume.restrict Q) := by
        simpa only [strongrate_single_exponent_eq] using hh
      refine hh'.trans ?_
      rw [← ENNReal.ofReal_toReal (b i).2.eLpNorm_ne_top, ← ENNReal.ofReal_mul (mul_nonneg hCS.le hp)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbf (mul_nonneg hCS.le hp))
    have hGsum : (∑ i ∈ S, eLpNorm (G i) 2 P.toMeasure) ≤
        ENNReal.ofReal (((3 : ℝ) ^ d) ^ 2 * CS * r * A f) := by
      refine (Finset.sum_le_sum fun i _ => hG i).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        hgeom.2]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = ((3 : ℝ) ^ d * CS * A f) * ((3 : ℝ) ^ (-(d : ℤ) * n) * p) := by ring
        _ ≤ ((3 : ℝ) ^ d * CS * A f) * ((3 : ℝ) ^ d * r) :=
          mul_le_mul_of_nonneg_left hmesh (by positivity)
        _ = _ := by ring
    let a := L * A f
    let c := J * (W * F)
    let q := 2 * L * A f * D * r * (W * F)
    have ha : 0 ≤ a := mul_nonneg hL.le (hA f)
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    have hq : 0 ≤ q := by dsimp only [q]; positivity
    have hpoint : ∀ᵐ j ∂P.toMeasure, ‖w j‖ ≤ a * w' j + c * ∑ i ∈ S, G i j + q * H j := by
      filter_upwards [hHbd] with j hj
      obtain ⟨hj, hhold⟩ := hj
      let j₀ : OmegaReg d gamma := ⟨j, hj⟩
      let j' := if adjoint then killedNegateSample j₀ else j₀
      have hhold' :
          let Q := openCube (0 : Vec d) 3
          let b := killedIteratedLoad hgam j' 0 3 nu g tail'
          let v := killedResolventRep hd hgam j' 0 zero_lt_three nu.property discount.property.le b.1 b.2
          Pairing.pairingHolderSeminormOn (closure Q) (1 / 2) (Pairing.pairingClosedMapExtension v) ≤
            ENNReal.ofReal (H j) * eLpNorm b.1 ∞ (volume.restrict Q) :=
        (le_add_of_nonneg_left zero_le).trans (hhold adjoint (killedIteratedLoad hgam j' 0 3 nu g tail'))
      have hs := strongrate_iterated_pathwise hd hgam j' mu nu lam discount f g tail' m
        (zero_le_one.trans (hHone j)) hhold'
      have hU (t : Set.Ioi (0 : ℝ)) : U t j =
          toL2 (killedIteratedResolvent hgam j' z 3 t lam f ((discount, g) :: tail')) := by
        dsimp only [U]
        rw [ht, strongrate_iterated_on_regular hgam j₀]
      have hU' (t : Set.Ioi (0 : ℝ)) : U' t j =
          toL2 (killedIteratedResolvent hgam j' z 3 t discount g tail') :=
        congrArg toL2 (strongrate_iterated_on_regular hgam j₀ z 3 adjoint t discount g tail')
      have hR (t : Set.Ioi (0 : ℝ)) (i : Homogenization.TriadicCube d) :
          toL2 (killedResolventOnSamples hgam (if adjoint then ShellField.negateSequence j else j)
            z 3 t.property lam.property.le (b i).1) =
            toL2 (killedResolvent hgam j' z 3 t.property lam.property.le (b i).1) := by
        rw [← strongrate_iterated_nil hgam _ z 3 t lam (b i)]
        exact congrArg toL2 (strongrate_iterated_on_regular hgam j₀ z 3 adjoint t lam (b i) [])
      dsimp only at hs
      rw [← hU mu, ← hU nu, ← hU' mu, ← hU' nu, hgeom.1, hWeight] at hs
      have hsum : (∑ i ∈ S, ‖toL2 (killedResolvent hgam j' z 3 mu.property lam.property.le (b i).1) -
          toL2 (killedResolvent hgam j' z 3 nu.property lam.property.le (b i).1)‖) = ∑ i ∈ S, G i j := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [G, hR]
      change w j ≤ a * w' j + c *
          (∑ i ∈ S, ‖toL2 (killedResolvent hgam j' z 3 mu.property lam.property.le (b i).1) -
            toL2 (killedResolvent hgam j' z 3 nu.property lam.property.le (b i).1)‖) +
           (2 * L * A f * Real.sqrt (Real.sqrt (d : ℝ) * (3 : ℝ) ^ n * cubeVolume T) * (W * F)) *
             H j at hs
      rw [hsum] at hs
      have hw0 : 0 ≤ w j := norm_nonneg _
      rw [Real.norm_of_nonneg hw0]
      refine hs.trans (add_le_add le_rfl ?_)
      have hmesh' : Real.sqrt (Real.sqrt (d : ℝ) * (3 : ℝ) ^ n * cubeVolume T) ≤ D * r := by
        rw [show Real.sqrt (d : ℝ) * (3 : ℝ) ^ n * cubeVolume T =
          (Real.sqrt (d : ℝ) * cubeVolume T) * (3 : ℝ) ^ n by ring]
        exact strongrate_scale_oscillation (mul_nonneg (Real.sqrt_nonneg _) (cubeVolume_pos T).le) hside
      have hcoef := mul_le_mul_of_nonneg_left hmesh' (show 0 ≤ 2 * L * A f by positivity)
      have hWF : 0 ≤ W * F := mul_nonneg hW hF
      have hHj : 0 ≤ H j := zero_le_one.trans (hHone j)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hWF) hHj).trans_eq
        (by change _ = (2 * L * A f * D * r * (W * F)) * H j; ring)
    have hh := strongrate_eLpNorm_three_terms S G hwM.aestronglyMeasurable ha hc hq hpoint
    have hfinish : eLpNorm w 2 P.toMeasure ≤ ENNReal.ofReal ((C₁ + C₂ + C₃) * r * A f * F) :=
      hh.trans (strongrate_combine_induction hL.le hJ.le (hA f) hW hF hD hr
        hCH.le hCI.le hCS.le hI hGsum hH2)
    refine hfinish.trans_eq ?_
    have hCr : 0 ≤ (C₁ + C₂ + C₃) * r :=
      mul_nonneg (add_nonneg (add_nonneg hC₁.le hC₂) hC₃) hr
    rw [ENNReal.ofReal_mul (mul_nonneg hCr (hA f)), ENNReal.ofReal_mul hCr]
    rw [show ENNReal.ofReal (A f) = eLpNorm f.1 ∞ (volume.restrict Q) from
      ENNReal.ofReal_toReal f.2.eLpNorm_ne_top]
    rw [Fin.prod_univ_succ, ← hF', mul_assoc]

end SpontaneousStochasticity.Strongrate
