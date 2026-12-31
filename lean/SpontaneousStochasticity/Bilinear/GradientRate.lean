module

public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import SpontaneousStochasticity.Interfaces.Iterate
public import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Bilinear.BoundaryExpectation
import SpontaneousStochasticity.Bilinear.CoarseCase
import SpontaneousStochasticity.Bilinear.InteriorExpectation
import SpontaneousStochasticity.Bilinear.Partition
import SpontaneousStochasticity.Bilinear.SpatialSplit
import SpontaneousStochasticity.Bilinear.WeightedPairing
import SpontaneousStochasticity.CutoffRegularity.Regularity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The annealed signed gradient pairing -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Frozen.Assumptions Homogenization Interfaces MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal

/-- Assemble the coarse case or the finite interior and boundary split.
The hypothesis supplies `e.rate.iterate`. -/
theorem bilinear_gradient_rate_cond (h_iterate : Iterate.rateIterateStmt)
    (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d + 1) (hcs : 0 < cstar) :
    ∃ κ₁ gamma0 : ℝ, 0 < κ₁ ∧ 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ gamma0) (M : ℕ+) (lam : Ioi (0 : ℝ)),
        ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence (d + 1))), ShellLaw (d + 1) γ cstar P →
            ∀ (ν : Ioi (0 : ℝ)), (ν : ℝ) ≤ 1 →
            let R := (3 : ℝ) ^ (M : ℕ)
            let Q := (triadicCube (d + 1) M : Set (Vec (d + 1)))
            let Z := fun (j : ShellSequence (d + 1)) (h : ScalarL2 Q) =>
              killedResolventOnSamples ⟨hγ, hsmall.trans hcap⟩ j 0 R ν.property lam.property.le h
            ∀ (f g : ScalarL2 Q), MemLp f ∞ (volume.restrict Q) → MemLp g ∞ (volume.restrict Q) →
              (∫⁻ j, ENNReal.ofReal |(ν : ℝ) *
                inner ℝ (gradient (Z (ShellField.negateSequence j) g)) (gradient (Z j f))|
                  ∂P.toMeasure) ≤
                ENNReal.ofReal (C * (ν : ℝ) ^ (κ₁ / 8) * lpNorm f ∞ (volume.restrict Q) *
                  lpNorm g ∞ (volume.restrict Q)) := by
  obtain ⟨kC, C1, Creg, gR, hkC, hC1, hCreg, hgR, hgRcap, hβ, hR⟩ :=
    CutoffRegularity.cutoff_regularity (d + 1) cstar hcs
  have hreg : Common.isCutoffPairingRegularityConstant (d + 1) cstar Creg :=
    ⟨kC, C1, gR, hkC, hC1, hCreg, hgR, hgRcap, hβ, hR⟩
  obtain ⟨κ₁, gI, hκ₁, hgI, hgIcap, hI⟩ :=
    bilinear_interior_majorant_cond h_iterate (d + 1) cstar Creg hd hcs hreg
  obtain ⟨gB, hgB, _, hB⟩ := bilinear_boundary_majorant d hd cstar Creg hcs hreg hκ₁
  obtain ⟨K, hK, ψ, _, _, _, hψ, _, hpart⟩ := bilinear_interior_partition (d + 1)
  let gamma0 := min gI gB
  have hi : gamma0 ≤ gI := min_le_left _ _
  have hb : gamma0 ≤ gB := min_le_right _ _
  have hcap : gamma0 ≤ 1 / 32 := hi.trans hgIcap
  refine ⟨κ₁, gamma0, hκ₁, lt_min hgI hgB, hcap, ?_⟩
  intro γ hγ hsmall M lam
  let hg := And.intro hγ (hsmall.trans hcap)
  obtain ⟨CI, hCI, hinterior⟩ := hI γ hγ (hsmall.trans hi) M lam
  obtain ⟨CB, hCB, hboundary⟩ := hB γ hγ (hsmall.trans hb) M lam
  let R := (3 : ℝ) ^ (M : ℕ)
  let Q := openCube (0 : Vec (d + 1)) R
  let V := (volume Q).toReal
  let CC := 27 * (V / (4 * lam : ℝ))
  let C := CC + CB + CI * K
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hlam : 0 < (lam : ℝ) := lam.property
  have hCC : 0 ≤ CC := by dsimp only [CC]; positivity
  have hCI' : 0 ≤ CI * K := by positivity
  refine ⟨C, add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hCC hCB) hCI', ?_⟩
  intro P hP ν hν₁ _ _ S f g hf hg'
  let n := (M : ℤ) - ⌊(κ₁ / 4) * Real.logb 3 (ν : ℝ)⁻¹⌋
  let a := (3 : ℝ) ^ n
  let F := lpNorm f ∞ (volume.restrict Q)
  let G := lpNorm g ∞ (volume.restrict Q)
  let t := (ν : ℝ) ^ (κ₁ / 8)
  have ht : 0 ≤ t := Real.rpow_nonneg ν.property.le _
  have hF₀ : 0 ≤ F := lpNorm_nonneg
  have hG₀ : 0 ≤ G := lpNorm_nonneg
  by_cases hn : 6 ≤ (M : ℤ) - n
  swap
  · have hc := bilinear_coarse_case hg P hκ₁ (M : ℕ) ν lam hν₁ (lt_of_not_ge hn) f g hf hg'
    change (∫⁻ j, ENNReal.ofReal |(ν : ℝ) *
        inner ℝ (gradient (S (ShellField.negateSequence j) g)) (gradient (S j f))| ∂P.toMeasure) ≤
      ENNReal.ofReal (CC * t * (eLpNorm f ∞ (volume.restrict Q)).toReal *
        (eLpNorm g ∞ (volume.restrict Q)).toReal) at hc
    rw [toReal_eLpNorm, toReal_eLpNorm] at hc
    have hcc : CC ≤ C := by dsimp only [C]; linarith only [hCB, hCI']
    exact hc.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcc ht) hF₀) hG₀))
  let core := openCube (0 : Vec (d + 1)) (R - 18 * a)
  let H := Q \ core
  let z (k : Fin (d + 1) → ℤ) : Vec (d + 1) := fun i => a / 3 * (k i : ℝ)
  let χ (k : Fin (d + 1) → ℤ) (x : Vec (d + 1)) :=
    ((2 : ℝ) ^ (d + 1))⁻¹ * ψ (a⁻¹ • (x - z k))
  let Qk (k : Fin (d + 1) → ℤ) := openCube (z k) a
  obtain ⟨_, hχ, Z, hZ, hsum, hcore⟩ := hpart n R
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hsub (k) (hk : k ∈ Z) : Qk k ⊆ Q := by
    refine Subset.trans ?_ ((hZ k).mp hk)
    dsimp only [Qk]
    rw [Classical.openCube_eq_supBall _ ha, Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball (by linarith only [ha])
  let w (x : Vec (d + 1)) := 1 - ∑ k ∈ Z, χ k x
  have hw : Measurable w := measurable_const.sub
    (Finset.measurable_sum _ fun k _ => (hχ k).1.continuous.measurable)
  have hw01 (x) (_ : x ∈ H) : 0 ≤ w x ∧ w x ≤ 1 :=
    ⟨sub_nonneg.mpr (hsum x), sub_le_self _ (Finset.sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (hψ _).1)⟩
  obtain ⟨YB, hYBm, hYBae, hYB⟩ :=
    hboundary P hP ν hν₁ hn f g hf hg' w hw hw01
  let p (j : ShellSequence (d + 1)) (x : Vec (d + 1)) :=
    (ν : ℝ) * inner ℝ (gradient (S j f) x) (gradient (S (ShellField.negateSequence j) g) x)
  let I (k : Fin (d + 1) → ℤ) (j : ShellSequence (d + 1)) :=
    ∫ x in Qk k, χ k x * p j x
  let J (j : ShellSequence (d + 1)) := ∫ x in H, w x * p j x
  obtain ⟨YI, hYIm, hYIae, hYI⟩ := hinterior P hP ν hν₁ hn f g hf hg'
    Z χ K hK.le (fun k hk => (hZ k).mp hk) (fun k _ => hχ k)
  have hrate : (ν : ℝ) ^ (κ₁ / 2) ≤ t :=
    Real.rpow_le_rpow_of_exponent_ge ν.property hν₁ (by linarith only [hκ₁])
  have hYI' : (∫⁻ j, YI j ∂P.toMeasure) ≤ ENNReal.ofReal (CI * K * t * F * G) :=
    hYI.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hCI') hF₀) hG₀))
  have hsplit (j) : (ν : ℝ) * inner ℝ (gradient (S (ShellField.negateSequence j) g))
      (gradient (S j f)) = J j + ∑ k ∈ Z, I k j := by
    have hp := (bilinear_weighted_pairing_le (H := ∅) MeasurableSet.empty (empty_subset Q)
      ν.property.le (gradient (S j f)) (gradient (S (ShellField.negateSequence j) g))
      (w := 0) measurable_const (by simp)).1
    rw [real_inner_comm, L2.inner_def, ← integral_const_mul]
    exact bilinear_spatial_split n Z χ (p j) hp
      (fun k hk => ⟨(hχ k).1.continuous.measurable,
        (hχ k).2.1.exists_bound_of_continuous (hχ k).1.continuous, (hχ k).2.2.1, hsub k hk⟩)
      hcore
  refine (lintegral_mono_ae (g := fun j => YB j + YI j) ?_).trans ?_
  · filter_upwards [hYBae, hYIae] with j hjB hjI
    rw [hsplit]
    refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact add_le_add hjB hjI
  · rw [lintegral_add_left hYBm]
    refine (add_le_add hYB hYI').trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change CB * t * F * G + CI * K * t * F * G ≤ C * t * F * G
    have hcc : 0 ≤ CC * t * F * G := by positivity
    dsimp only [C]
    nlinarith only [hcc]

end SpontaneousStochasticity.Bilinear
