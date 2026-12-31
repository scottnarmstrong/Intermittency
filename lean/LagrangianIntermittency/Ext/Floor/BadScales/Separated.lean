module

public import LagrangianIntermittency.Ext.Floor.BadScales.Local
import LagrangianIntermittency.Ext.Floor.BadScales.Counts
import AnomalousScaling.Prelim.Defs.Seminorms

/-! # The truncated tests at separated scales

The local observations use different cutoffs on separated annuli. Only
the shells below both cutoffs need spatial separation
(`sections/06-floor.tex:195`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Section4.Probability Algsuperdiff.Section5.Percolation
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

private theorem floorBad_separated_annuli (x : Vec d) {k l : ℤ}
    (k₀ : ℕ) (hk₀ : 4 ≤ k₀)
    (hgap : Real.sqrt d < ((3 : ℝ) ^ (k₀ - 3) - 1) / 2)
    (hsep : (k₀ : ℤ) ≤ l - k) :
    SeparatedBy (Real.sqrt d * (3 : ℝ) ^ k)
      (Metric.ball x ((3 : ℝ) ^ k / 2) \ closedCubeAt x (k - 3))
      (Metric.ball x ((3 : ℝ) ^ l / 2) \ closedCubeAt x (l - 3)) := by
  intro y z hy hz
  have hy' : dist y x < (3 : ℝ) ^ k / 2 := Metric.mem_ball.1 hy.1
  have hz' : (3 : ℝ) ^ (l - 3) / 2 < dist z x := by
    have hn := hz.2
    rw [closedCubeAt_eq_closedBall, Metric.mem_closedBall] at hn
    linarith only [lt_of_not_ge hn]
  have hscale : (3 : ℝ) ^ (k₀ - 3) * (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (l - 3) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    apply zpow_le_zpow_right₀ (by norm_num)
    rw [Int.ofNat_sub (by omega)]
    omega
  have hrate := mul_lt_mul_of_pos_right hgap (by positivity : 0 < (3 : ℝ) ^ k)
  have ht := dist_triangle z y x
  rw [dist_comm z y] at ht
  have hn := norm_le_vecNorm (y - z)
  rw [← dist_eq_norm] at hn
  linarith

private def floorBad_annulus (x : Vec d) (I : Finset ℤ) (k : ℤ) : Set (Vec d) :=
  if k ∈ I then Metric.ball x ((3 : ℝ) ^ k / 2) \ closedCubeAt x (k - 3) else ∅

private theorem floorBad_iIndep_annuli (M : ABKModel d)
    (k₀ : ℕ) (hk₀ : 4 ≤ k₀) (hgap : Real.sqrt d < ((3 : ℝ) ^ (k₀ - 3) - 1) / 2)
    (x : Vec d) (I : Finset ℤ)
    (hsep : ∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → (k₀ : ℤ) ≤ |k - k'|) :
    iIndep (fun k : ℤ ↦ Cutoff.cutoffSampleLocalSigma M k (floorBad_annulus x I k))
      (Cutoff.cutoffSampleLaw M).toMeasure := by
  let U : ℤ → Set (Vec d) := floorBad_annulus x I
  have hU (k : ℤ) : MeasurableSet (U k) := by
    dsimp only [U, floorBad_annulus]
    split
    · rw [closedCubeAt_eq_closedBall]
      exact Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    · exact MeasurableSet.empty
  have hj : Pairwise fun k l : ℤ ↦
      SeparatedBy (Real.sqrt d * (3 : ℝ) ^ (min k l)) (U k) (U l) := by
    suffices h : ∀ k l : ℤ, k < l →
        SeparatedBy (Real.sqrt d * (3 : ℝ) ^ (min k l)) (U k) (U l) by
      intro k l hkl
      rcases lt_or_gt_of_ne hkl with hlt | hlt
      · exact h k l hlt
      · simpa only [min_comm] using (h l k hlt).symm
    intro k l hlt
    by_cases hk : k ∈ I <;> by_cases hl : l ∈ I
    · simp only [U, floorBad_annulus, ite_eq_left hk, ite_eq_left hl, min_eq_left hlt.le]
      have h := hsep l hl k hk hlt.ne'
      rw [abs_of_nonneg (by omega : 0 ≤ l - k)] at h
      exact floorBad_separated_annuli x k₀ hk₀ hgap h
    · simp only [U, floorBad_annulus, ite_eq_right hl]
      exact fun _ _ _ hz ↦ False.elim hz
    · simp only [U, floorBad_annulus, ite_eq_right hk]
      exact fun _ _ hy _ ↦ False.elim hy
    · simp only [U, floorBad_annulus, ite_eq_right hk]
      exact fun _ _ hy _ ↦ False.elim hy
  exact iIndep_cutoffSampleLocalSigma_of_varyingLevel M id hU hj

private theorem floorBad_crossing_local (M : ABKModel d) (Cgood δ₀ b₀ γ : ℝ)
    (x : Vec d) (r : ℕ) (hr : 4 ≤ r) (I : Finset ℤ) (k : ℤ) (hk : k ∈ I) :
    MeasurableSet[Cutoff.cutoffSampleLocalSigma M k (floorBad_annulus x I k)]
      {ω | ∃ Γ : List (Site d), IsFloorCrossing r hr Γ ∧ Γ.Nodup ∧
        ({v | v ∈ Γ.tail ∧ ω ∈ (⋃ l, floorBad_site M Cgood δ₀ b₀ γ
          (k - r) r (x + latticePt (k - r - 2) v) l)ᶜ}.ncard : ℝ) < (3 : ℝ) ^ r / 2} := by
  let : MeasurableSpace (Cutoff.CutoffSample d) := Cutoff.cutoffSampleLocalSigma M k (floorBad_annulus x I k)
  apply floorBad_crossing_measurableSet r hr
  intro Γ hΓ v hv
  have hCube := hΓ.closedCubeAt_subset hv x k
  have hU' : closedCubeAt (x + latticePt (k - r - 2) v) (k - r) ⊆ floorBad_annulus x I k := by
    simpa only [floorBad_annulus, ite_eq_left hk] using hCube
  exact (MeasurableSet.iUnion fun l ↦ floorBad_site_measurableSet_local M Cgood δ₀ b₀ γ
    (k - r) k r _ l (by omega) hU').compl

private theorem floorBad_independent_intersection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ℤ) (E : ℤ → Set Ω) (A : ℝ)
    (m : ℤ → MeasurableSpace Ω) (hInd : iIndep m μ)
    (hLocal : ∀ k ∈ S, MeasurableSet[m k] (E k))
    (ht : ∀ k ∈ S, μ (E k) ≤ ENNReal.ofReal (Real.exp (-A))) :
    μ (⋂ k ∈ S, E k) ≤ ENNReal.ofReal (Real.exp (-(A * S.card))) := by
  rw [hInd.meas_biInter hLocal]
  calc
    _ ≤ ∏ _k ∈ S, ENNReal.ofReal (Real.exp (-A)) := Finset.prod_le_prod ht
    _ = _ := by
      rw [Finset.prod_const, ← ENNReal.ofReal_pow (by positivity), ← Real.exp_nat_mul]
      congr 2
      ring

/-- Rarity at each scale and separation yield the bound for the count of
truncated bad scales. -/
theorem floorBad_truncated_count (M : ABKModel d) (Cgood δ₀ b₀ γ : ℝ)
    (k₀ : ℕ) (hk₀ : 4 ≤ k₀) (hgap : Real.sqrt d < ((3 : ℝ) ^ (k₀ - 3) - 1) / 2)
    (x : Vec d) (r : ℕ) (hr : 4 ≤ r) (I : Finset ℤ)
    (hsep : ∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → (k₀ : ℤ) ≤ |k - k'|)
    (A : ℝ) (hA : 0 ≤ A) :
    let G : ℤ → Site d → Set (Cutoff.CutoffSample d) := fun k v ↦
      (⋃ l, floorBad_site M Cgood δ₀ b₀ γ (k - r) r (x + latticePt (k - r - 2) v) l)ᶜ
    let badN : ℤ → Set (Cutoff.CutoffSample d) := fun k ↦
      {ω | ∃ Γ : List (Site d), IsFloorCrossing r hr Γ ∧ Γ.Nodup ∧
        ({v | v ∈ Γ.tail ∧ ω ∈ G k v}.ncard : ℝ) < (3 : ℝ) ^ r / 2}
    let μ := (Cutoff.cutoffSampleLaw M).toMeasure
    let EN := {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ badN k}.ncard : ℝ)}
    (∀ k ∈ I, μ (badN k) ≤ ENNReal.ofReal (Real.exp (-A))) →
      MeasurableSet EN ∧ μ EN ≤ ENNReal.ofReal (Real.exp (-(A / 4 - Real.log 2) * I.card)) := by
  classical
  intro G badN μ EN ht
  have hInd := floorBad_iIndep_annuli M k₀ hk₀ hgap x I hsep
  have hMeasG (k : ℤ) (v : Site d) : MeasurableSet (G k v) := by
    change MeasurableSet (⋃ l, floorBad_site M Cgood δ₀ b₀ γ
      (k - r) r (x + latticePt (k - r - 2) v) l)ᶜ
    exact (MeasurableSet.iUnion fun l ↦ floorBad_site_measurableSet M Cgood δ₀ b₀ γ
      (k - r) r (x + latticePt (k - r - 2) v) l).compl
  have hBorel (k : ℤ) : MeasurableSet (badN k) :=
    floorBad_crossing_measurableSet r hr (G k) fun _ _ v _ ↦ hMeasG k v
  constructor
  · have hm : Measurable (fun ω : Cutoff.CutoffSample d ↦
        ({k | k ∈ I ∧ ω ∈ badN k}.ncard : ℝ)) :=
      floorBad_measurable_ncard (Ω := Cutoff.CutoffSample d) (I : Set ℤ) badN fun k _ ↦ hBorel k
    exact measurableSet_le measurable_const hm
  · have hprod (S : Finset ℤ) (hS : S ⊆ I) :
        μ (⋂ k ∈ S, badN k) ≤ ENNReal.ofReal (Real.exp (-(A * S.card))) := by
      have hloc (k : ℤ) (hk : k ∈ S) : MeasurableSet[
          Cutoff.cutoffSampleLocalSigma M k (floorBad_annulus x I k)] (badN k) :=
        floorBad_crossing_local M Cgood δ₀ b₀ γ x r hr I k (hS hk)
      exact floorBad_independent_intersection μ S badN A _ hInd hloc
        (fun k hk ↦ ht k (hS hk))
    exact floorBad_measure_count μ I badN A hA hprod

end

end LagrangianIntermittency
