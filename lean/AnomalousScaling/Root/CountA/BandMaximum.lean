module

public import AnomalousScaling.Root.CountA.BandError
import AnomalousScaling.Root.CountA.BandCount
import AnomalousScaling.Root.CountA.Rounding
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Defs.Rotation

/-!
# The maximum number of far bad scales

The maximum of `sections/07-root.tex:399,413–417` can be indexed by
the countable lattice at the bottom of the band.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

private noncomputable abbrev countA_bandSite {d : ℕ} (l : ℤ) (p : Fin d → ℤ) : Vec d :=
  (3 : ℝ) ^ (l + 1) • fun j ↦ (p j : ℝ)

private noncomputable abbrev countA_roundIndex {d : ℕ} (l : ℤ) (z : Vec d) (j : Fin d) : ℤ :=
  ⌊z j / (3 : ℝ) ^ (l + 1) + 1 / 2⌋

private theorem countA_farError_round {d : ℕ} (ν σ : ℝ) {T : Finset ℤ} (V : Window d)
    (hT : V.scale ∈ T) (z : Vec d) {i : ℤ} (hi : V.scale + 2 ≤ i)
    (c : ℤ) (ω : ℤ → ShellField d) :
    countA_farError ν σ T V
      (countA_bandSite V.scale (countA_roundIndex V.scale z)) i c ω =
    countA_farError ν σ T V z i c ω := by
  unfold countA_farError
  rw [pathCentre_eq_round_of_marked T hT hi z]

open Classical in
/-- The maximum of the number of far-bad band scales over paths of the parent. -/
@[expose] noncomputable def countA_bandMaximum {d : ℕ} (ν : ℝ) (σbar : ℤ → ℝ)
    (T : Finset ℤ) (V₀ V₁ : Window d) (c₀ : ℤ) (ε : ℝ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨆ p : Fin d → ℤ,
  ⨆ (_ : ∃ z, matVecMul (V₀.rot : Mat d) z ∈ V₀.nbhd (rhoC d) ∧
        p = fun j ↦ ⌊z j / (3 : ℝ) ^ (V₁.scale + 1) + 1 / 2⌋),
    ((Finset.Icc (V₁.scale + 2) V₀.scale).filter fun i ↦
      ENNReal.ofReal ε < countA_farError ν (σbar i) T V₁
        ((3 : ℝ) ^ (V₁.scale + 1) • fun j ↦ (p j : ℝ)) i c₀ ω).card

/-- The band maximum has the joint outside and local measurability of each
far term. -/
theorem measurable_countA_bandMaximum {d : ℕ} [NeZero d] (M : ABKModel d) (σbar : ℤ → ℝ)
    (T : Finset ℤ) {V₀ V₁ : Window d} (hR : V₀.rot = V₁.rot) (hT : V₁.scale ∈ T)
    {c₀ : ℤ} (hc₀ : V₀.scale ≤ c₀) (ε : ℝ) :
    Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ c₀]
      (countA_bandMaximum M.nu σbar T V₀ V₁ c₀ ε) := by
  let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M V₁ ⊓ localSigma M V₀ c₀
  unfold countA_bandMaximum
  refine Measurable.iSup fun p ↦ Measurable.iSup fun hp ↦ ?_
  obtain ⟨z, hz, rfl⟩ := hp
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.measurable_fun_sum _ fun i hi ↦ Measurable.ite
    (measurableSet_lt measurable_const ?_) measurable_const measurable_const
  have ⟨hi₁, hi₀⟩ := Finset.mem_Icc.1 hi
  have he : (fun ω ↦ countA_farError M.nu (σbar i) T V₁
      (countA_bandSite V₁.scale (countA_roundIndex V₁.scale z)) i c₀ ω) =
      fun ω ↦ countA_farError M.nu (σbar i) T V₁ z i c₀ ω :=
    funext (countA_farError_round _ _ V₁ hT z hi₁ c₀)
  change Measurable (fun ω ↦ countA_farError M.nu (σbar i) T V₁
    (countA_bandSite V₁.scale (countA_roundIndex V₁.scale z)) i c₀ ω)
  rw [he]
  exact measurable_countA_farError M (σbar i) T hR z hz (by omega) hi₀ hc₀

open Classical in
/-- The band maximum dominates the number of far-bad scales on each
parent path. -/
theorem countA_far_card_le_bandMaximum {d : ℕ} (ν : ℝ) (σbar : ℤ → ℝ)
    (T : Finset ℤ) {V₀ V₁ : Window d} (hT : V₁.scale ∈ T) (c₀ : ℤ) (ε : ℝ)
    (ω : ℤ → ShellField d) {z : Vec d}
    (hz : matVecMul (V₀.rot : Mat d) z ∈ V₀.nbhd (rhoC d)) :
    (((Finset.Icc (V₁.scale + 2) V₀.scale).filter fun i ↦
      ENNReal.ofReal ε < countA_farError ν (σbar i) T V₁ z i c₀ ω).card : ℝ≥0∞) ≤
      countA_bandMaximum ν σbar T V₀ V₁ c₀ ε ω := by
  have hp : ∃ z', matVecMul (V₀.rot : Mat d) z' ∈ V₀.nbhd (rhoC d) ∧
      countA_roundIndex V₁.scale z = countA_roundIndex V₁.scale z' := ⟨z, hz, rfl⟩
  unfold countA_bandMaximum
  refine le_iSup_of_le (countA_roundIndex V₁.scale z) (le_iSup_of_le hp ?_)
  refine (congrArg (fun s : Finset ℤ ↦ (s.card : ℝ≥0∞)) ?_).le
  refine Finset.filter_congr fun i hi ↦ ?_
  rw [countA_farError_round _ _ V₁ hT z (Finset.mem_Icc.1 hi).1 c₀]

/-- The preliminary count over a region containing the rounded band sites
controls the full band maximum. -/
theorem countA_bandMaximum_le_badScaleCount {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (σbar : ℤ → ℝ) (hσ : ∀ i, 0 < σbar i)
    (T : Finset ℤ) {V₀ V₁ : Window d} (hT : V₁.scale ∈ T) (c₀ : ℤ)
    (hscale : V₁.scale + 2 ≤ V₀.scale) {Z : Set (Vec d)}
    (hZ : ∀ z, matVecMul (V₀.rot : Mat d) z ∈ V₀.nbhd (rhoC d) →
      ((3 : ℝ) ^ (V₁.scale + 1) • fun j ↦
        (⌊z j / (3 : ℝ) ^ (V₁.scale + 1) + 1 / 2⌋ : ℝ)) ∈ Z)
    {ϑ ε : ℝ} (hallow : ϑ * ((V₀.scale : ℝ) - (V₁.scale + 2 : ℤ) + 1) ≤ 1 / 2)
    (ω : ℤ → ShellField d) :
    countA_bandMaximum ν σbar T V₀ V₁ c₀ ε ω ≤
      2 * badScaleCount ν σbar T (V₁.rot : Mat d) ω V₀.scale c₀ Z ϑ (fun _ ↦ ε) := by
  classical
  let X := badScaleCount ν σbar T (V₁.rot : Mat d) ω V₀.scale c₀ Z ϑ (fun _ ↦ ε)
  change _ ≤ 2 * X
  by_cases hfin : X = ∞
  · rw [hfin, ENNReal.mul_top (by norm_num)]
    exact le_top
  unfold countA_bandMaximum
  refine iSup_le fun p ↦ iSup_le fun hp ↦ ?_
  obtain ⟨z, hz, rfl⟩ := hp
  let I := Finset.Icc (V₁.scale + 2) V₀.scale
  let F (i : ℤ) := countA_farError ν (σbar i) T V₁ z i c₀ ω
  have he (i : ℤ) (hi : i ∈ I) :
      countA_farError ν (σbar i) T V₁
        (countA_bandSite V₁.scale (countA_roundIndex V₁.scale z)) i c₀ ω = F i :=
    countA_farError_round _ _ V₁ hT z (Finset.mem_Icc.1 hi).1 c₀ ω
  have hF (i : ℤ) := countA_farError_le_pathError hν T V₁ z i c₀ (hσ i) ω
  have hcard : (I.filter fun i ↦
      ENNReal.ofReal ε < countA_farError ν (σbar i) T V₁
        (countA_bandSite V₁.scale (countA_roundIndex V₁.scale z)) i c₀ ω).card ≤
      (I.filter fun i ↦ ε < (F i).toReal).card := by
    refine Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨hiI, hbad⟩ := Finset.mem_filter.1 hi
    rw [he i hiI] at hbad
    refine Finset.mem_filter.2 ⟨hiI, lt_of_not_ge fun hε ↦ ?_⟩
    exact hbad.not_ge ((ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hF i))).symm.trans_le (ENNReal.ofReal_le_ofReal hε))
  have hcomp := countA_far_band_card_le ν σbar (V₁.rot : Mat d) ω hscale hT z (hZ z hz)
    hallow (fun i ↦ (F i).toReal)
    (fun i _ ↦ ENNReal.toReal_le_of_le_ofReal
      (homogErrorS_nonneg (by norm_num) (V₁.rot : Mat d) _ _ _ _) (hF i)) hfin
  refine (Nat.cast_le.2 hcard).trans ?_
  have hcomp' := ENNReal.ofReal_le_ofReal hcomp
  rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin] at hcomp'

end AnomalousScaling.Root
