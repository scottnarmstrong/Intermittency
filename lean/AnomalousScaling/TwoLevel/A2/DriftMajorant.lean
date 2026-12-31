module

public import AnomalousScaling.TwoLevel.A2.LocalizedDrift
public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Weighted.Leaf.DriftMoment
import AnomalousScaling.Weighted.Leaf.Fields
import AnomalousScaling.Weighted.Leaf.Sample
import AnomalousScaling.Weighted.TransferA.Deterministic
import AnomalousScaling.Root.Algebra.Calculus

/-!
# The drift majorant at the root of the receiving window

The infimum over marked scales in AZ 09:456, 476–480 has a rate-one
expansion at each such root. The shell budget uses the larger window
neighbourhood of the weighted construction.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Prelim AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoLevel_countExp_one_le {CX : ℝ} (hCX : 0 ≤ CX) (X : ℝ≥0∞) :
    1 ≤ countExponential CX X := by
  unfold countExponential
  split_ifs
  · exact le_top
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hCX ENNReal.toReal_nonneg))

/-- The receiving-window drift majorant controls every subcube and has
a rate-one expansion for every choice of marked scales. -/
theorem exists_twoLevel_band_drift (d : ℕ) [NeZero d] {cstar ε₀ δcnt CX : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hCX : 1 ≤ CX)
    (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∃ H C C₀ : ℝ, 8 ≤ H ∧ 1 ≤ C ∧ 1 ≤ C₀ ∧
      ∀ {κ γ cT : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → 0 < γ → γ ≤ γ₀ →
      cT ∈ Set.Ioc 0 1 →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {h : ℕ}, H ≤ (h : ℝ) → (h : ℤ) = blockLength κ γ →
      ∀ (V : Window d) (m : ℤ), V.scale ≤ m →
      let U := rotCube (V.rot : Mat d) V.centre (V.scale + 1)
      let σ := sigmaBar M
      ∃ (Y : (ℤ → ShellField d) → ℝ≥0∞),
      (∀ ω, Y ω = leafDriftCoeff C₀ 1 γ cT cstar h V m ω *
        ⨅ T : {T : Finset ℤ // V.scale ∈ T ∧ IsMarkedScales h T},
          rootCountExp M.nu σ CX δcnt ε₀ h T V m ω) ∧
      (∀ T : Finset ℤ, V.scale ∈ T → IsMarkedScales h T →
        ∀ (s₀ rs Ct p : ℝ) (D : ℕ),
          IsAdmissibleAtRoot M CX δcnt ε₀ h T V m s₀ rs Ct p D 16 Y
            (fun q ↦ if 1 ≤ q ∧ q ≠ ⊤ then ENNReal.ofReal (C * Real.sqrt (q.toReal * γ)) else ⊤)) ∧
      ∀ ω (u : H1Function U) (g : Vec d → Vec d), MemVectorL2 U g →
        IsDivFormWeakSolutionOn (coeffField M.nu m ω) U u g →
        ∀ (S : Mat d), S ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (x : Vec d) (k : ℤ),
        k ≤ V.scale → rotCube S x k ⊆ V.carrier →
        sizeDelta σ k (rotCube S x k) (fun y ↦
          (u y - volumeAverage V.carrier u) • bandForcing ω m V.scale y) ≤
          Y ω * normalizedSize σ 1 (V.scale + 1) U u.toFun g *
            ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((V.scale : ℝ) - k)))) := by
  obtain ⟨γ₁, hγ₁, H, C₀, hH, hC₀, hdrift⟩ :=
    exists_twoLevel_localized_drift d hcstar.1 hCX hTriple
  obtain ⟨B, hB, hmoment⟩ := exists_eLpNorm_leafDriftCoeff_le d
  let C := 4 * Real.exp CX * (B * C₀)
  have he : 1 ≤ Real.exp CX := Real.one_le_exp (zero_le_one.trans hCX)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) he) (one_le_mul_of_one_le_of_one_le hB hC₀)
  refine ⟨min γ₁ (1 / 256), ⟨lt_min hγ₁.1 (by norm_num), min_le_right _ _⟩, H, C, C₀, hH, hC, hC₀, ?_⟩
  intro κ γ cT hκ hγpos hγ hcT M hM h hh hh' V m hVm U σ
  let rs₀ := rStar cT cstar γ h
  have hrs₀ : 0 < rs₀ := by
    have hh₀ : 0 < (h : ℝ) := (by norm_num : (0 : ℝ) < 8).trans_le (hH.trans hh)
    dsimp only [rs₀, rStar]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hcT.1)
      (Real.sqrt_pos.2 hcstar.1)) (inv_pos.2 (Real.sqrt_pos.2 hγpos))) (inv_pos.2 hh₀))
      (Real.rpow_pos_of_pos three_pos _)
  let F := leafDriftCoeff C₀ 1 γ cT cstar h V m
  let X (T : Finset ℤ) := rootCountExp M.nu σ CX δcnt ε₀ h T V m
  let I := {T : Finset ℤ // V.scale ∈ T ∧ IsMarkedScales h T}
  let Y (ω : ℤ → ShellField d) := F ω * ⨅ T : I, X T ω
  have hF := measurable_leafDriftCoeff M C₀ 1 γ cT cstar h V m
  have hmF := hF.mono (outsideSigma_le_completedSigma M V) le_rfl
  have hmX (T : Finset ℤ) : Measurable[completedSigma M] (X T) :=
    measurable_leaf_countExp M CX δcnt ε₀ h T V m hVm
  refine ⟨Y, fun _ ↦ rfl, ?_, ?_⟩
  · intro T hVT hT s₀ rs Ct p D
    let E : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T V m s₀ rs Unit Y :=
      ⟨fun _ ↦ F, fun _ ↦ hF, fun _ ↦ ⟨1, []⟩, Filter.Eventually.of_forall fun ω ↦ by
        simpa [PureIndex.eval] using
          mul_le_mul_right (iInf_le (fun A : I ↦ X A ω) ⟨T, hVT, hT⟩) (F ω)⟩
    have hE (i : Unit) : (E.index i).Admissible 0 1 := by
      exact ⟨le_rfl, le_rfl, fun _ hj ↦ (List.not_mem_nil hj).elim⟩
    have hm : Measurable[completedSigma M] Y :=
      hmF.mul (Measurable.iInf fun T : I ↦ hmX T)
    refine ⟨NullMeasurable.aemeasurable hm, Unit, inferInstance, E, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · exact ⟨Nat.zero_le _, (hE i).2.1.trans (by decide : (1 : ℕ) ≤ 16), (hE i).2.2⟩
    · have hp := E.admissible_power hE 15 i
      exact ⟨hp.1.trans (Nat.zero_le _), hp.2⟩
    intro q
    dsimp only
    split_ifs with hq
    · have hqR : 1 ≤ q.toReal := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono hq.2 hq.1
      have h := hmoment hκ ⟨hγpos, hγ.trans (min_le_right _ _)⟩ hcstar hcT M hM hh'
        (zero_le_one.trans hC₀) zero_le_one hqR V m
      rw [ENNReal.ofReal_toReal hq.2] at h
      have hn : E.norm CX (radiusProfile Ct p M.gamma rs) q =
          4 * ENNReal.ofReal (Real.exp CX) * eLpNorm F q (completedLaw M) := by
        simp [E, Expansion.norm, PureIndex.profile]
      rw [hn]
      refine (mul_le_mul_right h _).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      simp only [C, mul_one, mul_assoc]
    · exact le_top
  · intro ω u g hg hu S hS x k hk hsub
    let A := normalizedSize σ 1 (V.scale + 1) U u.toFun g
    let r := ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((V.scale : ℝ) - k))))
    let Z := windowShellSum γ m V ω + rs₀
    have hw := windowShellSum_nonneg γ m V ω
    have hZ : 0 < Z := add_pos_of_nonneg_of_pos hw hrs₀
    obtain ⟨hq, hs⟩ := leaf_skewSize_of_perturbation hw one_pos
      (shellBand_mem_perturbations_of_le γ V hVm ω) le_rfl
      (subset_closure.trans (leaf_closure_carrier_subset V))
    have hs' : skewSize 1 V.scale V.carrier (shellBand ω V.scale m) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (γ * V.scale) * Z) := hs.trans (ENNReal.ofReal_le_ofReal (by
      rw [inv_one, one_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrs₀.le) (Real.rpow_nonneg zero_le_three _)))
    have hpoint (T : I) := hdrift M hM (hγ.trans (min_le_left _ _)) hh T.2.2 V m hVm
      ω u g hg hu le_rfl _ hq hZ hs' S hS x k hk hsub
    have heq : F ω = ENNReal.ofReal (C₀ * Real.sqrt γ * Z) := by simp only [F, leafDriftCoeff, Z, rs₀, mul_one]
    change _ ≤ (F ω * ⨅ T : I, X T ω) * A * r
    have hne : Nonempty I := ⟨⟨{V.scale}, Finset.mem_singleton_self _, by
      intro a ha b hb hab
      exact (hab ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm)).elim⟩⟩
    have hInf : 1 ≤ ⨅ T : I, X T ω :=
      le_iInf fun _ ↦ twoLevel_countExp_one_le (zero_le_one.trans hCX) _
    have hmul := ENNReal.iInf_mul' (f := fun T : I ↦ X T ω) (a := A * r)
      (fun _ hz ↦ (not_le_of_gt zero_lt_one (hInf.trans_eq hz)).elim) (fun _ ↦ hne)
    have hmul' := ENNReal.mul_iInf' (a := F ω) (f := fun T : I ↦ X T ω * (A * r))
      (fun ht _ ↦ (ENNReal.ofReal_ne_top ((heq).symm ▸ ht)).elim) (fun _ ↦ hne)
    calc
      _ ≤ ⨅ T : I, F ω * (X T ω * (A * r)) := by
        refine le_iInf fun T ↦ ?_
        have ht := hpoint T
        change _ ≤ ENNReal.ofReal (C₀ * Real.sqrt γ * Z) * (X T ω * A) * r at ht
        rw [← heq] at ht
        exact ht.trans_eq (by ac_rfl)
      _ = _ := by rw [← hmul', ← hmul]; ac_rfl

end AnomalousScaling.TwoLevel
