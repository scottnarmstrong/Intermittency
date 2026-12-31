module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.Roots.Profile
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.CountA.Heredity
import AnomalousScaling.Root.CountBC.Exponent
import AnomalousScaling.Weighted.TransferA.Lemma
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The two count branches at a child

The count separation and the two outside coefficient bounds in AZ,
sections/08-weighted.tex:468–472. The proof uses the one-gap heredity estimate.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

open Classical in
/-- The factor `H` of (08:470), using the enlarged canonical radius and the common rate cap. -/
@[expose] noncomputable def splitCountExceptional {d : ℕ} [NeZero d] (ν γ : ℝ)
    (σ : ℤ → ℝ) (v : Window d) (cw : ℤ) (rs t CX : ℝ) (aStar h a : ℕ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  if a = 0 then 0 else
    {ω | ENNReal.ofReal t < canonicalError ν γ σ v cw .plus (1 / 32) rs ω}.indicator
      (fun _ ↦ ENNReal.ofReal (Real.exp (2 * aStar * CX * h))) ω

open Classical in
/-- The separation into a count-free term and a term with the child's count exponential.
The statement applies to the pair of windows in a one-gap chain of gap `h`. -/
theorem exists_splitCount_branches_of_budget (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar aStar : ℕ), 1 ≤ Nstar →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
      ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ : ℝ}, γ ∈ Set.Ioc 0 γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ {w v : Window d}, w.rot = v.rot → w.scale ∈ T → v.scale ∈ T →
      v.centre ∈ cube w.centre (w.scale - 2) → w.scale - v.scale = h →
      ∀ {cw : ℤ}, w.scale ≤ cw → ∀ {a : ℕ}, a ≤ aStar →
      ∀ {q : ℝ}, 1 ≤ q → q * (γ * (h : ℝ) ^ 2) ≤ cRange →
      ∃ O A : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[outsideSigma M v ⊓ localSigma M w cw] O ∧
        Measurable[outsideSigma M v ⊓ localSigma M w cw] A ∧
        eLpNorm O (ENNReal.ofReal q) (completedLaw M) ≤
          ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX)) ∧
        eLpNorm A (ENNReal.ofReal q) (completedLaw M) ≤
          ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX) * Real.exp (-CX * δcnt * h)) ∧
        (a = 0 → O = (fun _ ↦ 1) ∧ A = (fun _ ↦ 0)) ∧
        ∀ {rs : ℝ}, 0 ≤ rs →
        ∀ᵐ ω ∂completedLaw M,
          rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw ω ^ a ≤
            (1 + splitCountExceptional M.nu γ (sigmaBar M) v w.scale rs (cε * ε₀) CX aStar h a ω) *
              (O ω + A ω * rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v w.scale ω ^ a) := by
  obtain ⟨cε, hcε, H⟩ := exists_count_heredity_of_budget d hd hcstar
  refine ⟨cε, hcε, ?_⟩
  intro κ hκ ε₀ δcnt CX hε hδ hCX Nstar aStar hN
  obtain ⟨cRange, hcRange, γ₀, hγ₀, H⟩ := H hκ hε hδ hCX Nstar aStar 1 le_rfl
  refine ⟨cRange, hcRange, γ₀, hγ₀, ?_⟩
  intro γ hγ M hM hrot h hh T hT w v hR hwT hvT hv hgap cw hw a ha q hq hqB
  have hγ0 : 0 < γ := hγ.1
  have hh4 := Range.four_le_block_length hγ.1 (hγ.2.trans hγ₀.2) hκ.1 hh
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hqR := (le_div_iff₀ (by positivity : 0 < γ * (h : ℝ) ^ 2)).2 hqB
  by_cases ha0 : a = 0
  · subst a
    refine ⟨fun _ ↦ 1, fun _ ↦ 0, measurable_const, measurable_const, ?_, by simp,
      fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ae_of_all _ (fun ω ↦ by simp [splitCountExceptional])⟩
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne'
      (NeZero.ne (completedLaw M))]
    norm_num
  have hg' : w.scale - v.scale ≤ (Nstar : ℤ) * h := by
    rw [hgap]
    exact le_mul_of_one_le_left (Int.natCast_nonneg h) (by exact_mod_cast hN)
  obtain ⟨X, hXm, hX, hXq, hstep⟩ :=
    H hγ M hM hrot hh hT hR hwT hvT hv hgap.ge hg' hw ha hq hqR
  let O : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp ((a : ℝ) * CX * X ω))
  let V : ℝ := Real.exp (-((a : ℝ) * CX * (δcnt * h)))
  let A : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal V * O ω
  have hOm : Measurable[outsideSigma M v ⊓ localSigma M w cw] O :=
    ENNReal.measurable_ofReal.comp (hXm.const_mul _).exp
  have hOm' : Measurable[completedSigma M] O :=
    hOm.mono (inf_le_left.trans (outsideSigma_le_completedSigma M v)) le_rfl
  have hOq : eLpNorm O (ENNReal.ofReal q) (completedLaw M) ≤
      ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX)) := by
    rw [eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (Real.enorm_of_nonneg (Real.exp_nonneg ((a : ℝ) * CX * X ω))).symm)]
    exact (eLpNorm_enorm _ ((hXm.const_mul ((a : ℝ) * CX)).exp.mono
      (inf_le_left.trans (outsideSigma_le_completedSigma M v)) le_rfl).aestronglyMeasurable).le.trans hXq
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hCX0 : 0 ≤ CX := zero_le_one.trans hCX
  have hV : V ≤ Real.exp (-CX * δcnt * h) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul]
    exact neg_le_neg (by
      calc CX * δcnt * h = 1 * CX * (δcnt * h) := by ring
           _ ≤ (a : ℝ) * CX * (δcnt * h) := by
             gcongr
             exact mul_nonneg hδ.1.le hhpos.le)
  refine ⟨O, A, hOm, hOm.const_mul _, hOq, ?_, fun hzero ↦ (ha0 hzero).elim, ?_⟩
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (f := A) (g := O) (c := ENNReal.ofReal V) _
      (hOm'.const_mul _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by simp only [enorm_eq_self]; exact le_rfl)).trans ?_
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hV) hOq).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
  · intro rs hrs
    have Hstep : ∀ᵐ ω ∂completedLaw M, _ := hstep
    filter_upwards [Hstep] with ω hhω
    dsimp only at hhω
    rw [hgap, Int.cast_natCast] at hhω
    have Hω := countExponential_step hCX0 (hX ω) hhpos.le hδ.1.le a _ hhω
    have hcap : ENNReal.ofReal (if ENNReal.ofReal (cε * ε₀) <
          canonicalError M.nu γ (sigmaBar M) v w.scale .plus (1 / 32) 0 ω
        then Real.exp ((a : ℝ) * CX * h) - 1 else 0) ≤
          splitCountExceptional M.nu γ (sigmaBar M) v w.scale rs (cε * ε₀) CX aStar h a ω := by
      split
      · rename_i hbad
        have hbad' := hbad.trans_le (canonicalError_mono_radius M.nu γ (sigmaBar M)
          v w.scale .plus (1 / 32) hrs ω)
        have hm : ω ∈ {ω | ENNReal.ofReal (cε * ε₀) <
            canonicalError M.nu γ (sigmaBar M) v w.scale .plus (1 / 32) rs ω} := hbad'
        rw [splitCountExceptional, ite_eq_right ha0, Set.indicator_of_mem hm]
        refine ENNReal.ofReal_le_ofReal ((sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr ?_))
        have ha' : (a : ℝ) ≤ 2 * aStar := by
          exact (Nat.cast_le.2 ha).trans (by linarith only [Nat.cast_nonneg (α := ℝ) aStar])
        gcongr
      · simp
    have hAeq : ENNReal.ofReal (Real.exp ((a : ℝ) * CX * (X ω - δcnt * h))) = A ω := by
      unfold A V O
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    rw [hAeq] at Hω
    exact Hω.trans (mul_le_mul' (add_le_add_right hcap _) le_rfl)

/-- The count split in the original pressure range. -/
theorem exists_splitCount_branches_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar aStar D : ℕ), 1 ≤ Nstar →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
      ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ {w v : Window d}, w.rot = v.rot → w.scale ∈ T → v.scale ∈ T →
      v.centre ∈ cube w.centre (w.scale - 2) → w.scale - v.scale = h →
      ∀ {cw : ℤ}, w.scale ≤ cw → ∀ {a : ℕ}, a ≤ aStar →
      ∀ {q : ℝ}, 1 ≤ q → q ≤ 8 * (16 * ((D : ℝ) + 3)) * p →
      ∃ O A : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[outsideSigma M v ⊓ localSigma M w cw] O ∧
        Measurable[outsideSigma M v ⊓ localSigma M w cw] A ∧
        eLpNorm O (ENNReal.ofReal q) (completedLaw M) ≤
          ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX)) ∧
        eLpNorm A (ENNReal.ofReal q) (completedLaw M) ≤
          ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX) * Real.exp (-CX * δcnt * h)) ∧
        (a = 0 → O = (fun _ ↦ 1) ∧ A = (fun _ ↦ 0)) ∧
        ∀ {rs : ℝ}, 0 ≤ rs →
        ∀ᵐ ω ∂completedLaw M,
          rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw ω ^ a ≤
            (1 + splitCountExceptional M.nu γ (sigmaBar M) v w.scale rs (cε * ε₀) CX aStar h a ω) *
              (O ω + A ω * rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v w.scale ω ^ a) := by
  obtain ⟨cε, hcε, H⟩ := exists_splitCount_branches_of_budget d hd hcstar
  refine ⟨cε, hcε, ?_⟩
  intro κ hκ ε₀ δcnt CX hε hδ hCX Nstar aStar D hN
  obtain ⟨cRange, hcRange, γH, hγH, H⟩ := H hκ hε hδ hCX Nstar aStar hN
  refine ⟨cRange, hcRange, ?_⟩
  intro c hc
  let B : ℝ := 8 * (16 * ((D : ℝ) + 3))
  have hB : 0 < B := by positivity
  obtain ⟨γB, hγB, _, hsmall⟩ :=
    Range.exists_block_length_threshold hκ.1 1 (a := 1 / 2) (by norm_num) 2
      (div_pos hcRange.1 hB)
  refine ⟨min γH γB, ⟨lt_min hγH.1 hγB, (min_le_left ..).trans hγH.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh T hT w v hR hwT hvT hv hgap cw hw a ha q hq hqB
  have hγ : 0 < γ := hr.1
  obtain ⟨_, hsmall⟩ := hsmall γ hγ (hr.2.1.trans (min_le_right ..)) h hh
  have hpc := transferRange_of_one_le (by linarith only [hκ.1]) (hc.2.trans hcRange.2)
    ((min_le_left ..).trans_lt (hγH.2.trans_lt (by norm_num))) hr
  apply H ⟨hγ, hr.2.1.trans (min_le_left ..)⟩ M hM hrot hh hT hR hwT hvT hv hgap hw ha hq
  rw [← Real.sq_sqrt hγ.le, sq]
  calc
    _ ≤ (B * p) * ((Real.sqrt γ * Real.sqrt γ) * (h : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hqB (by positivity)
    _ = B * ((p * Real.sqrt γ) * (Real.sqrt γ * (h : ℝ) ^ 2)) := by ring
    _ ≤ B * (1 * (cRange / B)) := by
      rw [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at hsmall
      gcongr
    _ = cRange := by rw [one_mul, mul_div_cancel₀ _ hB.ne']

/-- The order-two specialization. -/
theorem exists_splitCount_branches (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar aStar D : ℕ), 1 ≤ Nstar →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
      ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ {w v : Window d}, w.rot = v.rot → w.scale ∈ T → v.scale ∈ T →
      v.centre ∈ cube w.centre (w.scale - 2) → w.scale - v.scale = h →
      ∀ {cw : ℤ}, w.scale ≤ cw → ∀ {a : ℕ}, a ≤ aStar →
      ∀ {q : ℝ}, 1 ≤ q → q ≤ 8 * (16 * ((D : ℝ) + 3)) * p →
      ∃ O A : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[outsideSigma M v ⊓ localSigma M w cw] O ∧
        Measurable[outsideSigma M v ⊓ localSigma M w cw] A ∧
        eLpNorm O (ENNReal.ofReal q) (completedLaw M) ≤
          ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX)) ∧
        eLpNorm A (ENNReal.ofReal q) (completedLaw M) ≤
          ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX) * Real.exp (-CX * δcnt * h)) ∧
        (a = 0 → O = (fun _ ↦ 1) ∧ A = (fun _ ↦ 0)) ∧
        ∀ {rs : ℝ}, 0 ≤ rs →
        ∀ᵐ ω ∂completedLaw M,
          rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw ω ^ a ≤
            (1 + splitCountExceptional M.nu γ (sigmaBar M) v w.scale rs (cε * ε₀) CX aStar h a ω) *
              (O ω + A ω * rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v w.scale ω ^ a) := by
  obtain ⟨cε, hε, H⟩ := exists_splitCount_branches_of_one_le d hd hcstar
  refine ⟨cε, hε, ?_⟩
  intro κ hκ ε₀ δcnt CX hε hδ hX Nstar aStar D hN
  obtain ⟨cRange, hcRange, H⟩ := H hκ hε hδ hX Nstar aStar D hN
  refine ⟨cRange, hcRange, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H c hc
  exact ⟨γ₀, hg, fun hr ↦ H (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
