module

public import AnomalousScaling.FirstOrder.OneShell5.Resample
public import AnomalousScaling.FirstOrder.OneShell5.Error
import AnomalousScaling.TwoLevel.WindowAB.CubicMaximum

/-!
# Maximum of the errors in a resampling experiment

The errors before and after the replacements have the same four pure
monomials. They can be grouped before taking the finite maximum, so the
cardinality enters through the moment order.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The maximum over a finite list of lattice cubes in the three configurations
of AZ 13:419–421. The location, scale, cutoff and choice of copy may
all vary with the index of the cube. -/
theorem exists_oneShell_error_max_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ cT Ct : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
        ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          let h := (blockLength κ γ).toNat
          let rs := rStar cT cstar γ h
          ∀ (V : Window d), (V.rot : Mat d) = 1 →
            ∀ (T : Finset ℤ), IsRoot h Nstar V V.scale T →
              ∀ (k : ℤ), V.scale < k →
                ∀ (N : ℕ), 1 ≤ N → ∀ (x : Fin N → Vec d) (i L : Fin N → ℤ) (a : Fin N → Fin 3),
                (∀ j, ∃ z : Fin d → ℤ, x j = (3 : ℝ) ^ (V.scale - 2) • fun b ↦ (z b : ℝ)) →
                (∀ j, i j ∈ Set.Icc V.scale (V.scale + (Nstar : ℤ) * h)) →
                (∀ j, L j ∈ Set.Icc V.scale (V.scale + (Nstar : ℤ) * h)) →
                ∀ t ∈ Set.Icc s₀ (1 / 4), ∀ CX δcnt ε₀ : ℝ,
                  let ν := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
                  let f : (ℤ → ShellField d) × ShellField d × ShellField d → Fin 3 → ℤ → ShellField d :=
                    fun z b ↦ ![Prod.fst, fun w ↦ Function.update w.1 k w.2.1,
                      fun w ↦ Function.update w.1 k w.2.2] b z
                  let Y := fun z ↦ ⨆ j, ENNReal.ofReal (foError t (sigmaBar M V.scale) (x j) (i j)
                    (coeffField M.nu (L j) (f z (a j))).toFun)
                  ∃ E : CopyExpansion M (ν.prod ν) M.nu γ (sigmaBar M) CX δcnt ε₀ h T V V.scale s₀ rs (Fin 4) Y,
                    (∀ j, (E.index j).Admissible 3 0) ∧
                    ∀ q : ℝ, 1 ≤ q →
                      let r := max q (1 + Real.log N)
                      r ≤ c₀ / (γ * (h : ℝ) ^ 2) →
                      E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                        ENNReal.ofReal (C * Real.sqrt (max p r * γ)) := by
  classical
  obtain ⟨A, c₀, hA, hc₀, HA⟩ :=
    exists_oneShell_error_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  let C := (4 * Real.exp 1) * A
  have hC : 1 ≤ C := hA.trans (le_mul_of_one_le_left (zero_le_one.trans hA)
    (by have he := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1); linarith only [he]))
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, HA⟩ := HA c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR h rs V hV T hroot k hk N hN x i L a hx hi hL t ht CX δcnt ε₀ ν f Y
  obtain rfl : M.gamma = γ := hM.1
  have hm : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let X (j : Fin N) (z : (ℤ → ShellField d) × ShellField d × ShellField d) :=
    ENNReal.ofReal (foError t (sigmaBar M V.scale) (x j) (i j)
      (coeffField M.nu (L j) (f z (a j))).toFun)
  let rad := radiusProfile Ct p M.gamma rs
  have hX (j : Fin N) : ∃ (ι : Type) (hι : Countable ι),
      let : Countable ι := hι
      ∃ F : CopyExpansion M (ν.prod ν) M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V V.scale s₀ rs ι (X j),
        (∀ l, (F.index l).rate = 0 ∧
          ∃ n ≤ 3, (F.index l).factors = List.replicate n ((.plus, true), 0)) ∧
        ∀ q ∈ Set.Icc 1 (c₀ / (M.gamma * (h : ℝ) ^ 2)),
          F.norm CX rad (ENNReal.ofReal q) ≤ ENNReal.ofReal (A * Real.sqrt (max p q * M.gamma)) := by
    obtain ⟨ι, hι, E, hE, hnorm⟩ := HA hr M hM hR V hV T hroot (x j) (i j) (L j)
      (hx j) (hi j) (hL j) t ht CX δcnt ε₀
    let : Countable ι := hι
    obtain ⟨F, hF, -, hn⟩ := exists_oneShell_copy_expansion M CX δcnt ε₀ h T V le_rfl hk s₀ rs E (a j)
    refine ⟨ι, hι, F, ?_, ?_⟩
    · intro l
      rw [hF]
      exact hE l
    · exact fun q hq ↦ (hn CX rad _).trans_le (hnorm q hq)
  choose ι hι F hF hn using hX
  let : ∀ j, Countable (ι j) := hι
  have hout : copyOutside M (ν.prod ν) V ≤ copySigma M (ν.prod ν) :=
    copyOutside_le_copySigma M _ V
  obtain ⟨E, hE, hnorm⟩ := AnomalousScaling.TwoLevel.exists_two_window_cubic_maximum hout
    hN X ((.plus, true) : RootAtom) F hF
  refine ⟨E, ?_, ?_⟩
  · intro j
    rw [hE]
    refine ⟨by simpa only [List.length_replicate] using Nat.le_of_lt_succ j.isLt, le_rfl, ?_⟩
    intro b hb
    exact List.eq_of_mem_replicate hb ▸ rfl
  intro q hq r hr
  have hrr : 1 ≤ r := hq.trans (le_max_left _ _)
  have hn' := iSup_le fun j ↦ hn j r ⟨hrr, hr⟩
  refine (hnorm CX rad q hq).trans ((mul_le_mul' le_rfl hn').trans_eq ?_)
  rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [C]
  ring

end AnomalousScaling.FirstOrder
