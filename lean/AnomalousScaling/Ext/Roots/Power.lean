module

public import AnomalousScaling.TwoLevel.Defs.Admissible
import AnomalousScaling.Root.Defs.Expansion

/-!
# Powers of an admissible expansion at a root

AZ Lemma 7.3(a) (`sections/07-root.tex:120-137`) with Definition 9.1(d): an expansion whose
sixteenth power is admissible has admissible powers `Y^{n+1}` for every `n ≤ 15`, at the same degree
and rate bound `(D, a)`, since a power of the expansion pairs its indices with arbitrary further
ones, and degrees and rates are nonnegative. The norm bound `𝔫_q(Y^{n+1}) ≤ 𝔫_{(n+1)q}(Y)^{n+1}` is
`Algebra.Expansion.norm_power_le`. *The multifractal structure* (`06-pressure.tex:31`) applies this
to `Y²`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

variable {Ω Atom ι : Type*} {Y : Ω → ℝ≥0∞} {m : MeasurableSpace Ω} [Countable ι]
  {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞} {μ : @Measure Ω m}
  {error : Atom × ℕ → Ω → ℝ≥0∞}

omit [Countable ι] in
private theorem exists_base {n : ℕ} (j : PowerIndex ι n) : Nonempty ι := by
  induction n with
  | zero => exact ⟨j⟩
  | succ n ih => exact ih j.1

/-- If a power of an expansion is admissible, so is every lower power, at the same bounds. -/
theorem admissible_power_of_le (E : Expansion ι μ outside countExp error Y) {D aStar n k : ℕ}
    (hP : ∀ i, ((E.power (n + k)).index i).Admissible D aStar) :
    ∀ j, ((E.power n).index j).Admissible D aStar := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    have hP' : ∀ i, ((E.power (n + k + 1)).index i).Admissible D aStar := hP
    refine ih fun j ↦ ?_
    obtain ⟨i⟩ := exists_base j
    obtain ⟨hd, hr, h0⟩ := hP' (j, i)
    have hf : ((E.power (n + k + 1)).index (j, i)).factors =
        ((E.power (n + k)).index j).factors ++ (E.index i).factors := rfl
    have hrt : ((E.power (n + k + 1)).index (j, i)).rate =
        ((E.power (n + k)).index j).rate + (E.index i).rate := rfl
    rw [hf, List.length_append] at hd
    rw [hrt] at hr
    exact ⟨by omega, by omega, fun x hx ↦ h0 x (by rw [hf]; exact List.mem_append_left _ hx)⟩

end AnomalousScaling.Root.Algebra.Expansion

namespace AnomalousScaling.TwoLevel

open AnomalousScaling.Root.Algebra in
/-- **Lemma 7.3(a), powers** (`07:124-126`) for a variable admissible at a root in the sense of
Definition 9.1(d): `Y^{n+1}`, `n ≤ 15`, has an admissible expansion at the same root, with the same
bounds `(D, a)` on degree and rate, and `𝔫_q(Y^{n+1}) ≤ B((n+1)q)^{n+1}` for every `q ≥ 1`. -/
theorem IsAdmissibleAtRoot.exists_pow {d : ℕ} [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ}
    {h : ℕ} {T : Finset ℤ} {V : Root.Window d} {cV : ℤ} {s₀ rs Ct p : ℝ} {D a : ℕ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞ → ℝ≥0∞}
    (hY : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B) {n : ℕ} (hn : n ≤ 15) :
    ∃ (ι : Type) (_ : Countable ι)
      (E : Root.RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι
        (fun ω ↦ Y ω ^ (n + 1))),
      (∀ α, (E.index α).Admissible D a) ∧ ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
        E.norm CX (Root.radiusProfile Ct p M.gamma rs) q ≤ B ((n + 1) * q) ^ (n + 1) := by
  obtain ⟨-, ι, hι, E, -, hP, hB⟩ := hY
  refine ⟨_, inferInstance, E.power n, ?_, fun q hq hqt ↦ ?_⟩
  · refine Expansion.admissible_power_of_le (n := n) (k := 15 - n) E ?_
    rw [Nat.add_sub_cancel' hn]
    exact hP
  · refine (E.norm_power_le (Root.outsideSigma_le_completedSigma M V) CX _ hq hqt n).trans ?_
    exact pow_le_pow_left' (hB _) _

end AnomalousScaling.TwoLevel
