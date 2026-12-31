module

public import IntermittentField.Frozen.Defs.flipShells
public import AnomalousScaling.FirstOrder.OneShellA.Family
import AnomalousScaling.LocalStability.Defs.Field

/-! # Flipping two shells

Source: *The intermittent field*, `sections/01-statements.tex:418` and the proof of Lemma 13.1
(10:13–17, 10:54): `flipShells m k₀ k₁ b₀ b₁` preserves the shell law `M.P` (one shell at a time:
AZ's `measurePreserving_osaNeg`), keeps the lower-tail event `LowerTailGood`, and changes the field
`coeffField ν l` by `-2 j_{m-k_i}` for each negated shell below the cutoff `l`.

If `k₀ = k₁` `flipShells` applies only `b₁` (the outer update overrides the inner one); the paper
has `k₀ < k₁`, which is what the coefficient formula assumes. -/

public section

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.FirstOrder

namespace IntermittentField

variable {d : ℕ}

/-- `flipShells` is the composite of at most two single-shell negations `osaNeg`. -/
theorem soflip_eq (m : ℤ) (k₀ k₁ : ℕ) (b₀ b₁ : Bool) (ω : ℤ → ShellField d) :
    flipShells m k₀ k₁ b₀ b₁ ω =
      (if b₁ then osaNeg (m - k₁) else id)
        ((if b₀ ∧ k₀ ≠ k₁ then osaNeg (m - k₀) else id) ω) := by
  funext i
  by_cases h : k₀ = k₁
  · subst h
    cases b₁ <;> cases b₀ <;> by_cases hi : i = m - k₀ <;>
      simp [flipShells, osaNeg, hi]
  · have hne : (m - (k₁ : ℤ)) ≠ m - k₀ := by omega
    have h' : k₁ ≠ k₀ := Ne.symm h
    by_cases hi : i = m - k₁
    · have hj : i ≠ m - k₀ := hi ▸ hne
      cases b₁ <;> cases b₀ <;> simp [flipShells, osaNeg, Function.update_apply, hi, h, h']
    · cases b₁ <;> cases b₀ <;> by_cases hj : i = m - k₀ <;>
        simp [flipShells, osaNeg, hi, hj, h, h']

/-- Flipping two shells preserves the law of the shells. -/
theorem soflip_measurePreserving (M : ABKModel d) (m : ℤ) (k₀ k₁ : ℕ) (b₀ b₁ : Bool) :
    MeasurePreserving (flipShells m k₀ k₁ b₀ b₁) M.P.toMeasure M.P.toMeasure := by
  have h : ∀ (b : Prop) [Decidable b] (k : ℤ),
      MeasurePreserving (if b then osaNeg (d := d) k else id) M.P.toMeasure M.P.toMeasure :=
    fun b _ k ↦ by
      by_cases hb : b
      · simpa [hb] using measurePreserving_osaNeg M k
      · simpa [hb] using MeasurePreserving.id M.P.toMeasure
  have e : flipShells m k₀ k₁ b₀ b₁ = (if b₁ then osaNeg (d := d) (m - k₁) else id) ∘
      (if b₀ ∧ k₀ ≠ k₁ then osaNeg (m - k₀) else id) :=
    funext (soflip_eq m k₀ k₁ b₀ b₁)
  rw [e]
  exact (h _ _).comp (h _ _)

/-- The good lower-tail event is invariant under negating one shell. -/
theorem soflip_lowerTailGood_osaNeg {ω : ℤ → ShellField d} (k : ℤ) :
    Cutoff.LowerTailGood (osaNeg k ω) ↔ Cutoff.LowerTailGood ω := by
  have hh : ∀ ω' : ℤ → ShellField d, Cutoff.LowerTailGood ω' →
      Cutoff.LowerTailGood (osaNeg k ω') := fun ω' h ↦
    AnomalousScaling.Block.blk_lowerTailGood_update h k _
  refine ⟨fun h ↦ ?_, hh ω⟩
  have e : osaNeg k (osaNeg k ω) = ω := by
    funext i
    by_cases hi : i = k
    · subst hi
      simp only [osaNeg, Function.update_self]
      exact ShellField.ext fun x ↦ by simp
    · simp [osaNeg, Function.update_of_ne hi]
  simpa [e] using hh _ h


/-- Negating the shell `k` of a good sample changes `a_l` by `-2 j_k` if `k ≤ l`, and not at all
otherwise. -/
theorem soflip_coeffField_osaNeg (ν : ℝ) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    (k l : ℤ) (x : Vec d) :
    coeffField ν l (osaNeg k ω) x =
      coeffField ν l ω x - if k ≤ l then (2 : ℝ) • ω k x else 0 := by
  by_cases hkl : k ≤ l
  · have hω' := (soflip_lowerTailGood_osaNeg (ω := ω) k).2 hω
    have h1 := AnomalousScaling.LocalStability.coeffField_sub_coeffField (ν := ν) (x := x) hω'
      (show k - 1 ≤ l by omega)
    have h2 := AnomalousScaling.LocalStability.coeffField_sub_coeffField (ν := ν) (x := x) hω
      (show k - 1 ≤ l by omega)
    have h3 : ∀ j, osaNeg k ω j x = ω j x - if j = k then (2 : ℝ) • ω k x else 0 := fun j ↦ by
      by_cases hj : j = k
      · subst hj
        simp only [osaNeg, Function.update_self, ShellField.negate_apply, ite_true]
        rw [two_smul]; abel
      · simp [osaNeg, hj]
    have hk : k ∈ Finset.Ioc (k - 1) l := Finset.mem_Ioc.2 ⟨by omega, hkl⟩
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_ite_eq', hk, ite_true] at h1
    have h4 := osa_coeffField_neg_of_lt ν hω (show k - 1 < k by omega) x
    simp only [hkl, ite_true]
    rw [h4] at h1
    rw [sub_eq_iff_eq_add] at h1 h2
    rw [h1, h2]
    abel
  · simp only [hkl, ite_false, sub_zero]
    exact osa_coeffField_neg_of_lt ν hω (by omega) x

/-- The coefficient field of the flipped sample (`01-statements.tex:418`, `10:13–17`): each negated
shell `j_{m-k_i}` below the cutoff `l` contributes `-2 j_{m-k_i}`. -/
theorem soflip_coeffField (ν : ℝ) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    (m l : ℤ) {k₀ k₁ : ℕ} (hk : k₀ ≠ k₁) (b₀ b₁ : Bool) (x : Vec d) :
    coeffField ν l (flipShells m k₀ k₁ b₀ b₁ ω) x =
      coeffField ν l ω x - (if b₀ ∧ m - k₀ ≤ l then (2 : ℝ) • ω (m - k₀) x else 0) -
        (if b₁ ∧ m - k₁ ≤ l then (2 : ℝ) • ω (m - k₁) x else 0) := by
  have hne : (m - (k₁ : ℤ)) ≠ m - k₀ := by omega
  have hA := soflip_coeffField_osaNeg ν hω (m - k₀) l x
  have hB := soflip_coeffField_osaNeg ν ((soflip_lowerTailGood_osaNeg (m - (k₀ : ℤ))).2 hω) (m - k₁) l x
  have hC : osaNeg (m - (k₀ : ℤ)) ω (m - k₁) = ω (m - k₁) := by
    simp only [osaNeg, Function.update_of_ne hne]
  rw [hC] at hB
  have hD := soflip_coeffField_osaNeg ν hω (m - k₁) l x
  rw [soflip_eq]
  cases b₀ <;> cases b₁ <;>
    simp only [hk, ne_eq, not_false_eq_true, and_true, true_and, Bool.false_eq_true, false_and,
      ite_true, ite_false, id_eq, sub_zero, hB, hA, hD]


end IntermittentField
