module

public import AnomalousScaling.Model.Core.Cubes
public import Homogenization.Sobolev.Foundations.AxisCube
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Smooth lattice partition of unity for a cube

The localized forcing in the proof of AZ Lemma 5.9(a), line 510, uses
lattice translates of one smooth cutoff and a finite box of centres.
-/

public section

open Homogenization Set
open scoped ContDiff

namespace AnomalousScaling.Prelim.Shell

private noncomputable def cap (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1) - Real.smoothTransition t

private theorem cap_eq_zero {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 1) : cap t = 0 := by
  by_cases h : t ≤ -1
  · rw [cap, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · have h' : 1 ≤ t := le_of_lt (lt_of_not_ge fun h' ↦ ht ⟨le_of_not_ge h, h'⟩)
    rw [cap, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h', sub_self]

private theorem contDiff_cap : ContDiff ℝ ∞ cap := by
  unfold cap
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub Real.smoothTransition.contDiff

private noncomputable def profile {d : ℕ} (x : Vec d) : ℝ :=
  ∏ i : Fin d, cap (x i)

private theorem contDiff_profile (d : ℕ) : ContDiff ℝ ∞ (profile (d := d)) := by
  unfold profile
  exact contDiff_prod fun i _ ↦ contDiff_cap.comp (contDiff_apply ℝ ℝ i)

private theorem tsupport_profile_subset (d : ℕ) :
    tsupport (profile (d := d)) ⊆ Set.pi univ (fun _ : Fin d ↦ Icc (-1 : ℝ) 1) := by
  apply closure_minimal _ (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
  intro x hx i _
  by_contra hi
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (cap_eq_zero hi))

private theorem sum_cap_eq_one (a : ℤ) (n : ℕ) (x : ℝ)
    (ha : a ≤ x) (hb : x + 1 ≤ (a : ℝ) + n) :
    ∑ j : Fin n, cap (x - (a + (j.val : ℤ) : ℤ)) = 1 := by
  let f (j : ℕ) := Real.smoothTransition (x - (a : ℝ) - (j : ℝ) + 1)
  have he (j : ℕ) : cap (x - (a + (j : ℤ) : ℤ)) = f j - f (j + 1) := by
    unfold cap f
    push_cast
    congr 2 <;> ring
  have htel (m : ℕ) : ∑ j ∈ Finset.range m, (f j - f (j + 1)) = f 0 - f m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    _ = ∑ j : Fin n, (f j.val - f (j.val + 1)) := Finset.sum_congr rfl fun j _ ↦ he j.val
    _ = f 0 - f n := by rw [Fin.sum_univ_eq_sum_range (fun j ↦ f j - f (j + 1)), htel]
    _ = 1 := by
      have hzero : f n = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        linarith
      have hone : f 0 = 1 := by
        apply Real.smoothTransition.one_of_one_le
        rw [Nat.cast_zero]
        linarith only [ha]
      rw [hzero, hone, sub_zero]

/-- A finite family of smooth lattice cutoffs for the axis cube. The family has
at most `3^d (1+S)^d` members and a dimension-only bound on the cutoffs and
their first derivatives. -/
theorem exists_shellPartition (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Vec d) (S : ℝ), 0 < S →
      ∃ (s : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → Vec d → ℝ),
        (s.card : ℝ) ≤ (3 : ℝ) ^ d * (1 + S) ^ d ∧
        (∀ z ∈ s, ContDiff ℝ ∞ (φ z) ∧
          tsupport (φ z) ⊆ AnomalousScaling.cube (fun i ↦ (z i : ℝ)) 1 ∧
          ∀ x, ‖φ z x‖ + ‖fderiv ℝ (φ z) x‖ ≤ C) ∧
        ∀ x ∈ axisCube b S, ∑ z ∈ s, φ z x = 1 := by
  classical
  let P : Vec d → ℝ := profile
  have hP : ContDiff ℝ ∞ P := contDiff_profile d
  have hC : HasCompactSupport P :=
    (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      isClosed_closure (tsupport_profile_subset d)
  obtain ⟨C₀, h₀⟩ := hC.exists_bound_of_continuous hP.continuous
  obtain ⟨C₁, h₁⟩ := (hC.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hP.continuous_fderiv (by simp))
  refine ⟨1 + max 0 C₀ + max 0 C₁, by positivity, ?_⟩
  intro b S hS
  let a (i : Fin d) : ℤ := ⌊b i⌋
  let n : ℕ := ⌈S⌉₊ + 2
  let e : (Fin d → Fin n) ↪ (Fin d → ℤ) :=
    ⟨fun j i ↦ a i + ((j i).val : ℤ), fun j j' he ↦ by
      funext i
      apply Fin.ext
      have h := congrFun he i
      change a i + ((j i).val : ℤ) = a i + ((j' i).val : ℤ) at h
      omega⟩
  let φ (z : Fin d → ℤ) (x : Vec d) := P (x - fun i ↦ (z i : ℝ))
  refine ⟨Finset.univ.map e, φ, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hceil := Nat.ceil_lt_add_one hS.le
    change (n : ℝ) ≤ _
    dsimp only [n]
    push_cast
    linarith
  · intro z _
    let v : Vec d := fun i ↦ (z i : ℝ)
    have hcomp : ContDiff ℝ ∞ (φ z) := hP.comp (contDiff_id.sub contDiff_const)
    refine ⟨hcomp, ?_, ?_⟩
    · have hclosed : IsClosed (Set.pi univ
          fun i : Fin d ↦ Icc (v i - 1) (v i + 1)) :=
        isClosed_set_pi fun _ _ ↦ isClosed_Icc
      apply (closure_minimal (s := Function.support (φ z)) (t := Set.pi univ
        fun i : Fin d ↦ Icc (v i - 1) (v i + 1)) ?_ hclosed).trans
      · intro x hx
        rw [AnomalousScaling.cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
        intro i
        have h := hx i (Set.mem_univ i)
        change v i - 1 ≤ x i ∧ x i ≤ v i + 1 at h
        simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, zpow_one]
        change -(1 / 2) * (3 : ℝ) < -v i + x i ∧ -v i + x i < 1 / 2 * 3
        constructor <;> linarith only [h.1, h.2]
      · intro x hx i _
        have hh := tsupport_profile_subset d (subset_tsupport _ hx) i (Set.mem_univ i)
        change (-1 : ℝ) ≤ x i - v i ∧ x i - v i ≤ 1 at hh
        constructor <;> linarith only [hh.1, hh.2]
    · intro x
      have hd : fderiv ℝ (φ z) x = fderiv ℝ P (x - v) := by
        simpa only [φ, v, sub_eq_add_neg, Function.comp_def] using
          (fderiv_comp_add_right (𝕜 := ℝ) (f := P) (x := x) (-v))
      rw [hd]
      exact (add_le_add (h₀ (x - v)) (h₁ (x - v))).trans (by
        linarith only [le_max_right 0 C₀, le_max_right 0 C₁])
  · intro x hx
    rw [Finset.sum_map]
    change (∑ j : Fin d → Fin n, ∏ i, cap (x i - (a i + ((j i).val : ℤ) : ℤ))) = 1
    rw [← Fintype.prod_sum (fun (i : Fin d) (j : Fin n) ↦
      cap (x i - (a i + (j.val : ℤ) : ℤ)))]
    refine Finset.prod_eq_one fun i _ ↦ sum_cap_eq_one (a i) n (x i) ?_ ?_
    · exact (Int.floor_le _).trans (hx i (Set.mem_univ i)).1.le
    · have hi := (hx i (Set.mem_univ i)).2
      have hf := Int.lt_floor_add_one (b i)
      have hn := Nat.le_ceil S
      dsimp only [a, n]
      push_cast
      linarith only [hi, hf, hn]

end AnomalousScaling.Prelim.Shell
