module

public import SpontaneousStochasticity.Interfaces.Current
import Mathlib.Topology.Algebra.Module.Basic

/-! # The sequential description of the Hölder closure of smooth vector tests -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization
open scoped Topology

variable {d : ℕ}

/-- Bounds on the supremum and Hölder seminorm of a vector test on the given set. -/
@[expose] def CurrentTestBounds (U : Set (Vec d)) (beta A L : ℝ) (V : Vec d → Vec d) : Prop :=
  (∀ x ∈ U, ‖HilbertVec.ofVec (V x)‖ ≤ A) ∧
  ∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (V x - V y)‖ ≤ L * ‖HilbertVec.ofVec (x - y)‖ ^ beta

variable {U : Set (Vec d)} {beta A L A' L' : ℝ} {V W : Vec d → Vec d}

theorem CurrentTestBounds.add (hV : CurrentTestBounds U beta A L V)
    (hW : CurrentTestBounds U beta A' L' W) : CurrentTestBounds U beta (A + A') (L + L') (V + W) := by
  constructor
  · intro x hx
    change ‖HilbertVec.ofVec (V x) + HilbertVec.ofVec (W x)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (hV.1 x hx) (hW.1 x hx))
  · intro x hx y hy
    change ‖HilbertVec.ofVec ((V x + W x) - (V y + W y))‖ ≤ _
    rw [show (V x + W x) - (V y + W y) = (V x - V y) + (W x - W y) by abel]
    change ‖HilbertVec.ofVec (V x - V y) + HilbertVec.ofVec (W x - W y)‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add (hV.2 x hx y hy) (hW.2 x hx y hy)).trans_eq (add_mul ..).symm)

theorem CurrentTestBounds.smul (hV : CurrentTestBounds U beta A L V) (c : ℝ) :
    CurrentTestBounds U beta (|c| * A) (|c| * L) (c • V) := by
  constructor
  · intro x hx
    change ‖c • HilbertVec.ofVec (V x)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hV.1 x hx) (abs_nonneg _)
  · intro x hx y hy
    change ‖HilbertVec.ofVec (c • V x - c • V y)‖ ≤ _
    rw [← smul_sub]
    change ‖c • HilbertVec.ofVec (V x - V y)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hV.2 x hx y hy) (abs_nonneg _)

theorem CurrentTestBounds.neg (hV : CurrentTestBounds U beta A L V) :
    CurrentTestBounds U beta A L (-V) := by
  convert hV.smul (-1) using 1 <;> simp

theorem CurrentTestBounds.sub (hV : CurrentTestBounds U beta A L V)
    (hW : CurrentTestBounds U beta A' L' W) : CurrentTestBounds U beta (A + A') (L + L') (V - W) := by
  rw [sub_eq_add_neg]
  exact hV.add hW.neg

theorem CurrentTestBounds.mono (hV : CurrentTestBounds U beta A L V) (hA : A ≤ A') (hL : L ≤ L') :
    CurrentTestBounds U beta A' L' V :=
  ⟨fun x hx => (hV.1 x hx).trans hA, fun x hx y hy =>
    (hV.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Smooth compactly supported approximants converging in the supremum and
Hölder seminorms on the given set. -/
@[expose] def CurrentTestApproximation (U : Set (Vec d)) (beta : ℝ)
    (V : Vec d → Vec d) (F : ℕ → Vec d → Vec d) : Prop :=
  (∀ (n : ℕ) (k : Fin d), ContDiff ℝ (⊤ : ℕ∞) (fun x => F n x k) ∧
    HasCompactSupport (fun x => F n x k)) ∧
  ∀ eps > 0, ∀ᶠ n in atTop, CurrentTestBounds U beta eps eps (F n - V)

variable {F G : ℕ → Vec d → Vec d}

theorem CurrentTestApproximation.add (hF : CurrentTestApproximation U beta V F)
    (hG : CurrentTestApproximation U beta W G) :
    CurrentTestApproximation U beta (V + W) (fun n => F n + G n) := by
  constructor
  · intro n k
    exact ⟨(hF.1 n k).1.add (hG.1 n k).1, (hF.1 n k).2.add (hG.1 n k).2⟩
  · intro eps heps
    have hh := half_pos heps
    filter_upwards [hF.2 (eps / 2) hh, hG.2 (eps / 2) hh] with n hn hm
    have he : F n + G n - (V + W) = (F n - V) + (G n - W) := by abel
    simpa only [he, add_halves] using hn.add hm

theorem CurrentTestApproximation.smul (hF : CurrentTestApproximation U beta V F) (c : ℝ) :
    CurrentTestApproximation U beta (c • V) (fun n => c • F n) := by
  constructor
  · intro n k
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => c • F n x k) ∧ HasCompactSupport (fun x => c • F n x k)
    exact ⟨(hF.1 n k).1.const_smul c, HasCompactSupport.comp_left (hF.1 n k).2 (smul_zero c)⟩
  · intro eps heps
    let a := eps / (1 + |c|)
    have ha : 0 < a := div_pos heps (by positivity)
    have hca : |c| * a ≤ eps := by
      dsimp only [a]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [heps])
    filter_upwards [hF.2 a ha] with n hn
    rw [← smul_sub]
    exact (hn.smul c).mono hca hca

/-- A smooth compactly supported test represents a point of the Hölder closure
through its constant approximating sequence. -/
theorem current_const_test_approximation (hV : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => V x k) ∧
    HasCompactSupport (fun x => V x k)) : CurrentTestApproximation U beta V (fun _ => V) := by
  refine ⟨fun _ k => hV k, fun eps he => Eventually.of_forall fun _ => ?_⟩
  refine ⟨fun x _ => ?_, fun x _ y _ => ?_⟩
  · simpa only [sub_self, Pi.zero_apply, show HilbertVec.ofVec (0 : Vec d) = 0 from rfl, norm_zero] using he.le
  · simpa only [sub_self, Pi.zero_apply, show HilbertVec.ofVec (0 : Vec d) = 0 from rfl, norm_zero] using
      mul_nonneg he.le (Real.rpow_nonneg (norm_nonneg (HilbertVec.ofVec (x - y))) beta)

/-- The Hölder closure of smooth tests, represented by fields on the ambient
space and measured on the given set. The seminorm ignores values outside this set. -/
@[expose] def currentHolderClosure (U : Set (Vec d)) (beta : ℝ) : Submodule ℝ (Vec d → Vec d) where
  carrier := {V | ∃ F, CurrentTestApproximation U beta V F}
  zero_mem' := by
    refine ⟨fun _ => 0, current_const_test_approximation (V := (0 : Vec d → Vec d)) ?_⟩
    intro k
    exact ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := by
    intro V W hV hW
    obtain ⟨F, hF⟩ := hV
    obtain ⟨G, hG⟩ := hW
    exact ⟨_, hF.add hG⟩
  smul_mem' := by
    intro c V hV
    obtain ⟨F, hF⟩ := hV
    exact ⟨_, hF.smul c⟩

end SpontaneousStochasticity.Current
