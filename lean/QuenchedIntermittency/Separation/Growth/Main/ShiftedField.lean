module

public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Second.Det
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.FirstOrder.OneShell3.Data
import AnomalousScaling.Block.Block.Resample

/-! # The shifted sample

The coefficients of the shifted sample in Proposition 10.3, Step 6
(`08-separation.tex:123`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open AnomalousScaling

namespace QuenchedIntermittency.Separation

private theorem qigrowC_shift_insert {d : ℕ} (ω : ℤ → ShellField d)
    (γ K : ℝ) (f : ShellField d) (I : Finset ℤ) (k : ℤ) :
    let ωI := qicm_addShells ω (qicm_shellShift γ f K I)
    let ωk := qicm_addShells ω (qicm_shellShift γ f K (insert k I))
    ωk = Function.update ωI k (ωk k) := by
  intro ωI ωk
  funext j
  by_cases hj : j = k
  · subst j
    rw [Function.update_self]
  · rw [Function.update_of_ne hj]
    apply ShellField.ext
    intro x
    simp only [ωk, ωI, qicm_addShells_apply, qicm_shellShift_apply, Finset.mem_insert, hj, false_or]

private theorem qigrowC_shifted_field_step {d : ℕ} (ω : ℤ → ShellField d)
    (ν γ K : ℝ) (f : ShellField d) (m : ℤ) (I : Finset ℤ) (k : ℤ)
    (hk : k ∉ I) (hkm : k ≤ m)
    (hgood : Cutoff.LowerTailGood (qicm_addShells ω (qicm_shellShift γ f K I))) (x : Vec d) :
    coeffField ν m (qicm_addShells ω (qicm_shellShift γ f K (insert k I))) x =
      coeffField ν m (qicm_addShells ω (qicm_shellShift γ f K I)) x +
        qicm_shellShift γ f K (insert k I) k x := by
  let ωI := qicm_addShells ω (qicm_shellShift γ f K I)
  let ωk := qicm_addShells ω (qicm_shellShift γ f K (insert k I))
  change coeffField ν m ωk x = coeffField ν m ωI x + _
  have hval : ωk k x - ωI k x = qicm_shellShift γ f K (insert k I) k x := by
    simp only [ωk, ωI, qicm_addShells_apply, qicm_shellShift_apply, hk, ite_false, add_zero,
      add_sub_cancel_left]
  have h := FirstOrder.os3_coeffField_update ν hgood hkm (ωk k) (ωI k) x
  change coeffField ν m (Function.update ωI k (ωk k)) x =
    coeffField ν m (Function.update ωI k (ωI k)) x + _ at h
  rw [← hval]
  rw [Function.update_eq_self] at h
  exact (congrArg (fun w : ℤ → ShellField d ↦ coeffField ν m w x)
    (qigrowC_shift_insert ω γ K f I k)).trans h

/-- Adding finitely many shifts preserves lower-tail summability. If the shifts
are at or below the cutoff, their sum adds to the cutoff coefficient field. -/
theorem qigrowC_shifted_field {d : ℕ} {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (ν γ K : ℝ) (f : ShellField d) (m : ℤ)
    (I : Finset ℤ) (hI : ∀ k ∈ I, k ≤ m) :
    let ω' := qicm_addShells ω (qicm_shellShift γ f K I)
    Cutoff.LowerTailGood ω' ∧
      ∀ x, coeffField ν m ω' x = coeffField ν m ω x + qigrowA_shiftSum γ f K I x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have he : qicm_addShells ω (qicm_shellShift γ f K ∅) = ω := by
      funext k
      apply ShellField.ext
      intro x
      simp only [qicm_addShells_apply, qicm_shellShift_apply, Finset.notMem_empty, ite_false, add_zero]
    rw [he]
    exact ⟨hω, fun x ↦ by simp only [qigrowA_shiftSum, Finset.sum_empty, add_zero]⟩
  | insert k I hk ih =>
    obtain ⟨hgood, hcoeff⟩ := ih (fun j hj ↦ hI j (Finset.mem_insert_of_mem hj))
    have hsum (x : Vec d) : qigrowA_shiftSum γ f K (insert k I) x =
        qicm_shellShift γ f K (insert k I) k x + qigrowA_shiftSum γ f K I x := by
      rw [qigrowA_shiftSum, Finset.sum_insert hk, qigrowA_shiftSum]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ by
        simp only [qicm_shellShift_apply, hj, Finset.mem_insert_of_mem hj, ite_true])
    constructor
    · rw [qigrowC_shift_insert ω γ K f I k]
      exact Block.blk_lowerTailGood_update hgood k _
    · intro x
      rw [qigrowC_shifted_field_step ω ν γ K f m I k hk (hI k (Finset.mem_insert_self k I)) hgood,
        hcoeff, hsum]
      ac_rfl

/-- The active indices lie below the top cutoff, and their number equals the
active depth in (e.sep.scales). -/
theorem qigrowC_active_indices {n m L Ds : ℤ} (hL : 0 ≤ L) (hDs : 0 < Ds)
    (hdepth : L + 2 + Ds ≤ m - n) :
    let S := qigrowA_count n m L Ds
    let I := qigrowA_prefix n m L Ds S
    (I.card : ℤ) = S ∧ ∀ k ∈ I, k < m := by
  intro S I
  obtain ⟨hS, _, _, htop⟩ := qigrowA_endpoints hDs hdepth
  change qigrowA_index n m L Ds S + L + 2 = m at htop
  have hmono := qigrowA_index_strictMono n m L hDs
  constructor
  · change ((Finset.image (qigrowA_index n m L Ds) (Finset.Icc 1 S)).card : ℤ) = S
    rw [Finset.card_image_of_injective _ hmono.injective, Int.card_Icc_of_le 1 S (by omega)]
    omega
  · intro k hk
    change k ∈ Finset.image (qigrowA_index n m L Ds) (Finset.Icc 1 S) at hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have := hmono.monotone (Finset.mem_Icc.mp hj).2
    omega

/-- The canonical solution on the shifted sample solves the shifted equation
with slope `e₁`, and its central-cell mean gradient is the shifted cell
matrix acting on `e₁`. -/
theorem qigrowC_shifted_solution {d : ℕ} [NeZero d] (M : ABKModel d)
    {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) (γ K : ℝ) (f : ShellField d)
    {m n : ℤ} (hnm : n ≤ m) (I : Finset ℤ) (hI : ∀ k ∈ I, k ≤ m) :
    let ω' := qicm_addShells ω (qicm_shellShift γ f K I)
    ∃ (u : H1Function (cube (0 : Vec d) m)),
      IsDivFormWeakSolutionOn (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x)
        (cube 0 m) u 0 ∧
      (∃ w : H10Function (cube (0 : Vec d) m),
        w.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) m)]
          fun x ↦ u.toFun x - vecDot (basisVec 0) x) ∧
      matVecMul (IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n) ω') (basisVec 0) =
        volumeAverageVec (cube 0 n) u.grad := by
  intro ω'
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω'
  let e : Vec d := basisVec 0
  have hU := cube_isDomain (0 : Vec d) m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω' hU.2.1
  obtain ⟨u, ⟨w, hw⟩, _, hg, hu⟩ := Weighted.exists_h1_of_isWeakSolution
    (compare_cube_domain (0 : Vec d) m).1 ((eq_solution_iff U hU a ha e 0 _).1 rfl)
  have heq : (fun x ↦ a x) = fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x :=
    funext (qigrowC_shifted_field hω M.nu γ K f m I hI).2
  have hweak : IsDivFormWeakSolutionOn a U u (0 : Vec d → Vec d) := fun φ ↦
    (hu φ).trans (congrArg Neg.neg (integral_congr_ae (by
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
      rw [hx])))
  refine ⟨u, heq ▸ hweak, ⟨w, Filter.Eventually.of_forall fun x ↦ ?_⟩, ?_⟩
  · change w.toFun x = u.toFun x - vecDot e x
    rw [congrFun hw x, add_sub_cancel_left]
  · have hsub := compare_cube_mono (0 : Vec d) hnm
    exact IntermittentField.extwo_cubeMatrix_eq_volumeAverage M m 0 ω' e hsub
      (ae_restrict_of_ae_restrict_of_subset hsub hg)

end QuenchedIntermittency.Separation
