module

public import MatrixChaos.Common.Euler.Defs.Product
public import MatrixChaos.Common.Law.Distribution
public import MatrixChaos.Frozen.Defs.IsSlBrownian
import MatrixChaos.Brownian.Api.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Finite-dimensional laws of Euler products

A finite family of Euler products is a measurable function of their joint list of increments.
The comparison of laws therefore also holds for entrywise (L^2) limits.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal

namespace MatrixChaos.Brownian

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {B' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}

/-- The joint law of a finite family of products of increment factors in specified orders. -/
theorem identDistrib_incrementProducts {κ : Type*} [Finite κ]
    (pairs : κ → List (ℝ≥0 × ℝ≥0)) (a : ℝ)
    (h : ∀ {n : ℕ} (s t : Fin n → ℝ≥0),
      IdentDistrib (fun ω j => B (t j) ω - B (s j) ω)
        (fun ω j => B' (t j) ω - B' (s j) ω) P P') :
    IdentDistrib (fun ω k => ((pairs k).map fun p => 1 + a • (B p.2 ω - B p.1 ω)).prod)
      (fun ω k => ((pairs k).map fun p => 1 + a • (B' p.2 ω - B' p.1 ω)).prod) P P' := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let I := Σ k, Fin (pairs k).length
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let p (j : Fin (Fintype.card I)) := (pairs (e.symm j).1).get (e.symm j).2
  let f (z : Fin (Fintype.card I) → Matrix (Fin d) (Fin d) ℝ) (k : κ) :=
    (List.ofFn fun j : Fin (pairs k).length => 1 + a • z (e ⟨k, j⟩)).prod
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hf : Measurable f := by
    refine Measurable.of_eval fun k => ?_
    dsimp only [f]
    rw [show (fun z : Fin (Fintype.card I) → Matrix (Fin d) (Fin d) ℝ =>
        (List.ofFn fun j : Fin (pairs k).length => 1 + a • z (e ⟨k, j⟩)).prod) =
        (fun z => ((List.ofFn fun j : Fin (pairs k).length =>
          fun z => 1 + a • z (e ⟨k, j⟩)).map fun g => g z).prod) by
      simp only [List.map_ofFn, Function.comp_def]]
    exact List.measurable_fun_prod _ fun g hg => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      exact ((measurable_pi_apply (e ⟨k, j⟩)).const_smul a).const_add 1
  have he (k : κ) (j : Fin (pairs k).length) : p (e ⟨k, j⟩) = (pairs k).get j := by
    dsimp only [p]
    rw [e.symm_apply_apply]
  have hl := (h (fun j => (p j).1) (fun j => (p j).2)).comp hf
  simp only [f, Function.comp_def, he, List.get_eq_getElem] at hl
  convert hl using 1
  · funext ω k
    exact congrArg List.prod (List.ofFn_getElem_eq_map (pairs k) _).symm
  · funext ω k
    exact congrArg List.prod (List.ofFn_getElem_eq_map (pairs k) _).symm

/-- Drivers with the same finite-dimensional increment laws have the same joint Euler limit law
for any finite family of sequences of partitions. -/
theorem identDistrib_eulerLimit_of_fdd [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {κ : Type*} [Finite κ] (π : κ → ℕ → List ℝ≥0)
    {L : κ → Ω → Matrix (Fin d) (Fin d) ℝ} {L' : κ → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ {n : ℕ} (s t : Fin n → ℝ≥0),
      IdentDistrib (fun ω j => B (t j) ω - B (s j) ω)
        (fun ω j => B' (t j) ω - B' (s j) ω) P P')
    (hL : ∀ k, TendstoInL2 P (fun n => eulerProd B (π k n)) atTop (L k))
    (hL' : ∀ k, TendstoInL2 P' (fun n => eulerProd B' (π k n)) atTop (L' k)) :
    IdentDistrib (fun ω k => L k ω) (fun ω k => L' k ω) P P' := by
  refine TendstoInL2.identDistrib_pi hL hL' fun n => ?_
  simpa only [eulerProd, one_smul] using
    identDistrib_incrementProducts (fun k => ((π k n).zip (π k n).tail).reverse) 1 h

/-- Joint laws of arbitrary finite families of Brownian increments, including overlapping ones. -/
theorem identDistrib_brownianIncrements {σS2 σΩ2 : ℝ}
    (hB : IsSlBrownian P B σS2 σΩ2) (hB' : IsSlBrownian P' B' σS2 σΩ2)
    {κ : Type*} [Finite κ] (a : ℝ) (s t : κ → ℝ≥0) :
    IdentDistrib (fun ω j => a • (B (t j) ω - B (s j) ω))
      (fun ω j => a • (B' (t j) ω - B' (s j) ω)) P P' := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let e : κ ⊕ κ ≃ Fin (Fintype.card (κ ⊕ κ)) := Fintype.equivFin _
  let f (z : Fin (Fintype.card (κ ⊕ κ)) → Matrix (Fin d) (Fin d) ℝ) (j : κ) :=
    a • (z (e (.inr j)) - z (e (.inl j)))
  let : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hf : Measurable f := Measurable.of_eval fun j =>
    ((measurable_pi_apply (e (.inr j))).sub (measurable_pi_apply (e (.inl j)))).const_smul a
  simpa only [f, Function.comp_def, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using
    (hB.identDistrib_fdd hB' (fun j => Sum.elim s t (e.symm j))).comp hf

end MatrixChaos.Brownian
