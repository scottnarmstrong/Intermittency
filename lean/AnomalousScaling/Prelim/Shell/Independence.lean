module

public import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Model.Core.Facts
import Mathlib.Data.Int.ModEq

/-!
# Finite-range independence of one-shell restrictions

Restrictions to a family of separated sets are jointly independent. Residues of
lattice centres give finitely many separated families for AZ Lemma 5.9(b).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise

namespace AnomalousScaling.Prelim.Shell

variable {d : ℕ}

private theorem restriction_comap (k : ℤ) (U : Set (Vec d)) :
    MeasurableSpace.comap (fun (ω : ℤ → ShellField d) (x : U) ↦ ω k x) inferInstance =
      ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_subtype'' U (fun x ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance)

private theorem restriction_comap_le (M : ABKModel d) (k : ℤ) {U W : Set (Vec d)}
    (hUW : U ⊆ W) :
    MeasurableSpace.comap (fun (ω : ℤ → ShellField d) (x : U) ↦ ω k x) inferInstance
      ≤ sigmaLE M k W := by
  rw [restriction_comap, sigmaLE, completion]
  apply le_sup_of_le_left
  refine iSup₂_le fun x hx ↦ le_iSup₂_of_le k le_rfl ?_
  exact le_iSup₂ (f := fun y (_ : y ∈ W) ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k y) inferInstance) x (hUW hx)

/-- Restrictions of the same shell to sets at least one dependence range apart are
jointly independent. -/
theorem iIndepFun_shellRestrictions (M : ABKModel d) (hrange : PointRangeDependence M)
    (k : ℤ) {ι : Type*} (U : ι → Set (Vec d)) (hU : ∀ i, MeasurableSet (U i))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j,
      Real.sqrt d * (3 : ℝ) ^ k ≤ Book.Ch02.vecNorm (x - y)) :
    iIndepFun (fun (i : ι) (ω : ℤ → ShellField d) (x : U i) ↦ ω k x) M.P.toMeasure := by
  classical
  rw [iIndepFun_iff]
  intro s A hA
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let V : Set (Vec d) := ⋃ j ∈ s, U j
    have hV : MeasurableSet V := s.measurableSet_biUnion fun j _ ↦ hU j
    have h := indep_sigmaLE M hrange k (hU i) hV (by
      intro x hx y hy
      rcases Set.mem_iUnion₂.1 hy with ⟨j, hj, hyj⟩
      exact hsep i j (fun e ↦ hi (e ▸ hj)) x hx y hyj)
    have hAi : MeasurableSet[sigmaLE M k (U i)] (A i) :=
      restriction_comap_le M k Set.Subset.rfl _ (hA i (Finset.mem_insert_self _ _))
    have hAs : MeasurableSet[sigmaLE M k V] (⋂ j ∈ s, A j) :=
      s.measurableSet_biInter fun j hj ↦ restriction_comap_le M k (fun x hx ↦ Set.mem_iUnion₂.2 ⟨j, hj, hx⟩)
        _ (hA j (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, (Indep_iff _ _ _).1 h _ _ hAi hAs,
      ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))]

/-- Centres with equal coordinate residues modulo `d + 3` have separated enlarged cubes. -/
theorem shellCube_separated_of_emod_eq (k : ℤ) {z z' : Fin d → ℤ} (hne : z ≠ z')
    (hmod : ∀ i, z i % (d + 3 : ℤ) = z' i % (d + 3 : ℤ))
    {x y : Vec d} (hx : x ∈ cube ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) (k + 1))
    (hy : y ∈ cube ((3 : ℝ) ^ k • fun i ↦ (z' i : ℝ)) (k + 1)) :
    Real.sqrt d * (3 : ℝ) ^ k ≤ Book.Ch02.vecNorm (x - y) := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ z' i := by
    by_contra! h
    exact hne (funext h)
  let N := (d + 3 : ℤ)
  have hm : z' i ≡ z i [ZMOD N] := (hmod i).symm
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.1 hm
  have hq0 : q ≠ 0 := by
    intro he
    rw [he, mul_zero, sub_eq_zero] at hq
    exact hi hq
  have hq' : (1 : ℤ) ≤ |q| := by
    have := abs_pos.2 hq0
    omega
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have habs : (d + 3 : ℝ) ≤ |(z i : ℝ) - (z' i : ℝ)| := by
    have h : N ≤ |z i - z' i| := by
      rw [hq, abs_mul, abs_of_nonneg hN]
      exact le_mul_of_one_le_right hN hq'
    exact_mod_cast h
  have hpow : 0 < (3 : ℝ) ^ k := zpow_pos (by norm_num) _
  have near (v : Vec d) (a : Fin d → ℤ)
      (hv : v ∈ cube ((3 : ℝ) ^ k • fun j ↦ (a j : ℝ)) (k + 1)) :
      |v i - (3 : ℝ) ^ k * a i| ≤ (3 / 2) * (3 : ℝ) ^ k := by
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hv
    have h := hv i
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at h
    exact abs_le.2 ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hgap : (d : ℝ) * (3 : ℝ) ^ k ≤ |x i - y i| := by
    have htri := (abs_add_le (((3 : ℝ) ^ k * z i - x i) + (x i - y i))
      (y i - (3 : ℝ) ^ k * z' i)).trans
      (add_le_add (abs_add_le _ _) (le_refl |y i - (3 : ℝ) ^ k * z' i|))
    have e : (3 : ℝ) ^ k * z i - x i + (x i - y i) + (y i - (3 : ℝ) ^ k * z' i) =
        (3 : ℝ) ^ k * ((z i : ℝ) - (z' i : ℝ)) := by ring
    rw [e, abs_mul, abs_of_pos hpow, abs_sub_comm ((3 : ℝ) ^ k * z i) (x i)] at htri
    have hlow := mul_le_mul_of_nonneg_left habs hpow.le
    linarith only [htri, hlow, near x z hx, near y z' hy]
  have hsqrt : Real.sqrt d ≤ (d : ℝ) := by
    by_cases hd : d = 0
    · simp [hd]
    · have h : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
      rw [Real.sqrt_le_iff, pow_two]
      exact ⟨le_trans zero_le_one h, le_mul_of_one_le_right (le_trans zero_le_one h) h⟩
  exact ((mul_le_mul_of_nonneg_right hsqrt hpow.le).trans hgap).trans
    (PiLp.norm_apply_le (WithLp.toLp 2 (x - y)) i)

end AnomalousScaling.Prelim.Shell
