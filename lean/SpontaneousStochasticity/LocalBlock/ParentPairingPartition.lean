module

public import SpontaneousStochasticity.LocalBlock.ParentPartition
import SpontaneousStochasticity.Dirmean.LocalPairing

/-! # The partition identity with the original signed top pairing -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Interfaces.Dirmean Pairing
open Algsuperdiff.Section4.Support

/-- Multiply the exact child partition by the scalar top normalization.
Every parent integral carries the original top test and the signed
product of the two gradients. -/
theorem localBlock_parentPairingPartition {d : ℕ} (m k k1 h : ℤ)
    (M N : ℕ) (hk1 : 1 ≤ k1)
    (hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1))
    (hN : 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (h - k - k1))
    (C : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) C ψ)
    (φ : {f // IsLocalPairingTest (m + h) (openCube (0 : Vec d) ((3 : ℝ) ^ (m + h))) f})
    (c : ℝ)
    (u v : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1)))) :
    let b := (3 : ℝ) ^ (m + k - 1)
    let L := (3 : ℝ) ^ (m + h)
    let B := (3 : ℝ) ^ (m + k + k1)
    let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
    let Qt := openCube (0 : Vec d) L
    let T := localBlock_assignedGroups d M N b L
    let S := localBlock_parentGrid d N
    let I (a : Fin d → ℤ) := c * (volume (openCube (0 : Vec d) B)).toReal⁻¹ *
      ∑ l ∈ localBlock_assignedChildren M b L a,
        ∫ x in openCube (y l) ((3 : ℝ) ^ (m + k)),
          (ψ (x - y l) * φ.1 x) * vecDot (u.grad x) (v.grad x)
    S ⊆ T ∧
    c * volumeAverage Qt (fun x => φ.1 x * vecDot (u.grad x) (v.grad x)) =
      (S.card : ℝ)⁻¹ * ∑ a ∈ T, I a := by
  intro b L B y Qt T S I
  let f (x : Vec d) := φ.1 x * vecDot (u.grad x) (v.grad x)
  have hV : Qt ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1)) :=
    Dirmean.dirichlet_openCube_mono 0 (by omega)
  obtain ⟨Bφ, hBφ⟩ := φ.2.2.1.exists_bound_of_continuous φ.2.1.continuous
  have hf : IntegrableOn f Qt :=
    ((integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).mono_set hV).bdd_mul
      φ.2.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hBφ)
  have hfs : tsupport f ⊆ Qt := (tsupport_mul_subset_left (f := φ.1)
    (g := fun x => vecDot (u.grad x) (v.grad x))).trans φ.2.2.2.1
  obtain ⟨hST, hpart⟩ := localBlock_parentPartition m k k1 h M N hk1 hM hN C ψ hψ f hf hfs
  refine ⟨hST, ?_⟩
  have he (a : Fin d → ℤ) : I a = c * ((volume (openCube (0 : Vec d) B)).toReal⁻¹ *
      ∑ l ∈ localBlock_assignedChildren M b L a, ∫ x in openCube (y l) ((3 : ℝ) ^ (m + k)),
        ψ (x - y l) * f x) := by
    unfold I
    rw [mul_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro l _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => mul_assoc _ _ _
  change c * volumeAverage Qt f = _
  rw [hpart]
  simp only [he, ← Finset.mul_sum]
  ring

end SpontaneousStochasticity.LocalBlock
