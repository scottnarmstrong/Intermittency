module

public import SpontaneousStochasticity.Bilinear.Partition
public import SpontaneousStochasticity.Bilinear.LocalEnergy
import SpontaneousStochasticity.Bilinear.SplitIntegral

/-! # The spatial split of the viscosity-weighted gradient pairing -/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization MeasureTheory PairingScaling Set
open scoped ENNReal

/-- Use the finite interior partition and keep the residual on the
boundary layer, as in sections/06-rate.tex:354–358. -/
theorem bilinear_spatial_split {d : ℕ} {R : ℝ} (n : ℤ)
    (Z : Finset (Fin d → ℤ)) (χ : (Fin d → ℤ) → Vec d → ℝ)
    (p : Vec d → ℝ) :
    let a := (3 : ℝ) ^ n
    let Q := openCube (0 : Vec d) R
    let core := openCube (0 : Vec d) (R - 18 * a)
    let H := Q \ core
    let z (k : Fin d → ℤ) : Vec d := fun i => a / 3 * (k i : ℝ)
    let Qk (k : Fin d → ℤ) := openCube (z k) a
    IntegrableOn p Q →
    (∀ k ∈ Z, Measurable (χ k) ∧ (∃ C : ℝ, ∀ x, ‖χ k x‖ ≤ C) ∧
      tsupport (χ k) ⊆ Qk k ∧ Qk k ⊆ Q) →
    (∀ x ∈ core, ∑ k ∈ Z, χ k x = 1) →
      (∫ x in Q, p x) =
        (∫ x in H, (1 - ∑ k ∈ Z, χ k x) * p x) +
          ∑ k ∈ Z, ∫ x in Qk k, χ k x * p x := by
  intro a Q core H z Qk hp hk hcover
  let μ := volume.restrict Q
  have hcore : MeasurableSet core :=
    MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo
  have hq (k : Fin d → ℤ) : MeasurableSet (Qk k) :=
    MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo
  have hχ (k : Fin d → ℤ) (h : k ∈ Z) : Integrable (fun x => χ k x * p x) μ := by
    obtain ⟨hm, ⟨C, hC⟩, _, _⟩ := hk k h
    have h := hp.mul_of_top_left (memLp_top_of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC))
    change Integrable (χ k * p) μ
    rwa [mul_comm]
  have hsplit := bilinear_split_integral (μ := μ) Z coreᶜ hcore.compl p hp Qk χ
    (fun k _ => hq k) hχ
    (fun k h x hx => image_eq_zero_of_notMem_tsupport (fun hm => hx ((hk k h).2.2.1 hm)))
    (fun x hx => hcover x (notMem_compl_iff.mp hx))
  have hμ : μ.restrict coreᶜ = volume.restrict H := by
    rw [Measure.restrict_restrict hcore.compl, inter_comm]
    rfl
  rw [hμ] at hsplit
  rw [hsplit]
  congr 1
  apply Finset.sum_congr rfl
  intro k h
  rw [Measure.restrict_restrict (hq k), inter_eq_left.mpr ((hk k h).2.2.2)]

end SpontaneousStochasticity.Bilinear
