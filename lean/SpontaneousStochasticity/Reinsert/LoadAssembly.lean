module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Reinsert.LoadMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Addition of the two centered reinsertion loads -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup
open scoped ENNReal

private theorem reinsertion_holder_seminorm_add {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (U : Set (Vec d)) (α : ℝ) (F G : Vec d → E) :
    Pairing.pairingHolderSeminormOn U α (F + G) ≤
      Pairing.pairingHolderSeminormOn U α F + Pairing.pairingHolderSeminormOn U α G := by
  unfold Pairing.pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hxy => ?_
  let r := euclideanDist x y ^ α
  have hr : 0 ≤ r := Real.rpow_nonneg (euclideanDist_nonneg x y) _
  change ENNReal.ofReal (‖(F x + G x) - (F y + G y)‖ / r) ≤ _
  rw [add_sub_add_comm]
  apply le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (norm_add_le (F x - F y) (G x - G y)) hr))
  rw [add_div, ENNReal.ofReal_add (div_nonneg (norm_nonneg _) hr)
    (div_nonneg (norm_nonneg _) hr)]
  have hp (f : Vec d → E) :
      ENNReal.ofReal (‖f x - f y‖ / r) ≤
        ⨆ a ∈ U, ⨆ b ∈ U, ⨆ _ : a ≠ b,
          ENNReal.ofReal (‖f a - f b‖ / euclideanDist a b ^ α) := by
    refine le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy ?_)))
    rw [iSup_pos hxy]
  exact add_le_add (hp F) (hp G)

private theorem reinsertion_fractional_seminorm_add {d : ℕ} (z : Vec d) (j : ℤ)
    (F G : Vec d → Vec d) :
    blockFractionalSeminorm z j (F + G) ≤
      blockFractionalSeminorm z j F + blockFractionalSeminorm z j G := by
  unfold blockFractionalSeminorm cubeEuclideanWspESeminorm
  have hk (s : FractionalOrder) (p : FiniteLpExponent) :
      cubeEuclideanWspKernel s p (fun x => (F + G) (x + z)) =
        cubeEuclideanWspKernel s p (fun x => F (x + z)) +
          cubeEuclideanWspKernel s p (fun x => G (x + z)) := by
    funext xy
    simp only [cubeEuclideanWspKernel_apply, Pi.add_apply, add_sub_add_comm,
      ← HilbertVec.ofVecL_apply, map_add, smul_add]
  rw [hk]
  apply eLpNorm_add_le
  norm_num [FiniteLpExponent.two_exponent]

/-- The sum of the scaled Hölder and fractional seminorms is subadditive on
the two centered terms of the load in sections/05-contraction.tex:309–311. -/
theorem reinsertion_scaled_load_seminorm_add {d : ℕ} (m j : ℤ) (z : Vec d) (σ β : ℝ)
    (F G : Vec d → Vec d) :
    let U := openCube z ((3 : ℝ) ^ j)
    let N := fun g => ENNReal.ofReal σ⁻¹ *
      (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g) +
      ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j g)
    N (F + G) ≤ N F + N G := by
  intro U N
  have hFG : HilbertVec.ofVec ∘ (F + G) = HilbertVec.ofVec ∘ F + HilbertVec.ofVec ∘ G := by
    funext x
    exact (HilbertVec.ofVecL d).map_add (F x) (G x)
  dsimp only [N]
  rw [hFG]
  have hh := reinsertion_holder_seminorm_add U (1 - β)
    (HilbertVec.ofVec ∘ F) (HilbertVec.ofVec ∘ G)
  have hf := reinsertion_fractional_seminorm_add z j F G
  simp only [← mul_add]
  rw [← add_add_add_comm]
  gcongr <;> rw [← mul_add] <;> gcongr

/-- Subadditive scaled seminorms preserve the probability exponent when the
two terms are combined. This keeps the first-load exponents below 24 and the
even-load exponent at 24/5. -/
theorem reinsertion_scaled_load_sum_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (m j : ℤ) (z : Vec d) (σ β : ℝ) (F G : Ω → Vec d → Vec d) :
    let U := openCube z ((3 : ℝ) ^ j)
    let N := fun g => ENNReal.ofReal σ⁻¹ *
      (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g) +
      ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j g)
    let NF := N ∘ F
    let NG := N ∘ G
    let NS := N ∘ (F + G)
    AEMeasurable NS μ → MemLp NF p μ → MemLp NG p μ →
      MemLp NS p μ ∧ eLpNorm NS p μ ≤ eLpNorm NF p μ + eLpNorm NG p μ := by
  intro U N NF NG NS hS hF hG
  have hle : ∀ᵐ ω ∂μ, ‖NS ω‖ₑ ≤ ‖(NF + NG) ω‖ₑ := by
    exact Filter.Eventually.of_forall fun ω =>
      reinsertion_scaled_load_seminorm_add m j z σ β (F ω) (G ω)
  have hn := eLpNorm_mono_enorm_ae (p := p) hS.aestronglyMeasurable hle
  exact ⟨memLp_iff.mpr (hn.trans_lt (hF.add hG).eLpNorm_lt_top),
    hn.trans (eLpNorm_add_le hp)⟩

/-- The order-24/5 seminorm of the actual two-term centered even load, and
its order-four moment after weighting by the radial defect factor. Here
`k` and `B` are the signed lower and upper increments, and `v` and `w`
are the odd and even potentials in sections/05-contraction.tex:311,346. -/
theorem reinsertion_even_load_sum_moments {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (m j : ℤ)
    (z : Vec d) (σ β : ℝ) (k B : Ω → CoeffField d)
    (v w : Ω → Vec d → ℝ) (E : Ω → ℝ≥0∞) :
    let U := openCube z ((3 : ℝ) ^ j)
    let L := fun (H : Ω → CoeffField d) (f : Ω → Vec d → ℝ) ω x =>
      (f ω x - volumeAverage U (f ω)) • blockColumnDivergence (H ω) x
    let N := fun g => ENNReal.ofReal σ⁻¹ *
      (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g) +
      ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j g)
    let NF := N ∘ L k v
    let NG := N ∘ L B w
    let NS := N ∘ (L k v + L B w)
    let W := fun ω => 1 + E ω ^ 2
    let p := ENNReal.ofReal (24 / 5)
    let K := eLpNorm NF p μ + eLpNorm NG p μ
    AEMeasurable NS μ → MemLp NF p μ → MemLp NG p μ → MemLp E 48 μ →
      (MemLp NS p μ ∧ eLpNorm NS p μ ≤ K) ∧
      (MemLp W 24 μ ∧ eLpNorm W 24 μ ≤ 1 + eLpNorm E 48 μ ^ 2) ∧
      (MemLp (fun ω => W ω * NS ω) 4 μ ∧
        eLpNorm (fun ω => W ω * NS ω) 4 μ ≤ (1 + eLpNorm E 48 μ ^ 2) * K) := by
  intro U L N NF NG NS W p K hmeas hF hG hE
  have hp : (1 : ℝ≥0∞) ≤ p := by
    change 1 ≤ ENNReal.ofReal (24 / 5)
    norm_num
  have hsum : MemLp NS p μ ∧ eLpNorm NS p μ ≤ K :=
    reinsertion_scaled_load_sum_moment hp m j z σ β (L k v) (L B w) hmeas hF hG
  have hW : MemLp W 24 μ ∧ eLpNorm W 24 μ ≤ 1 + eLpNorm E 48 μ ^ 2 :=
    reinsertion_even_defect_factor_moment hE
  have hweighted := reinsertion_weighted_even_load_moment hsum.1 hW.1
  exact ⟨hsum, hW, hweighted.1, hweighted.2.trans (by gcongr; exacts [hW.2, hsum.2])⟩

end SpontaneousStochasticity.Reinsert
