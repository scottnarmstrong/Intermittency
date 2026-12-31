module

public import IntermittentField.Exponents.Replacement.Multi
import IntermittentField.Local.Base.Comparison
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.Prelim.Perturb.ConstantSkew

/-!
# Lemma 8.3 from the bilinear estimate, for constant skew shifts

Lemma 8.3 (`sections/08-exponents.tex:100–138`) with a constant skew matrix `H_α` and a scale `σ_α` per
cube, for `r` cubes at once (`exrepl_energy_of_bilinear_multi`) and for one cube
(`exrepl_energy_of_bilinear`, the case `r = 1`): subtracting `H_α` from the field changes neither the equations
(`localBase_solution_sub_skew`) nor the symmetric part, and `Multi.lean` moves the shift of each cube into its
flux term. The bilinear estimate
(e.ex.bilinear) is a hypothesis of these theorems: they are **conditional**, the hypothesis is exactly the
conclusion of `exrepl_bilinear`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace IntermittentField

variable {d : ℕ}

/-- Lemma 8.3 (e.ex.replace) for `r` cubes `x_α + □_i` with pairwise disjoint `x_α + □_{i+2} ⊆ D`,
conditional on the bilinear estimate (e.ex.bilinear) in `hbil`: the constant `C` does not depend on `r`. -/
theorem exrepl_energy_of_bilinear_multi.{u} (d : ℕ) [NeZero d]
    (hbil : ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Vec d) (i : ℤ) (ν : ℝ) (a : CoeffField d) (σ Z : ℝ), 0 < ν →
      0 < σ → IsUniformlyElliptic (exreplAnnulus x₀ i) a →
      (∀ᵐ p ∂volume.restrict (exreplAnnulus x₀ i), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre x₀ i k) (i - 2) a σ ≤ Z) →
      ∀ f g : H1Function (exreplAnnulus x₀ i),
        IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) f 0 →
        IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) g 0 →
        ∃ c : ℝ, |∫ p in exreplAnnulus x₀ i, vecDot (exreplGrad (exreplCutoff x₀ i) p)
            (matVecMul (a p) (f.grad p)) * (g p - c)| ≤
          C * Z ^ 2 * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p)) *
            √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Vec d)), IsOpenBoundedConvexDomain D → ∀ (ι : Type u) [Fintype ι]
      (x : ι → Vec d) (i : ℤ), (∀ α, cube (x α) (i + 2) ⊆ D) →
      Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (i + 2)) → ∀ (ν : ℝ), 0 < ν →
      ∀ (a a' : CoeffField d), IsUniformlyElliptic D a →
      (∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict D, (∀ α, p ∉ cube (x α) i) → a p = a' p) →
      ∀ u v : H1Function D, IsDivFormWeakSolutionOn a D u 0 → IsDivFormWeakSolutionOn a' D v 0 →
      (∃ w : H10Function D, w.toH1Function = u - v) →
      ∀ H : ι → Mat d, (∀ α, matTranspose (H α) = -H α) → ∀ (σ Z : ι → ℝ), (∀ α, 0 < σ α) →
      (∀ α, ∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre (x α) i k) (i - 2)
        (fun p ↦ a p - H α) (σ α) ≤ Z α) →
      Integrable (fun p ↦ ν * vecNormSq (u.grad p)) (volume.restrict D) ∧
      Integrable (fun p ↦ ν * vecNormSq ((u - v).grad p)) (volume.restrict D) ∧
      (∑ α, ∫ p in cube (x α) i, ν * vecNormSq (u.grad p)) +
        (∫ p in D \ ⋃ α, cube (x α) (i + 2), ν * vecNormSq ((u - v).grad p)) ≤
      C * ∑ α, Z α ^ 4 * ∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p) := by
  obtain ⟨C, hC, HC⟩ := hbil
  refine ⟨9 * (max C 1) ^ 2, by positivity, fun D hD ι _ x i hQ hdisj ν hν a a' ha hsym hag u v hu hv hw
    H hH σ Z hσ hZ ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict D) := hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hZ1 : ∀ α, 1 ≤ Z α := fun α ↦ by
    have h0 : (fun _ : Fin d ↦ (27 : ℤ)) ∈ exreplIdx d := by
      simp only [exreplIdx, Set.mem_ofPred_eq, Int.cast_ofNat]
      rw [pi_norm_const]
      norm_num
    have := hZ α _ h0
    have := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1
      (exreplCentre (x α) i fun _ ↦ (27 : ℤ)) (i - 2) (fun p ↦ a p - H α) (σ α)
    linarith
  have hA : ∀ α, 1 ≤ max C 1 * Z α ^ 2 := fun α ↦
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (hZ1 α))
  have hcore := exrepl_energy_core_multi hD hQ hdisj ha hν.le hsym hag hu hv hw hH hA
    (fun α f g hf hg ↦ by
      have hAD : exreplAnnulus (x α) i ⊆ D := (exreplAnnulus_subset (x α) i).trans (hQ α)
      have hneg : matTranspose (-H α) = -(-H α) :=
        (Matrix.transpose_neg (H α)).trans (congrArg Neg.neg (hH α))
      have haH : IsUniformlyElliptic D (fun p ↦ a p - H α) := by
        simpa only [sub_eq_add_neg] using ha.add_constant_skew hneg
      have haA : IsUniformlyElliptic (exreplAnnulus (x α) i) (fun p ↦ a p - H α) :=
        ⟨fun p q ↦ (haH.1 p q).mono_measure (Measure.restrict_mono hAD le_rfl),
          haH.2.imp fun lam hl ↦ ⟨hl.1, ae_restrict_of_ae_restrict_of_subset hAD hl.2⟩⟩
      have hsymA : ∀ᵐ p ∂volume.restrict (exreplAnnulus (x α) i),
          symmPart (a p - H α) = ν • (1 : Mat d) :=
        (ae_restrict_of_ae_restrict_of_subset hAD hsym).mono fun p hp ↦ by
          rw [FirstOrder.foSymmPart_sub (hH α), hp]
      obtain ⟨c, hc⟩ := HC (x α) i ν (fun p ↦ a p - H α) (σ α) (Z α) hν (hσ α) haA hsymA (hZ α) f g hf hg
      refine ⟨c, hc.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (sq_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.trans (le_of_eq ?_)⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- Lemma 8.3 (e.ex.replace), conditional on the bilinear estimate (e.ex.bilinear) in `hbil`: the case
`r = 1` of `exrepl_energy_of_bilinear_multi`. -/
theorem exrepl_energy_of_bilinear (d : ℕ) [NeZero d]
    (hbil : ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Vec d) (i : ℤ) (ν : ℝ) (a : CoeffField d) (σ Z : ℝ), 0 < ν →
      0 < σ → IsUniformlyElliptic (exreplAnnulus x₀ i) a →
      (∀ᵐ p ∂volume.restrict (exreplAnnulus x₀ i), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre x₀ i k) (i - 2) a σ ≤ Z) →
      ∀ f g : H1Function (exreplAnnulus x₀ i),
        IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) f 0 →
        IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) g 0 →
        ∃ c : ℝ, |∫ p in exreplAnnulus x₀ i, vecDot (exreplGrad (exreplCutoff x₀ i) p)
            (matVecMul (a p) (f.grad p)) * (g p - c)| ≤
          C * Z ^ 2 * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p)) *
            √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Vec d)), IsOpenBoundedConvexDomain D → ∀ (x₀ : Vec d) (i : ℤ),
      cube x₀ (i + 2) ⊆ D → ∀ (ν : ℝ), 0 < ν → ∀ (a a' : CoeffField d),
      IsUniformlyElliptic D a →
      (∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict D, p ∉ cube x₀ i → a p = a' p) →
      ∀ u v : H1Function D, IsDivFormWeakSolutionOn a D u 0 → IsDivFormWeakSolutionOn a' D v 0 →
      (∃ w : H10Function D, w.toH1Function = u - v) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      (∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre x₀ i k) (i - 2)
        (fun p ↦ a p - H) σ ≤ Z) →
      ∫ p in cube x₀ i, ν * vecNormSq (u.grad p) ≤
        C * Z ^ 4 * ∫ p in exreplAnnulus x₀ i, ν * vecNormSq (v.grad p) := by
  obtain ⟨C, hC, HM⟩ := exrepl_energy_of_bilinear_multi d hbil
  refine ⟨C, hC, fun D hD x₀ i hQ ν hν a a' ha hsym hag u v hu hv hw H hH σ Z hσ hZ ↦ ?_⟩
  obtain ⟨-, -, h⟩ := HM D hD Unit (fun _ ↦ x₀) i (fun _ ↦ hQ)
    (fun α β hne ↦ absurd (Subsingleton.elim α β) hne) ν hν a a' ha hsym
    (hag.mono fun p hp hp' ↦ hp (hp' ())) u v hu hv hw (fun _ ↦ H) (fun _ ↦ hH) (fun _ ↦ σ) (fun _ ↦ Z) (fun _ ↦ hσ) (fun _ ↦ hZ)
  have h0 : 0 ≤ ∫ p in D \ ⋃ _ : Unit, cube x₀ (i + 2), ν * vecNormSq ((u - v).grad p) :=
    integral_nonneg fun p ↦ mul_nonneg hν.le (vecNormSq_nonneg _)
  simp only [Fintype.sum_unique] at h
  rw [mul_assoc]
  linarith

end IntermittentField
