module

public import IntermittentField.Signed.Pairing.Fun
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# The pairing of `Φ ↦ ⟨Φ, F⟩` with `g`

`sections/07-inviscid.tex:190–196`: for `F ∈ L²` and `g` compactly supported with entries in `H^s` (`s ≥ 0`),
the `H^{-s}`–`H^s` pairing of the functional `Φ ↦ ∫ Φ : F` with `g` is `∫ g : F` (`sgpair_funPairing`).
-/

public section

namespace IntermittentField

open MeasureTheory Filter Topology SpontaneousStochasticity MatrixChaos Homogenization
open scoped ENNReal

variable {d : ℕ}

/-- `funPairing` is the sum of the entrywise integrals when these are integrable. -/
theorem sgpair_funPairing_eq {G F : EuclideanSpace ℝ (Fin d) → Mat d}
    (h : ∀ i j, Integrable (fun x ↦ G x i j * F x i j)) :
    funPairing G F = ∑ i, ∑ j, ∫ x, G x i j * F x i j := by
  simp only [funPairing, frob_eq_sum_entries]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ h i j

/-- **The pairing with an `L²` field** (07:190–196): `⟨Φ ↦ ∫ Φ : F, g⟩_{H^{-s},H^s} = ∫ g : F`, for `g`
compactly supported (this hypothesis is needed because the density of test functions is proved only for
compactly supported `g`). -/
theorem sgpair_funPairing {s : ℝ} (hs : 0 ≤ s) {F g : EuclideanSpace ℝ (Fin d) → Mat d}
    (hgc : HasCompactSupport g) (hF : ∀ i j, MemLp (fun x ↦ F x i j) 2)
    (hg : ∀ i k, ∃ C, HasSobolevNormLE s (fun y : Vec d ↦ g (WithLp.toLp 2 y) i k) C) :
    IsSobolevPairing s (fun Φ ↦ funPairing (testMatrix Φ) F) g (funPairing g F) := by
  refine ⟨sgpair_approx_exists hgc hg, fun φ hφ ↦ ?_⟩
  have hgm i j : MemLp (fun x ↦ g x i j) 2 := (hg i j).elim fun _ h ↦ sgdual_memLp_of_hasSobolevNormLE h
  have hT (Φ : SgpairTests d) i j : MemLp (fun x ↦ Φ i j x) 2 :=
    (Φ i j).continuous.memLp_of_hasCompactSupport (Φ i j).hasCompactSupport
  have hgi i j : Integrable (fun x ↦ g x i j * F x i j) := (hgm i j).integrable_mul (hF i j)
  have hLi (Φ : SgpairTests d) i j : Integrable (fun x ↦ Φ i j x * F x i j) :=
    (hT Φ i j).integrable_mul (hF i j)
  set B := ∑ i, ∑ j, (eLpNorm (fun x ↦ F x i j) 2 volume).toReal with hB
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ n, ∀ δ, (∀ i j, HasSobolevNormLE s
      (fun y : Vec d ↦ φ n i j (WithLp.toLp 2 y) - g (WithLp.toLp 2 y) i j) δ) →
      |funPairing (testMatrix (φ n)) F - funPairing g F| ≤ δ * B := fun n δ H ↦ by
    rw [sgpair_funPairing_eq (G := testMatrix (φ n)) (hLi (φ n)), sgpair_funPairing_eq hgi, hB,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have := sgpair_abs_integral_le hs (h := fun x ↦ φ n i j x - g x i j) (H i j) (hF i j)
    simp only [sub_mul] at this
    rw [integral_sub (hLi (φ n) i j) (hgi i j)] at this
    exact this
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hδ : 0 < ε / (B + 1) := by positivity
  filter_upwards [hφ _ hδ] with n hn
  rw [Real.dist_eq]
  refine (key n _ hn).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

end IntermittentField
