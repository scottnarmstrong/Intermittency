module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.LocalStability.Chain.OneCube
import AnomalousScaling.Prelim.Compare.Comparison
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # Comparison of two Dirichlet solutions with the same forcing

On one cube, the zero-trace solution of the heterogeneous equation is compared with
the zero-trace solution of `-σΔz = ∇·g`. This is the bound for `ρ_j` in Step 5d(ii)
of Section 11 (`sections/12-order.tex:201–205`), for a general forcing.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

/-- The two solutions differ by the homogenization error times the size `B` of the
forcing, measured by its fractional seminorm of order `1/8`. -/
theorem exists_dirichlet_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Vec d) (l : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube x l) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x l), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → homogErrorS (1 / 64) 1 x l a σ ≤ 1 →
      ∀ (g : Vec d → Vec d) (B : ℝ), 0 ≤ B → MemVectorL2 (cube x l) g →
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ))) * fracSeminorm (1 / 8) (cube x l) g ≤
        ENNReal.ofReal (σ * B) →
      ∃ v z : H10Function (cube x l),
        IsDivFormWeakSolutionOn a (cube x l) v.toH1Function g ∧
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x l) z.toH1Function g ∧
        (3 : ℝ) ^ (-l) * normalizedL2On (cube x l)
            (fun p ↦ v.toH1Function.toFun p - z.toH1Function.toFun p) ≤
          C * (homogErrorS (1 / 64) 1 x l a σ * B) := by
  obtain ⟨C₁, hC₁, hsol⟩ := LocalStability.exists_chain_dirichlet d
  obtain ⟨C₂, hC₂, hcmp⟩ := exists_compare_laplacian d hd (s := 1 / 8) (by norm_num) le_rfl
  refine ⟨1 + C₂ * (2 * C₁ + 2), le_add_of_nonneg_right (by positivity), ?_⟩
  intro x l a
  suffices key : ∀ U : Set (Vec d), U = rotCube 1 x l → IsOpenBoundedConvexDomain U → U.Nonempty →
      IsUniformlyElliptic U a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict U, symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → homogErrorS (1 / 64) 1 x l a σ ≤ 1 →
      ∀ (g : Vec d → Vec d) (B : ℝ), 0 ≤ B → MemVectorL2 U g →
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ))) * fracSeminorm (1 / 8) U g ≤
        ENNReal.ofReal (σ * B) →
      ∃ v z : H10Function U,
        IsDivFormWeakSolutionOn a U v.toH1Function g ∧
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U z.toH1Function g ∧
        (3 : ℝ) ^ (-l) * normalizedL2On U
            (fun p ↦ v.toH1Function.toFun p - z.toH1Function.toFun p) ≤
          (1 + C₂ * (2 * C₁ + 2)) * (homogErrorS (1 / 64) 1 x l a σ * B) from
    key (cube x l) (compare_rotCube_one x l).symm (compare_cube_domain x l).1
      (compare_cube_domain x l).2.1
  rintro _ rfl hdom hne ha ν hν has σ hσ hE g B hB hg hfrac
  have hρ : 0 < (3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ)) := Real.rpow_pos_of_pos three_pos _
  have hfin : fracSeminorm (1 / 8) (rotCube 1 x l) g ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hρ).ne'] at hfrac
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hfrac)
  have hX : (3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ)) * (fracSeminorm (1 / 8) (rotCube 1 x l) g).toReal ≤
      σ * B := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfrac
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal (by positivity)] at h
  obtain ⟨v, hv, hve, -⟩ := hsol x l a ha σ hσ g hg hfin
  obtain ⟨z, hz⟩ := compare_exists_dirichlet hdom hne (const_isUniformlyElliptic hσ _) hg
  refine ⟨v, z, hv, hz, ?_⟩
  have h₃ := (hcmp 1 (one_mem _) x l a ha ν hν has σ hσ g hg hfin v.toH1Function z.toH1Function
    hv hz ⟨v - z, Filter.Eventually.of_forall fun p ↦ ?_⟩ _ rfl).1
  swap
  · change v.toH1Function.toFun p + (-1 : ℝ) * z.toH1Function.toFun p = _
    ring
  refine h₃.trans ?_
  rw [compare_sqrt_energy hν.le has] at hve
  set X := (3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ)) * (fracSeminorm (1 / 8) (rotCube 1 x l) g).toReal
  set n := Real.sqrt ν * Real.sqrt (volumeAverage (rotCube 1 x l) fun p ↦ vecNormSq (v.toH1Function.grad p))
  rw [show (1 / 8 / 8 : ℝ) = 1 / 64 by norm_num]
  set E := homogErrorS (1 / 64) 1 x l a σ with hEdef
  have hE₀ : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hE₁ : homogErrorS (1 / 16) 1 x l a σ ≤ E :=
    homogErrorS_antitone (by norm_num) (by norm_num) ..
  have hE₂ : homogErrorS (1 / 32) 1 x l a σ ≤ 1 :=
    (homogErrorS_antitone (by norm_num) (by norm_num) ..).trans hE
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hXσ : σ⁻¹ * X ≤ B := by rwa [inv_mul_le_iff₀ hσ]
  have hX₀ : 0 ≤ X := by positivity
  have hn : (Real.sqrt σ)⁻¹ * n ≤ 2 * C₁ * B := by
    rw [inv_mul_le_iff₀ hs]
    refine hve.trans ?_
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hE₂ 1) hC₁.le) hXσ
      (by positivity) (by positivity)
    have h' := mul_le_mul_of_nonneg_left h hs.le
    linarith only [h']
  have hn₀ : 0 ≤ (Real.sqrt σ)⁻¹ * n := by positivity
  have t₁ := mul_le_mul hE₁ hn hn₀ hE₀
  have t₂ := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hE 1) hE₀) hXσ
    (by positivity) (by positivity)
  have t₃ := mul_le_mul_of_nonneg_left (add_le_add t₁ t₂) hC₂.le
  have hEB : 0 ≤ E * B := mul_nonneg hE₀ hB
  linarith only [t₃, hEB]

end QuenchedIntermittency.OrderBlock
