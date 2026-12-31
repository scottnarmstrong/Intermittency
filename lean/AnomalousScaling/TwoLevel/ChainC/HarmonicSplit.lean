module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderPoincare
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.Comparison
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.Compare.FaceTools
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Harmonic splitting on a chain cube

AZ Lemma 9.4(c) (sections/09-two-levels.tex:133–137, proof at 205–214).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Schauder
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

theorem laplacian_pairing {U : Set (Vec d)} (σ : ℝ) (u : H1Function U)
    (φ : H10Function U) :
    (∫ x in U, vecDot (matVecMul (σ • (1 : Mat d)) (u.grad x)) (φ.toH1Function.grad x)) =
      σ * ∫ x in U, vecDot (u.grad x) (φ.toH1Function.grad x) := by
  simp only [matVecMul_scalarMatrix, vecDot_smul_left, integral_const_mul]

theorem laplacian_add {U : Set (Vec d)} {σ : ℝ} {u v : H1Function U}
    {f g : Vec d → Vec d} (hf : MemVectorL2 U f) (hg : MemVectorL2 U g)
    (hu : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U u f)
    (hv : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U v g) :
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U (u + v) (f + g) := by
  intro φ
  have h₁ := hu φ
  have h₂ := hv φ
  rw [laplacian_pairing] at h₁ h₂ ⊢
  rw [integral_vecDot_add_split (H := (u + v).grad) u.grad_memVectorL2 v.grad_memVectorL2
      (fun _ ↦ rfl) φ, integral_vecDot_add_split (H := f + g) hf hg (fun _ ↦ rfl) φ,
      mul_add, h₁, h₂, neg_add]

theorem laplacian_of_harmonic {U : Set (Vec d)} (σ : ℝ) {u : H1Function U}
    (hu : IsWeaklyHarmonicOn U u) :
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U u 0 := by
  intro φ
  rw [laplacian_pairing, hu φ, mul_zero]
  simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero]

/-- The energy bound for `-σΔZ = ∇·g` with zero trace. -/
theorem dirichlet_grad_bound {U : Set (Vec d)} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → Vec d} (hg : MemVectorL2 U g) (Z : H10Function U)
    (hZ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U Z.toH1Function g) :
    normalizedL2On U (fun x ↦ vecNorm (Z.toH1Function.grad x)) ≤
      σ⁻¹ * normalizedL2On U (fun x ↦ vecNorm (g x)) := by
  let W : H10Function U := σ • Z
  have hW : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U W.toH1Function g := by
    rw [isDivFormWeakSolutionOn_one_iff]
    intro φ
    have h := hZ φ
    rw [laplacian_pairing] at h
    change (∫ x in U, vecDot (σ • Z.toH1Function.grad x) (φ.toH1Function.grad x)) = _
    simpa only [vecDot_smul_left, integral_const_mul] using h
  have hE := dirichletEnergy_le_of_isDivFormWeakSolutionOn_one hg W hW
  have hL : normalizedL2On U (fun x ↦ vecNorm (W.toH1Function.grad x)) ≤
      normalizedL2On U (fun x ↦ vecNorm (g x)) := by
    unfold normalizedL2On volumeAverage
    simp only [vecNorm_sq_eq_vecNormSq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE (by positivity))
  change normalizedL2On U (fun x ↦ vecNorm (σ • Z.toH1Function.grad x)) ≤ _ at hL
  simp only [Algsuperdiff.Section5.Support.vecNorm_smul, normalizedL2On_const_mul, abs_of_pos hσ] at hL
  rw [← div_eq_inv_mul, le_div_iff₀ hσ, mul_comm]
  exact hL

/-- The Poincaré inequality for a zero-trace function on a cube. -/
theorem cube_dirichlet_value_bound [NeZero d] {y : Vec d} {i : ℤ}
    (Z : H10Function (cube y i)) :
    (3 : ℝ) ^ (-i) * normalizedL2On (cube y i) Z.toH1Function.toFun ≤
      (schauderDirichletPoincareConst d * d) *
        normalizedL2On (cube y i) (fun x ↦ vecNorm (Z.toH1Function.grad x)) := by
  have hdom := (compare_cube_domain y i).1
  have hp := eLpNorm_le_schauderDirichletPoincare hdom.isOpen.measurableSet y i
    (fun x hx j ↦ by
      have h := abs_lt.mp (compare_mem_cube.mp hx j)
      constructor <;> linarith only [h.1, h.2]) Z
  have hm : MemLp (fun x ↦ vecNorm (Z.toH1Function.grad x)) 2 (volume.restrict (cube y i)) :=
    (memHilbertVectorL2_hilbertifyVecField Z.toH1Function.grad_memVectorL2).norm
  have hsum : ∑ j : Fin d, (eLpNorm (fun x ↦ Z.grad x j) 2 (volume.restrict (cube y i))).toReal ≤
      d * (eLpNorm (fun x ↦ vecNorm (Z.toH1Function.grad x)) 2 (volume.restrict (cube y i))).toReal := by
    refine (Finset.sum_le_sum fun j _ ↦ ENNReal.toReal_mono hm.eLpNorm_lt_top.ne
      (eLpNorm_mono (Z.toH1Function.gradMemL2 j).aestronglyMeasurable fun x ↦ ?_)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecNorm_nonneg _)]
    exact compare_abs_le_vecNorm _ _
  have hb := hp.trans (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (schauderDirichletPoincareConst_nonneg d) (by positivity)))
  rw [normalizedL2On_eq_toReal_eLpNorm_div Z.toH1Function.memL2, normalizedL2On_eq_toReal_eLpNorm_div hm]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _))
    (by positivity)).trans_eq ?_
  have hpow : (3 : ℝ) ^ i ≠ 0 := zpow_ne_zero _ three_ne_zero
  rw [zpow_neg]
  field_simp

theorem harmonic_replacement [NeZero d] {y : Vec d} {i : ℤ}
    (r : H1Function (cube y i)) :
    ∃ H : H1Function (cube y i), IsWeaklyHarmonicOn (cube y i) H ∧
      (∃ w : H10Function (cube y i),
        w.toH1Function.toFun =ᵐ[volume.restrict (cube y i)] (r - H).toFun) ∧
      ((∃ w : H10Function (cube y i),
        w.toH1Function.toFun =ᵐ[volume.restrict (cube y i)] r.toFun) → H = 0) := by
  by_cases h : ∃ w : H10Function (cube y i),
      w.toH1Function.toFun =ᵐ[volume.restrict (cube y i)] r.toFun
  · refine ⟨0, ?_, ?_, fun _ ↦ rfl⟩
    · intro φ
      simp only [H1Function.zero_grad, Pi.zero_apply, vecDot_zero_left, integral_zero]
    · simpa only [H1Function.sub_toFun, H1Function.zero_toFun, Pi.zero_apply, sub_zero] using h
  obtain ⟨H, hH, w, hw, -⟩ := compare_exists_harmonic (by norm_num : (0 : ℝ) < 1) r
  refine ⟨H, ?_, ?_, fun h' ↦ (h h').elim⟩
  · intro φ
    have hh := hH φ
    rw [laplacian_pairing, one_mul] at hh
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hh
  · refine ⟨-w, Filter.Eventually.of_forall fun x ↦ ?_⟩
    change (-w.toH1Function).toFun x = (r - H).toFun x
    simp only [H1Function.neg_toFun, H1Function.sub_toFun]
    rw [hw x]
    ring

/-- The harmonic split of AZ Lemma 9.4(c), with the forcing order fixed as in Appendix A.
The zero trace and harmonicity conditions use Sobolev representatives. -/
theorem exists_chain_harmonic_split (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ}
    (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (i : ℤ) (a : CoeffField d),
      let V := cube y i
      IsUniformlyElliptic V a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ x ∂volume.restrict V, symmPart (a x) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ ℓ : H1Function V, (∃ e : Vec d, ℓ.grad =ᵐ[volume.restrict V] fun _ ↦ e) →
      ∀ G₁ G₂ : Vec d → Vec d, MemVectorL2 V G₁ → fracSeminorm s V G₁ ≠ ∞ → MemVectorL2 V G₂ →
      ∀ u ψ : H1Function V,
        IsDivFormWeakSolutionOn a V u G₁ →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) V ψ (G₁ - G₂) →
        ∃ H : H1Function V, IsWeaklyHarmonicOn V H ∧
          ((∃ w : H10Function V, w.toH1Function.toFun =ᵐ[volume.restrict V]
              fun x ↦ u.toFun x - ℓ.toFun x - ψ.toFun x) → H = 0) ∧
          (3 : ℝ) ^ (-i) * normalizedL2On V (fun x ↦ u.toFun x - ℓ.toFun x - ψ.toFun x - H.toFun x) ≤
            C * (homogErrorS (1 / 16) 1 y i a σ * (Real.sqrt σ)⁻¹ *
                (Real.sqrt ν * Real.sqrt (volumeAverage V fun x ↦ vecNormSq (u.grad x))) +
              homogErrorS (s / 8) 1 y i a σ * (1 + homogErrorS (s / 8) 1 y i a σ) * σ⁻¹ *
                ((3 : ℝ) ^ (s * i) * (fracSeminorm s V G₁).toReal) +
              σ⁻¹ * normalizedL2On V (fun x ↦ vecNorm (G₂ x))) := by
  classical
  obtain ⟨C₀, hC₀, hcompare⟩ := exists_compare_laplacian d hd hs hs8
  let K := schauderDirichletPoincareConst d * d
  let C := max C₀ K
  refine ⟨C, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro y i a V ha ν hν hsymm σ hσ ℓ hℓ G₁ G₂ hG₁ hfrac hG₂ u ψ hu hψ
  obtain ⟨hdom, hne, htop, -⟩ := compare_cube_domain y i
  have : IsFiniteMeasure (volumeMeasureOn V) := isFiniteMeasure_restrict.2 htop
  obtain ⟨Z, hZ⟩ := compare_exists_dirichlet hdom hne (const_isUniformlyElliptic hσ V) hG₂
  let r : H1Function V := u - ℓ - ψ
  obtain ⟨H, hharm, ⟨w, hw⟩, hzero⟩ := harmonic_replacement r
  let v : H1Function V := (ℓ + ψ) + H + Z.toH1Function
  have hv : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) V v G₁ := by
    obtain ⟨e, he⟩ := hℓ
    have hℓharm : IsWeaklyHarmonicOn V ℓ := by
      intro φ
      have h := integral_vecDot_const_h10_eq_zero e φ
      refine (integral_congr_ae ?_).trans h
      filter_upwards [he] with x hx
      rw [hx]
    have hℓweak := laplacian_of_harmonic σ hℓharm
    have h₁ := laplacian_add MemLp.zero (hG₁.sub hG₂) hℓweak hψ
    rw [zero_add] at h₁
    have h₂ := laplacian_add (hG₁.sub hG₂) MemLp.zero h₁ (laplacian_of_harmonic σ hharm)
    rw [add_zero] at h₂
    simpa only [sub_add_cancel] using laplacian_add (hG₁.sub hG₂) hG₂ h₂ hZ
  have hdiff : ∃ W : H10Function V, W.toH1Function.toFun =ᵐ[volume.restrict V]
      fun x ↦ u.toFun x - v.toFun x := by
    refine ⟨w - Z, ?_⟩
    filter_upwards [hw] with x hx
    change (w.toH1Function - Z.toH1Function).toFun x = _
    rw [H1Function.sub_toFun]
    change w.toH1Function.toFun x - Z.toH1Function.toFun x = _
    rw [hx]
    simp only [r, v, H1Function.sub_toFun, H1Function.add_toFun]
    ring
  have hcmp := hcompare 1 (one_mem _) y i a
  rw [compare_rotCube_one y i] at hcmp
  have hbound := (hcmp ha ν hν hsymm σ hσ G₁ hG₁ hfrac u v hu hv hdiff _ rfl).1
  have hZbound := (cube_dirichlet_value_bound Z).trans
    (mul_le_mul_of_nonneg_left (dirichlet_grad_bound hσ hG₂ Z hZ)
      (mul_nonneg (schauderDirichletPoincareConst_nonneg d) (Nat.cast_nonneg _)))
  refine ⟨H, hharm, ?_, ?_⟩
  · rintro ⟨W, hW⟩
    exact hzero ⟨W, by simpa only [r, H1Function.sub_toFun] using hW⟩
  have htri := normalizedL2On_add_le (u.memL2.sub v.memL2) Z.toH1Function.memL2
  have hres : (fun x ↦ u.toFun x - ℓ.toFun x - ψ.toFun x - H.toFun x) =
      fun x ↦ (u.toFun x - v.toFun x) + Z.toH1Function.toFun x := by
    funext x
    simp only [v, H1Function.add_toFun]
    ring
  rw [hres]
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans ?_
  rw [mul_add]
  have hE₁ := homogErrorS_nonneg (d := d) (s := 1 / 16) (by norm_num) (1 : Mat d) y i a σ
  have hE₂ := homogErrorS_nonneg (d := d) (s := s / 8) (by positivity) (1 : Mat d) y i a σ
  rw [mul_add]
  apply add_le_add
  · exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact hZbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (inv_nonneg.mpr hσ.le) (normalizedL2On_nonneg _ _)))

end AnomalousScaling.TwoLevel
