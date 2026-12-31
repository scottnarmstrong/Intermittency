module

public import SpontaneousStochasticity.Reinsert.MollifiedProduct
public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Compare.InterfaceTail
import SpontaneousStochasticity.Compare.Radius
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # The leading product and clipping error in the first mollified forcing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory Interfaces.Compare
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_product_exponents :
    (ENNReal.ofReal (160 / 11)).HolderTriple 32 10 := by
  have H : (160 / 11 : ℝ).HolderTriple 32 10 := by norm_num [Real.holderTriple_iff]
  simpa only [ENNReal.ofReal_ofNat] using H.ennrealOfReal

private theorem reinsertion_value_le_sup {d : ℕ} (m : ℤ)
    (H : CoeffField d) (hH : Continuous H) :
    matrixOperatorNorm (H 0) ≤ Blocks.skewSupNorm (openCube (0 : Vec d) ((3 : ℝ) ^ m)) H := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  have hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ m)
  have h0 : (0 : Vec d) ∈ Q := by
    change (0 : Vec d) ∈ openCube (0 : Vec d) ((3 : ℝ) ^ m)
    rw [Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hc : Continuous (fun x => matrixOperatorNorm (H x)) :=
    ShellField.continuous_matrixOperatorNorm.comp hH
  obtain ⟨C, hC⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  have hbd : BddAbove (Set.range fun x : Q => matrixOperatorNorm (H x.1)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (le_abs_self _).trans (hC x.1 (subset_closure x.2))
  exact le_ciSup hbd ⟨0, h0⟩

private theorem reinsertion_opNorm_smul {d : ℕ} (s : ℝ) (H : Mat d) :
    matrixOperatorNorm (s • H) = |s| * matrixOperatorNorm H := by
  change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (s • H)‖ =
    |s| * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H‖
  rw [map_smul, norm_smul, Real.norm_eq_abs]

private theorem reinsertion_frob_continuous {d : ℕ} :
    Continuous (matrixFrobeniusNorm (d := d)) := by
  unfold matrixFrobeniusNorm matrixFrobeniusNormSq
  fun_prop

/-- At sections/05-contraction.tex:329, the leading term uses the
normalized shell supremum at order 160/11 and the actual mollified
potential gradient at order 32. -/
theorem reinsertion_first_leading_product_moment {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (m : ℤ) (σ : ℝ) (hσ : 0 < σ)
    (H : Ω → CoeffField d) (hH : ∀ ω, Continuous (H ω))
    (hm : Measurable (Function.uncurry H)) (V : Ω → HilbertVec d) (hV : MemLp V 32 μ) :
    let S := fun ω => Blocks.skewSupNorm (openCube (0 : Vec d) ((3 : ℝ) ^ m)) (H ω)
    let q := ENNReal.ofReal (160 / 11)
    MemLp S q μ →
    let F := fun ω => matToHilbertOperator d (σ⁻¹ • H ω 0) (V ω)
    MemLp F 10 μ ∧ eLpNorm F 10 μ ≤
      ((d : ℝ≥0∞) * (ENNReal.ofReal σ⁻¹ * eLpNorm S q μ)) * eLpNorm V 32 μ := by
  intro S q hS F
  let A (ω : Ω) : Mat d := σ⁻¹ • H ω 0
  have ha : Measurable A := (hm.comp (measurable_id.prodMk measurable_const)).const_smul σ⁻¹
  have hb (ω : Ω) : matrixFrobeniusNorm (A ω) ≤ ((d : ℝ) * σ⁻¹) * S ω := by
    refine (matrixFrobeniusNorm_le_dim_mul_matrixOperatorNorm _).trans ?_
    dsimp only [A]
    rw [reinsertion_opNorm_smul, abs_of_nonneg (inv_nonneg.mpr hσ.le), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (reinsertion_value_le_sup m (H ω) (hH ω)) (by positivity)
  have hM := reinsertion_frob_continuous.measurable.comp ha
  have hc : ENNReal.ofReal ((d : ℝ) * σ⁻¹) = (d : ℝ≥0∞) * ENNReal.ofReal σ⁻¹ := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (μ := μ) q (g := S)
    (c := (d : ℝ≥0∞) * ENNReal.ofReal σ⁻¹) hM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      change ‖matrixFrobeniusNorm (A ω)‖ₑ ≤ _ * ‖S ω‖ₑ
      rw [Real.enorm_eq_ofReal (matrixFrobeniusNorm_nonneg _), ← hc, ← ofReal_norm,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((hb ω).trans
        (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity))))
  have hMp := memLp_iff.mpr (hn.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) hS.eLpNorm_lt_top))
  let : ENNReal.HolderTriple q 32 10 := reinsertion_product_exponents
  have hAs : AEStronglyMeasurable A μ := by
    let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    let : SecondCountableTopology (Mat d) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    exact ha.aestronglyMeasurable
  obtain ⟨hF, hFn⟩ := reinsertion_mollified_matrix_moment (p := q) (q := 32) (r := 10) hAs hMp hV
  exact ⟨hF, hFn.trans (mul_le_mul_left (hn.trans_eq (mul_assoc ..)) _)⟩

private theorem reinsertion_exp_clipping_le {t c₁ γ : ℝ} (ht : 0 < t)
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1) (hγ : 0 < γ) :
    Real.exp (-t / (c₁ * Real.sqrt γ)) ≤ t⁻¹ * Real.sqrt γ := by
  have hs := Real.sqrt_pos.mpr hγ
  have hd : 0 < c₁ * Real.sqrt γ := mul_pos hc₁ hs
  rw [neg_div, Real.exp_neg]
  calc
    _ ≤ (t / (c₁ * Real.sqrt γ))⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) (div_pos ht hd)).2 ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    _ = t⁻¹ * (c₁ * Real.sqrt γ) := by rw [inv_div, div_eq_mul_inv, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs.le hc₁') (inv_nonneg.mpr ht.le)

private theorem reinsertion_frob_sub_comm {d : ℕ} (A B : Mat d) :
    matrixFrobeniusNorm (A - B) = matrixFrobeniusNorm (B - A) := by
  have he (i j : Fin d) : (A i j - B i j) ^ 2 = (B i j - A i j) ^ 2 := by ring
  simp only [matrixFrobeniusNorm, matrixFrobeniusNormSq, Matrix.sub_apply, he]

/-- At sections/05-contraction.tex:332, the clipping remainder gains
a factor of √γ in the order-ten forcing. The bound is uniform for
the admissible c₁, by the exponential clipping tail. -/
theorem exists_reinsertion_first_clipping_tail (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ c₁ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m h₀ : ℤ),
      IsComparisonBlock γ c₁ h₀ →
    ∀ ψ, IsComparisonBump ψ →
    let h := Blocks.blockWidth c₁ γ
    let B := Blocks.normalizedUpperBlock P hP ν m h h₀
    let Btr := clippedComparisonSkew hd ψ B
    let A := fun ω => B ω 0 - Btr ω 0
    let J := fun ω => matrixFrobeniusNorm (A ω)
    MemLp J (ENNReal.ofReal (160 / 11)) P.toMeasure ∧
      eLpNorm J (ENNReal.ofReal (160 / 11)) P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt γ) := by
  obtain ⟨C, csg, γ₀, hC, hcsg, hγ₀, h32, HT⟩ :=
    SpontaneousStochasticity.Compare.comparisonTailStmt_holds d cstar hd hcstar
  let t := csg * (comparisonRadius hd) ^ 2 / (2 * (160 / 11))
  have ht : 0 < t := by
    have hρ := SpontaneousStochasticity.Compare.comparisonRadius_pos_of_dimension hd
    dsimp only [t]
    positivity
  refine ⟨C * t⁻¹, γ₀, mul_pos hC (inv_pos.mpr ht), hγ₀, h32, ?_⟩
  intro γ c₁ hγ hγ₁ P hP ν m h₀ hb ψ hψ h B Btr A J
  obtain ⟨_, hJ, hJn⟩ := HT γ c₁ hγ hγ₁ P hP ν m h₀ hb ψ hψ
    (160 / 11) (by norm_num) (by norm_num)
  have hJe : J = fun ω => matrixFrobeniusNorm (Btr ω 0 - B ω 0) :=
    funext fun ω => reinsertion_frob_sub_comm _ _
  rw [hJe]
  refine ⟨hJ, hJn.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hExp := reinsertion_exp_clipping_le ht hb.2.2.1 hb.2.2.2.1 hγ
  have harg : -csg * comparisonRadius hd ^ 2 / (2 * (160 / 11) * c₁ * Real.sqrt γ) =
      -t / (c₁ * Real.sqrt γ) := by
    dsimp only [t]
    ring
  rw [harg, mul_assoc]
  exact mul_le_mul_of_nonneg_left hExp hC.le

end SpontaneousStochasticity.Reinsert
