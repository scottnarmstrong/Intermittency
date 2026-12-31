module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.cellIndex
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Defs.Interface.FreshTensorAt
public import AZCondensed.Defs.Interface.ShellTensor
public import Algsuperdiff.Section4.Support.Events
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import AZCondensed.Slopes.BandRowA2.FreshMean
import AZCondensed.Slopes.BandRowA2.MeanReadout
public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.threeScaleRemainderGrad
import AZCondensed.Slopes.BandRowA2.ShellFactors
import AZCondensed.Model.Obs.CellTransport
import AZCondensed.Model.Meas.Observation
import AZCondensed.Model.Law.Completion
import AZCondensed.Frozen.Defs.sigmaLE
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The mean gradient of the comparison solution with its random fresh slope. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem mean_v_readout (M : ABKModel d) (L : ℤ) (z : Vec d)
    (hz : ∃ a : Fin d → ℤ, z = (3 : ℝ) ^ (L - 2) • fun i ↦ (a i : ℝ))
    (i : Fin d) (ω : ℤ → ShellField d) (e : Vec d) :
    volumeAverageVec (cube z (L - 2)) (harmonicCubeGrad M z L ω e) i =
      vecDot (observationVector M (L - 2) (Pi.single i 1) none z L z ω) e := by
  have hzz : z ∈ cube z (L - 2) := by
    refine Prelim.mem_cube_iff_coord.2 fun k ↦ ?_
    rw [sub_self, abs_zero]
    positivity
  have H := Model.observationVector_dot M (L - 2) L (by omega)
    z z (Pi.single i 1) hz hz hzz none (by simp) ω e
  change _ = Pi.single i (1 : ℝ) ⬝ᵥ
    volumeAverageVec (cube z (L - 2)) (harmonicCubeGrad M z L ω e) at H
  simpa only [single_dotProduct, one_mul] using H.symm

omit [NeZero d] in
private theorem mean_v_cell_entry_integral (M : ABKModel d) (hR : IsRotationInvariant M)
    (L : ℤ) (b : ℝ)
    (hb : ∀ ξ : Vec d, Integrable (fun ω ↦ volumeAverageVec (cube 0 (L - 2))
        (harmonicCubeGrad M 0 L ω ξ)) M.P.toMeasure ∧
      (∫ ω, volumeAverageVec (cube 0 (L - 2))
        (harmonicCubeGrad M 0 L ω ξ) ∂M.P.toMeasure) = (1 + b) • ξ)
    (z : Vec d) (hz : ∃ a : Fin d → ℤ, z = (3 : ℝ) ^ (L - 2) • fun i ↦ (a i : ℝ))
    (i j : Fin d) :
    let Q := fun ω ↦ observationVector M (L - 2) (Pi.single i 1) none z L z ω j
    Integrable Q M.P.toMeasure ∧ (∫ ω, Q ω ∂M.P.toMeasure) = (1 + b) * (Pi.single j 1 : Vec d) i := by
  intro Q
  let ξ : Vec d := Pi.single j 1
  let V := fun ω ↦ volumeAverageVec (cube (0 : Vec d) (L - 2)) (harmonicCubeGrad M 0 L ω ξ)
  let μ := M.P.toMeasure
  have hsub : cube (0 : Vec d) (L - 2) ⊆ cube 0 L := by
    apply (Prelim.cube_subset_cube_iff (by omega) _ _).2
    simpa only [sub_self, norm_zero, mul_zero, sub_nonneg] using
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : L - 2 ≤ L)
  have he (ω : ℤ → ShellField d) : Q ω = V (ShellField.translateSequence z ω) i := by
    have hr := mean_v_readout M L z hz i ω ξ
    change volumeAverageVec (cube z (L - 2)) (harmonicCubeGrad M z L ω ξ) i =
      _ ⬝ᵥ Pi.single j (1 : ℝ) at hr
    rw [dotProduct_single_one] at hr
    calc
      Q ω = volumeAverageVec (cube z (L - 2)) (harmonicCubeGrad M z L ω ξ) i := hr.symm
      _ = _ := by
        simpa only [add_zero, ξ, V] using congrFun
          (Model.harmonicCubeGrad_average_translate M (L - 2) L z 0 ξ hsub ω) i
  have hT : MeasurePreserving (ShellField.translateSequence z) μ μ :=
    (shellLaw_invariant M hR z (1 : Mat d) (one_mem _)).1
  have hI : Integrable (fun ω ↦ V ω i) μ := (hb ξ).1.eval i
  have hE : (∫ ω, V ω i ∂μ) = (1 + b) * ξ i :=
    (eval_integral (fun k ↦ (hb ξ).1.eval k) i).symm.trans (congrFun (hb ξ).2 i)
  rw [funext he]
  refine ⟨(hT.map_eq.symm ▸ hI : Integrable (fun ω ↦ V ω i)
    (μ.map (ShellField.translateSequence z))).comp_measurable hT.measurable, ?_⟩
  have hA : AEStronglyMeasurable (fun ω ↦ V ω i) (μ.map (ShellField.translateSequence z)) :=
    hT.map_eq.symm ▸ hI.aestronglyMeasurable
  rw [← integral_map hT.measurable.aemeasurable hA, hT.map_eq, hE]

omit [NeZero d] in
private theorem mean_v_mulVec (M : ABKModel d) (hR : IsRotationInvariant M)
    (m L : ℤ) (b : ℝ)
    (hb : ∀ ξ : Vec d, Integrable (fun ω ↦ volumeAverageVec (cube 0 (L - 2))
        (harmonicCubeGrad M 0 L ω ξ)) M.P.toMeasure ∧
      (∫ ω, volumeAverageVec (cube 0 (L - 2))
        (harmonicCubeGrad M 0 L ω ξ) ∂M.P.toMeasure) = (1 + b) • ξ)
    (z : Vec d) (hz : ∃ a : Fin d → ℤ, z = (3 : ℝ) ^ (L - 2) • fun i ↦ (a i : ℝ))
    (hQ : ∀ i : Fin d, Measurable[sigmaLE M L]
      (observationVector M (L - 2) (Pi.single i 1) none z L z))
    (hF : Measurable[Cutoff.shellIndexSigma (Set.Ioc L m)] (freshPairMatrix M 0 z m L))
    (hFm : ∀ i j : Fin d, Integrable (fun ω ↦ freshPairMatrix M 0 z m L ω i j) M.P.toMeasure ∧
      (∫ ω, freshPairMatrix M 0 z m L ω i j ∂M.P.toMeasure) = (1 : Mat d) i j)
    (e : Vec d) :
    let G := fun ω ↦ volumeAverageVec (cube z (L - 2))
      (harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e))
    Integrable G M.P.toMeasure ∧ (∫ ω, G ω ∂M.P.toMeasure) = (1 + b) • e := by
  intro G
  let μ := M.P.toMeasure
  let F (ω : ℤ → ShellField d) := matVecMul (freshPairMatrix M 0 z m L ω) e
  let Q (i : Fin d) := observationVector M (L - 2) (Pi.single i 1) none z L z
  have hFi (j : Fin d) : Measurable[Cutoff.shellIndexSigma (Set.Ioc L m)] (fun ω ↦ F ω j) := by
    let _ : MeasurableSpace (ℤ → ShellField d) := Cutoff.shellIndexSigma (Set.Ioc L m)
    change Measurable (fun ω ↦ ∑ r, freshPairMatrix M 0 z m L ω j r * e r)
    exact Finset.measurable_sum _ fun r _ ↦
      ((measurable_pi_apply r).comp ((measurable_pi_apply j).comp hF)).mul_const _
  have hFe (j : Fin d) : Integrable (fun ω ↦ F ω j) μ ∧ (∫ ω, F ω j ∂μ) = e j := by
    change Integrable (fun ω ↦ ∑ r, freshPairMatrix M 0 z m L ω j r * e r) μ ∧ _
    have hi (r : Fin d) := (hFm j r).1.mul_const (e r)
    refine ⟨integrable_finsetSum _ fun r _ ↦ hi r, ?_⟩
    change (∫ ω, ∑ r, freshPairMatrix M 0 z m L ω j r * e r ∂μ) = e j
    rw [integral_finsetSum _ fun r _ ↦ hi r]
    simp_rw [integral_mul_const, fun r ↦ (hFm j r).2]
    exact congrFun (Matrix.one_mulVec e) j
  have hI : Indep (sigmaLE M L) (Cutoff.shellIndexSigma (Set.Ioc L m)) μ :=
    indep_of_indep_of_le_right (indep_ambientCompletion (Cutoff.indep_shellIndexSigma_of_disjoint M
      (show Disjoint (Set.Iic L) (Set.Ioc L m) from Set.Iic_disjoint_Ioc le_rfl))) le_sup_left
  have hp (i j : Fin d) : Integrable (fun ω ↦ Q i ω j * F ω j) μ ∧
      (∫ ω, Q i ω j * F ω j ∂μ) = ((1 + b) * (Pi.single j 1 : Vec d) i) * e j := by
    have hQj : Measurable[sigmaLE M L] (fun ω ↦ Q i ω j) :=
      (measurable_pi_apply j).comp (hQ i)
    have h := indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hQj.comap_le) (hFi j).comap_le
    have hd : IndepFun (fun ω ↦ Q i ω j) (fun ω ↦ F ω j) μ := h
    obtain ⟨hQint, hQe⟩ := mean_v_cell_entry_integral M hR L b hb z hz i j
    refine ⟨hd.integrable_mul hQint (hFe j).1, ?_⟩
    rw [hd.integral_fun_mul_eq_mul_integral hQint.aestronglyMeasurable (hFe j).1.aestronglyMeasurable,
      hQe, (hFe j).2]
  have hg (i : Fin d) (ω : ℤ → ShellField d) : G ω i = ∑ j, Q i ω j * F ω j :=
    mean_v_readout M L z hz i ω (F ω)
  have hGi (i : Fin d) : Integrable (fun ω ↦ G ω i) μ := by
    simp_rw [hg]
    exact integrable_finsetSum _ fun j _ ↦ (hp i j).1
  refine ⟨Integrable.of_eval hGi, ?_⟩
  funext i
  rw [eval_integral hGi]
  simp_rw [hg]
  rw [integral_finsetSum _ fun j _ ↦ (hp i j).1]
  simp only [hp, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  congr 1
  classical
  simp [Pi.single_apply, ite_mul]

/-- Proposition 8.4 (mean v). The mean cell gradient of the comparison solution uses the lower bias.
Proposition 8.4 (mean decomposition) expresses the bias difference as the cell mean of the slope and
the remainder. -/
theorem comparison_gradient_mean_identities_of_inputs (J : ℕ) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_g_fresh_T_shells : ∀ (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d),
      (freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
      (fun x ↦ (sigmaBar M (m - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) ∧
    Continuous (freshTensorAt M z m g ω) ∧
    (∀ᵐ x ∂volume.restrict (cube z m),
      ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x) ∧
    (∀ x : cube z m, freshTensorAt M z m g ω x =
      (sigmaBar M (m - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensorAt z m (ω k) x))
    (l_app_shell :
      let zpow_smul_mem_cube (z : Vec d) (m k : ℤ) (x : cube z m) :
          (3 : ℝ) ^ (-k) • x.1 ∈ cube ((3 : ℝ) ^ (-k) • z) (m - k) := by
        rw [Prelim.mem_cube_iff_coord]
        intro i
        have h := Prelim.mem_cube_iff_coord.1 x.2 i
        have hpos : 0 < (3 : ℝ) ^ (-k) := by positivity
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hpos]
        rw [show m - k = -k + m by omega, zpow_add₀ (by norm_num)]
        linarith only [mul_lt_mul_of_pos_left h hpos]
      ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    (∀ j : ShellField d,
      Continuous (oneShellTensorAt z m j) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x)) ∧
    (∀ x : cube z m,
      Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x) ∧
      Integrable (fun ω ↦ oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
      (∫ ω, oneShellTensorAt z m (ω k) x ∂M.P.toMeasure) = 0) ∧
    (∀ (ω : ℤ → ShellField d) (e : Vec d) (ψ : ZeroTraceSobolev (cube z m)),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (oneShellTensor z m (ω k) x) e)) =
      -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (ω k x) e))) ∧
    Measure.map (fun ω : ℤ → ShellField d ↦ fun x : cube z m ↦
        (3 : ℝ) ^ (-γ * k) • oneShellTensorAt z m (ω k) x) M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦ fun x : cube z m ↦
        oneShellTensorAt ((3 : ℝ) ^ (-k) • z) (m - k) (ω 0)
          ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩) M.P.toMeasure ∧
    (∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k))) ∧
    (∀ x y : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (-k) *
          Book.Ch02.vecNorm (x.1 - y.1))) ∧
    (∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N) (q : ℝ), 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) *
          (3 : ℝ) ^ (-(d : ℝ) * ((m : ℝ) - k) / 2))))
    (l_obs :
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :=
        (⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
          inferInstance) ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) :=
        {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2)),
      Measurable (observationVector M n e' none z m y) ∧
      @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
        (observationVector M n e' none z m y) ∧
      (Book.Ch02.vecNorm e' = 1 →
        observationNeighborhood y n ⊆ cube z (m - 1) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
        let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
          observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
        Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
      (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
      (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
      (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
      Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
      ∀ q : ℝ, 1 ≤ q →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
        (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
          ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ))
    (e_mean_scalar : ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ, ∀ j : ℤ,
      |b j| ≤ C * Real.sqrt γ ∧
      ∀ ξ : Vec d,
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ,
      (∀ j : ℤ, ∀ ξ : Vec d,
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) = (1 + b j) • ξ) ∧
      ∀ n g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let m := ladderScale g₀ (blockLength γ) k
      let L := m - blockLength γ
      let c := m - ((J : ℤ) + 1) * blockLength γ
      (∀ a ∈ cellIndex d (L - 2) (m - 2),
        let z := triadicLatticePoint (L - 2) a
        ∀ e : Vec d, vecNorm e = 1 →
        let G := fun ω ↦ volumeAverageVec (cube z (L - 2))
          (harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e))
        Integrable G M.P.toMeasure ∧ (∫ ω, G ω ∂M.P.toMeasure) = (1 + b L) • e) ∧
      ∀ i j : Fin d,
        let e : Vec d := Pi.single j 1
        let e' : Vec d := Pi.single i 1
        (b m - b L) * vecDot e' e =
          latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2)
            (fun z' ↦ ∫ ω, vecDot (observationVector M (c - 2) e' none z' c z' ω)
              (matVecMul (twoLevelSigma M m L c z z' ω) e) +
              vecDot e' (volumeAverageVec (cube z' (c - 2))
                (threeScaleRemainderGrad M m L c z z' ω e)) ∂M.P.toMeasure)) := by
  dsimp only at l_app_shell l_obs
  obtain ⟨K, hK, Happ⟩ := l_app_shell
  obtain ⟨Cobs, hCobs, Hobs, _, Hgen, _⟩ := l_obs
  obtain ⟨C₀, hC₀, C, γ₁, hC, hγ₁, hγ₁', Hbias⟩ := e_mean_scalar
  refine ⟨min γ₁ (1 / 4), lt_min hγ₁ (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγle M hM hR
  obtain ⟨b, hb⟩ := Hbias γ hγ (hγle.trans (min_le_left _ _)) M hM hR
  refine ⟨b, fun j ↦ (hb j).2, ?_⟩
  intro n g₀ hg₀ hg₁ k hk m L c
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hLm : L ≤ m := sub_le_self _ hh
  have hcL : c ≤ L := by
    dsimp only [c, L]
    linarith only [mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh]
  have hPair (a : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2)) :
      let z := triadicLatticePoint (L - 2) a
      (∀ i j : Fin d, Integrable (fun ω ↦ freshPairMatrix M 0 z m L ω i j) M.P.toMeasure) ∧
      ∀ e : Vec d,
        let G := fun ω ↦ volumeAverageVec (cube z (L - 2))
          (harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e))
        Integrable G M.P.toMeasure ∧ (∫ ω, G ω ∂M.P.toMeasure) = (1 + b L) • e := by
    intro z
    have hz : z ∈ cube 0 (m - 2) := by
      change z ∈ (0 : Vec d) +ᵥ openCubeSet (originCube d (m - 2))
      rw [zero_vadd]
      exact ha
    have hzg : ∃ a : Fin d → ℤ, z = (3 : ℝ) ^ (L - 2) • fun i ↦ (a i : ℝ) := ⟨a, rfl⟩
    have hzz : z ∈ cube z (L - 2) := by
      refine Prelim.mem_cube_iff_coord.2 fun i ↦ ?_
      rw [sub_self, abs_zero]
      positivity
    have hObsLE : ((⨆ k ≤ L, ⨆ x ∈ cube z L,
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}) ≤ sigmaLE M L := by
      rw [sigmaLE]
      refine sup_le_sup (iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ ?_) le_rfl
      exact ((ShellField.measurable_eval x).comp
        (Cutoff.measurable_shellCoordinate_shellIndexSigma (Set.mem_Iic.2 hk))).comap_le
    have hQ (i : Fin d) : Measurable[sigmaLE M L]
        (observationVector M (L - 2) (Pi.single i 1) none z L z) :=
      ((Hobs M γ cstar hM (L - 2) L z z (Pi.single i 1) (by omega) hzg hzg hzz).2.1).mono hObsLE le_rfl
    have hsub : cube z (L - 2) ⊆ cube 0 m := fun _ h ↦ (deletion_cube_margin hLm hz h).1
    have hdec (ω : ℤ → ShellField d) := (e_g_fresh_T_shells M 0 m (m - L).toNat ω).1
    have hrep := (Happ γ cstar M hM hR 0 m m le_rfl).1
    have hm (t : cube (0 : Vec d) m) := ((Happ γ cstar M hM hR 0 m m le_rfl).2.1 t).1
    have hfresh : Measurable[Cutoff.shellIndexSigma (Set.Ioc L m)] (freshPairMatrix M 0 z m L) :=
      freshPairMatrix_measurable_of_shellCoordinates M 0 z m L hLm hsub id _
        (fun r hr ↦ Cutoff.measurable_shellCoordinate_shellIndexSigma (Finset.mem_Ioc.1 hr))
        (deletion_single_average M 0 z m L m hLm hz 1 le_rfl K γ hrep hm
          (fun t ht ↦ (Happ γ cstar M hM hR 0 m m le_rfl).2.2.2.2.1 t ht 1 le_rfl)).1 hdec
    have hFm := freshPairMatrix_integral_entry_of_shell_moments M 0 z m L hLm hsub hdec hrep hm
      (fun r hr t ↦ ((Happ γ cstar M hM hR 0 m r (Finset.mem_Ioc.1 hr).2).2.1 t).2)
      (fun r ↦ ENNReal.ofReal (K * Real.sqrt 1 * (3 : ℝ) ^ (γ * r))) (fun _ _ ↦ ENNReal.ofReal_lt_top)
      (fun r hr t ↦ by
        rw [← ENNReal.ofReal_one]
        exact (Happ γ cstar M hM hR 0 m r (Finset.mem_Ioc.1 hr).2).2.2.2.2.1
          ⟨t.1, hsub t.2⟩ (deletion_cube_margin hLm hz t.2).2 1 le_rfl)
    exact ⟨fun i j ↦ (hFm i j).1, fun e ↦ mean_v_mulVec M hR m L (b L) (hb L).2 z hzg hQ hfresh hFm e⟩
  refine ⟨fun a ha e _ ↦ (hPair a ha).2 e, ?_⟩
  intro i j e e'
  let μ := M.P.toMeasure
  have hentry {X : (ℤ → ShellField d) → Vec d} {v : Vec d}
      (hX : Integrable X μ ∧ (∫ ω, X ω ∂μ) = v) :
      Integrable (fun ω ↦ X ω i) μ ∧ (∫ ω, X ω i ∂μ) = v i :=
    ⟨hX.1.eval i, (eval_integral (fun k ↦ hX.1.eval k) i).symm.trans (congrFun hX.2 i)⟩
  have h := comparison_bias_difference_grid_of_inputs ⟨Cobs, hCobs, Hgen⟩ M m L c hcL hLm
    e i (1 + b m) (1 + b L) (hentry ((hb m).2 e))
    (fun a ha ↦ hentry ((hPair a ha).2 e)) (fun a ha ↦ (hPair a ha).1)
  have hdot (v : Vec d) : vecDot e' v = v i := by
    change Pi.single i (1 : ℝ) ⬝ᵥ v = v i
    rw [single_dotProduct, one_mul]
  simpa only [hdot, volumeAverageVec, add_sub_add_left_eq_sub] using h

end AZCondensed.Slopes
