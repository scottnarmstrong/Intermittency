module

public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Common.Sobolev.Basic.Dual
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Prod
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! Compact exhaustion and countable testing for random distributions. -/

public section

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal Distributions BoundedContinuousFunction

namespace MatrixChaos.RandDist

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Test (d : ℕ) := TestFunction (⊤ : Opens (Space d)) ℝ ⊤
private abbrev Tests (d : ℕ) := Fin d → Fin d → Test d
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The compact balls used to exhaust the supports of test functions. -/
@[expose] def supportBall (d n : ℕ) : Compacts (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.closedBall 0 (n + 1), isCompact_closedBall _ _⟩

/-- A compact support lies inside a ball of the exhaustion. -/
theorem subset_supportBall {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ n, K ⊆ supportBall d n := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨n, fun x hx => by
    change x ∈ Metric.closedBall 0 (n + 1)
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hR x hx]⟩

/-- A smooth compactly supported cutoff equal to one on the exhaustion ball. -/
noncomputable def cutoff (d n : ℕ) :
    TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
  let b : ContDiffBump (0 : Space d) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩

/-- The cutoff acts as the identity on the corresponding compactly supported tests. -/
theorem testSmul_cutoff_eq (n : ℕ)
    (Φ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hΦ : ∀ i j, tsupport (Φ i j) ⊆ supportBall d n) :
    testSmul (cutoff d n) Φ = Φ := by
  ext i j x
  simp only [testSmul, TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
  by_cases hx : x ∈ (supportBall d n : Set (Space d))
  · have hχ : cutoff d n x = 1 := ContDiffBump.one_of_mem_closedBall _ hx
    rw [hχ, mul_one]
  · have hzero := image_eq_zero_of_notMem_tsupport (f := ⇑(Φ i j)) (fun h => hx (hΦ i j h))
    simp [hzero]

/-- A matrix test has all its entries supported in a common exhaustion ball. -/
theorem matrix_test_supportBall
    (Φ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    ∃ n, ∀ i j, tsupport (Φ i j) ⊆ supportBall d n := by
  obtain ⟨n, hn⟩ := subset_supportBall (d := d)
    (isCompact_iUnion fun i : Fin d => isCompact_iUnion fun j : Fin d => (Φ i j).hasCompactSupport)
  exact ⟨n, fun i j x hx => hn (mem_iUnion_of_mem i (mem_iUnion_of_mem j hx))⟩

private abbrev Supported (K : Compacts (Space d)) :=
  ContDiffMapSupportedIn (Space d) ℝ ⊤ K

/-- The space of smooth functions supported in a compact set `K` is second countable. -/
theorem secondCountable_supported (K : Compacts (EuclideanSpace ℝ (Fin d))) :
    SecondCountableTopology (ContDiffMapSupportedIn (EuclideanSpace ℝ (Fin d)) ℝ ⊤ K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  let D (i : ℕ) := (Space d) [×i]→L[ℝ] ℝ
  let (i : ℕ) : FiniteDimensional ℝ (D i) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  let R (i : ℕ) (f : Supported K) : C(K, D i) :=
    (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i f).toContinuousMap.restrict K
  have hind (i : ℕ) :
      induced (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i :
        Supported K → (Space d →ᵇ D i)) inferInstance = induced (R i) inferInstance := by
    let A : Set (Space d →ᵇ D i) := {f | ∀ x ∉ (K : Set (Space d)), f x = 0}
    let T (f : A) : C(K, D i) := f.val.toContinuousMap.restrict K
    have hT : Isometry T := by
      apply Isometry.of_dist_eq
      intro f g
      change dist (T f) (T g) = dist f.val g.val
      rw [dist_eq_norm (T f) (T g), dist_eq_norm f.val g.val]
      apply le_antisymm
      · apply (ContinuousMap.norm_le (T f - T g) (norm_nonneg (f.val - g.val))).mpr
        intro x
        exact BoundedContinuousFunction.norm_coe_le_norm (f.val - g.val) x
      · apply (BoundedContinuousFunction.norm_le (f := f.val - g.val) (norm_nonneg (T f - T g))).mpr
        intro x
        by_cases hx : x ∈ (K : Set (Space d))
        · exact ContinuousMap.norm_coe_le_norm (T f - T g) ⟨x, hx⟩
        · change ‖f.val x - g.val x‖ ≤ _
          rw [f.property x hx, g.property x hx, sub_zero, norm_zero]
          exact norm_nonneg _
    let S (f : Supported K) : A := ⟨ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i f,
      fun x hx => by
        rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
        exact f.iteratedFDeriv_zero_on_compl (i := i) hx⟩
    change induced (Subtype.val ∘ S) inferInstance = induced (T ∘ S) inferInstance
    rw [← induced_compose, ← induced_compose]
    change induced S (inferInstance : TopologicalSpace A) = induced S (induced T inferInstance)
    have hTopo := hT.isUniformInducing.isInducing.eq_induced
    exact congrArg (induced S) hTopo
  have ht : (inferInstance : TopologicalSpace (Supported K)) =
      ⨅ i, induced (R i) inferInstance := iInf_congr hind
  exact (congrArg (fun t => @SecondCountableTopology (Supported K) t) ht).mpr
    (secondCountableTopology_iInf (fun i => secondCountableTopology_induced _ _ (R i)))

private noncomputable def liftSupported (K : Compacts (Space d))
    (Φ : Fin d → Fin d → Supported K) : Tests d :=
  fun i j => TestFunction.ofSupportedIn (subset_univ _) (Φ i j)

private theorem continuous_include (K : Compacts (Space d)) : Continuous (liftSupported K) :=
  continuous_pi fun i => continuous_pi fun j =>
    TestFunction.continuous_ofSupportedIn (subset_univ _) |>.comp
      ((continuous_apply j).comp (continuous_apply i))

private theorem exists_include (K : Compacts (Space d)) (Φ : Tests d)
    (hΦ : ∀ i j, tsupport (Φ i j) ⊆ K) : ∃ f, liftSupported K f = Φ :=
  ⟨fun i j => ⟨Φ i j, (Φ i j).contDiff, fun _ hx => image_eq_zero_of_notMem_tsupport (fun hy => hx (hΦ i j hy))⟩, rfl⟩

/-- A countable subset of the Sobolev unit ball computes the norm of every continuous
functional. Density is taken on each compact support, within the unit ball itself. -/
theorem exists_countable_sobolev_tests (s : ℝ) :
    ∃ B : Set (Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
      B.Countable ∧ (∀ Φ ∈ B, sobolevNormSq s Φ ≤ 1) ∧
        ∀ L : (Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ,
          Continuous L → sobolevNegNorm s L = ⨆ Φ : B, ‖L Φ.val‖ₑ := by
  classical
  let K n := supportBall d n
  let U n := {f : Fin d → Fin d → Supported (K n) | sobolevNormSq s (liftSupported (K n) f) ≤ 1}
  have hcount (n : ℕ) : ∃ A : Set (U n), A.Countable ∧ Dense A := by
    let := secondCountable_supported (K n)
    exact exists_countable_dense _
  choose A hA hAd using hcount
  let B := ⋃ n, (fun f : U n => liftSupported (K n) f.val) '' A n
  have hUnit : ∀ Φ ∈ B, sobolevNormSq s Φ ≤ 1 := by
    intro Φ hΦ
    obtain ⟨n, f, _, rfl⟩ := Set.mem_iUnion.mp hΦ
    exact f.property
  refine ⟨B, countable_iUnion (fun n => (hA n).image _), hUnit, fun L hL => ?_⟩
  let F : ℝ≥0∞ := ⨆ Φ : B, ‖L Φ.val‖ₑ
  apply le_antisymm
  · refine iSup₂_le fun Φ hΦ => ?_
    obtain ⟨n, hn⟩ := matrix_test_supportBall Φ
    obtain ⟨f, rfl⟩ := exists_include (K n) Φ hn
    have hf : Continuous (fun q : U n => ‖L (liftSupported (K n) q.val)‖ₑ) :=
      (hL.comp ((continuous_include (K n)).comp continuous_subtype_val)).enorm
    have hclosed : IsClosed {q : U n | ‖L (liftSupported (K n) q.val)‖ₑ ≤ F} :=
      isClosed_le hf continuous_const
    have hsub : A n ⊆ {q : U n | ‖L (liftSupported (K n) q.val)‖ₑ ≤ F} :=
      fun q hq => by
        change ‖L (liftSupported (K n) q.val)‖ₑ ≤ F
        exact le_iSup_of_le ⟨_, mem_iUnion_of_mem n ⟨q, hq, rfl⟩⟩ le_rfl
    exact closure_minimal hsub hclosed (hAd n (⟨f, hΦ⟩ : U n))
  · refine iSup_le fun Φ => ?_
    exact le_iSup_of_le Φ.val (le_iSup_of_le (hUnit Φ.val Φ.property) le_rfl)

/-- A random family of continuous functionals has measurable dual norm, up to null sets. -/
theorem aemeasurable_sobolevNegNorm (s : ℝ)
    {L : Ω → (Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ}
    (hm : ∀ Φ, Measurable fun ω => L ω Φ)
    (hc : ∀ᵐ ω ∂P, Continuous (L ω)) :
    AEMeasurable (fun ω => sobolevNegNorm s (L ω)) P := by
  obtain ⟨B, hB, _, hnorm⟩ := exists_countable_sobolev_tests (d := d) s
  let := hB.to_subtype
  exact (Measurable.iSup fun Φ : B => (hm Φ.val).enorm).aemeasurable.congr
    (hc.mono fun ω hω => (hnorm (L ω) hω).symm)

/-- Pairing with a matrix distribution is continuous in the matrix test. -/
theorem continuous_matPairing
    (M : Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤) :
    Continuous (fun Φ => matPairing Φ M) := by
  unfold matPairing
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_apply j).comp ((continuous_apply i).comp
      (M.continuous.comp ((continuous_apply j).comp (continuous_apply i))))

/-- Pairing with a matrix distribution is homogeneous in the matrix test. -/
theorem matPairing_smul
    (M : Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤)
    (c : ℝ) (Φ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    matPairing (c • Φ) M = c * matPairing Φ M := by
  simp only [matPairing, Pi.smul_apply, map_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- A matrix test with a single entry probes the corresponding entry of the distribution. -/
theorem matPairing_single
    (M : Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤)
    (i j : Fin d) (φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    matPairing (Pi.single i (Pi.single j φ)) M = M φ i j := by
  classical
  unfold matPairing
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · simp
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · simp

/-- Smooth multiplication acts continuously on matrix tests. -/
theorem continuous_testSmul
    (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Continuous (testSmul χ) := by
  unfold testSmul
  exact continuous_pi fun i => continuous_pi fun j =>
    (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) χ.contDiff).continuous.comp
      ((continuous_apply j).comp (continuous_apply i))

/-- Smooth multiplication acts linearly on matrix tests. -/
theorem testSmul_smul
    (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (c : ℝ) (Φ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    testSmul χ (c • Φ) = c • testSmul χ Φ := by
  funext i j
  exact map_smul (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) χ.contDiff) c (Φ i j)

/-- Each matrix test pairing of a jointly measurable field is measurable. -/
theorem measurable_funPairing
    {g : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg : Measurable (Function.uncurry g))
    (Φ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Measurable (fun ω => funPairing (testMatrix Φ) (g ω)) := by
  unfold funPairing
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
  apply Measurable.stronglyMeasurable
  simp only [frob_eq_sum_entries, testMatrix, Matrix.of_apply]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((Φ i j).continuous.measurable.comp measurable_snd).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg))

private theorem locallyIntegrable_entries {g : Space d → Mat d}
    (h : ∀ n : ℕ, ∀ i j, Integrable (fun x => cutoff d n x * g x i j)) :
    ∀ i j, LocallyIntegrableOn (fun x => g x i j) (⊤ : Opens (Space d)) volume := by
  intro i j
  change LocallyIntegrableOn _ univ volume
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  obtain ⟨n, hn⟩ := subset_supportBall hK
  refine (integrableOn_congr_fun (fun x hx => ?_) hK.measurableSet).mp (h n i j).integrableOn
  have hc : cutoff d n x = 1 := ContDiffBump.one_of_mem_closedBall _ (hn hx)
  rw [hc, one_mul]

private noncomputable def fieldDistribution (g : Space d → Mat d) :
    Distribution (⊤ : Opens (Space d)) (Mat d) ⊤ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    Distribution.ofFun ⊤ (fun x => g x i j) volume ⊤

private theorem matPairing_fieldDistribution {g : Space d → Mat d}
    (h : ∀ i j, LocallyIntegrableOn (fun x => g x i j) (⊤ : Opens (Space d)) volume)
    (Φ : Tests d) : matPairing Φ (fieldDistribution g) = funPairing (testMatrix Φ) g := by
  have hi (i j : Fin d) : Integrable (fun x => Φ i j x * g x i j) :=
    (Φ i j).integrable_smul (h i j)
  have hentry (i j : Fin d) :
      fieldDistribution g (Φ i j) i j = ∫ x, Φ i j x * g x i j := by
    change Distribution.ofFun ⊤ (fun x => g x i j) volume ⊤ (Φ i j) = _
    exact Distribution.ofFun_apply (h i j)
  simp only [matPairing, hentry, funPairing, testMatrix, frob_eq_sum_entries, Matrix.of_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hi i j)).symm

/-- A jointly measurable locally integrable field admits a random-distribution version on
one common full-measure event for all tests. -/
theorem exists_randomDistribution_of_field
    {g : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hm : Measurable (Function.uncurry g))
    (h : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ i j, Integrable (fun x => cutoff d n x * g ω x i j)) :
    ∃ M : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤,
      IsRandomDistribution M ∧ ∀ᵐ ω ∂P, ∀ Φ, matPairing Φ (M ω) = funPairing (testMatrix Φ) (g ω) := by
  classical
  have hgood := ae_all_iff.mpr h
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let M (ω : Ω) := if ω ∈ N then 0 else fieldDistribution (g ω)
  have heq (ω : Ω) (hω : ω ∉ N) (Φ : Tests d) :
      matPairing Φ (M ω) = funPairing (testMatrix Φ) (g ω) := by
    have hh := locallyIntegrable_entries (g := g ω) (by
      by_contra hb
      exact hω (hNsub hb))
    dsimp only [M]
    rw [ite_eq_right hω, matPairing_fieldDistribution hh]
  refine ⟨M, fun Φ => ?_, ?_⟩
  · have hh : (fun ω => matPairing Φ (M ω)) =
        N.piecewise (fun _ => 0) (fun ω => funPairing (testMatrix Φ) (g ω)) := by
      funext ω
      by_cases hω : ω ∈ N
      · simp [M, hω, matPairing]
      · simpa only [piecewise_eq_of_notMem _ _ _ hω] using heq ω hω Φ
    rw [hh]
    exact measurable_const.piecewise hNm (measurable_funPairing hm Φ)
  · filter_upwards [(ae_iff.mpr (by simpa using hN) : ∀ᵐ ω ∂P, ω ∉ N)] with ω hω
    exact heq ω hω

end MatrixChaos.RandDist
