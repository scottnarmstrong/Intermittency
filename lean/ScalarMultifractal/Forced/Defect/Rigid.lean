module

public import SpontaneousStochasticity.Cellprob.Factors
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import SpontaneousStochasticity.Interfaces.Energyform
import ScalarMultifractal.Forced.Defect.Cost
import ScalarMultifractal.Forced.Defect.Current
import ScalarMultifractal.Forced.Resolvent.Basic
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Domain.Close.GradientTest
import SpontaneousStochasticity.Domain.Close.LocalCells
import SpontaneousStochasticity.Domain.Close.PhysicalCellPairing
import SpontaneousStochasticity.Domain.PairingLimit

/-!
# No dissipation, no gradient

`sections/14-forced.tex:40,59`, Lemma 13.1(d) for one regular sample: if the local dissipations
`∫ χ ν_n |∇θ^{ν_n}|²` tend to `0` along viscosities with a bounded cost factor, the distributional
gradient of `θ = lim θ^{ν_n}` vanishes on `{χ > 0}`. This replaces the use of
`[SS, Theorem 12.2(iii)]`, for every `λ > 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 TopologicalSpace Filter
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
  SpontaneousStochasticity.Cellprob
open scoped ENNReal Distributions Topology

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ lam : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ}
  {f θ : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))} {ν : ℕ → {v : ℝ // 0 < v}}
  {u : ℕ → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}

/-- The zero gradient where the cutoff is `1`: the two-scale estimate of the pairing of `∇u_n` with
a test. -/
private theorem gradient_zero_of_cutoff_one [NeZero d] (hd : 2 ≤ d) (hlam : 0 < lam)
    (Q : Homogenization.TriadicCube d) {K : ℝ≥0∞} (hK : K < ⊤)
    (hu : ∀ n, isWholeSpaceWeakResolvent hγ j (ν n) lam f (u n))
    (hθ : Tendsto (fun n ↦ (u n).1) atTop (𝓝 θ))
    (hc : ∀ n, cellCostFactor hγ j Q (ν n) (γ / 4) ≤ K) (χ : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (h0 : ∀ x, 0 ≤ χ x)
    (hz : Tendsto (fun n ↦ ∫ x, χ x * ((ν n).1 * ‖(u n).2 x‖ ^ 2)) atTop (𝓝 0))
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφχ : tsupport φ ⊆ interior {x | χ x = 1}) (hφQ : tsupport φ ⊆ openCubeSet Q) (i : Fin d) :
    ∫ x, θ x * fderiv ℝ φ x (basisVec i) = 0 := by
  classical
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ψ : 𝓓((⊤ : Opens (Vec d)), EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x ↦ φ x • e, hφ.smul contDiff_const, hφc.smul_right, Set.subset_univ _⟩
  -- the divergence of the test
  have hdiv x : ∑ k, fderiv ℝ ψ x (basisVec k) k = fderiv ℝ φ x (basisVec i) := by
    have h1 : fderiv ℝ ψ x = (fderiv ℝ φ x).smulRight e :=
      fderiv_smul_const (hφ.differentiable (by simp) x) e
    rw [h1, Finset.sum_eq_single i (fun k _ hk ↦ by simp [e, hk]) (by simp)]
    simp [e]
  choose w hw hwg using fun n ↦ exists_h1Function_viscousResolvent (hu n)
  have hP := Domain.domain_gradient_pairing_tendsto_weak (G := ⊤) (U := ⊤) le_rfl ψ w θ
    (hθ.congr fun n ↦ (Lp.ext ((w n).coeFn_toScalarL2.trans (.of_eq (hw n)))).symm)
  simp only [hdiv] at hP
  let D := cubeDomain Q
  choose J hJ _ hJn using fun n ↦ exists_current_viscousResolvent hd hlam (hu n)
    ⟨D, D.isOpen⟩ D.isDomain
  obtain ⟨B, hB, hcell⟩ := exists_cell_bound_of_cellCostFactor_le (d := d) (γ := γ) hK
  have ha : 0 < γ + γ / 4 := by linarith only [hγ.1]
  have ha' : γ + γ / 4 ≤ 1 / 2 := by linarith only [hγ.2]
  obtain ⟨C, hC, hpair⟩ := Domain.domain_physical_local_pairing (d := d) ha ha'
  -- the components of the test as functions of `H¹(Q)`
  have hcomp (k : Fin d) : ContDiff ℝ 1 fun x ↦ ψ x k :=
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp ψ.contDiff).of_le (by
      simp)
  let t (k : Fin d) : H1Function (openCubeSet Q) := H1Function.ofContDiff D.isOpen (hcomp k)
    (ψ.hasCompactSupport.comp_left (g := fun v : EuclideanSpace ℝ (Fin d) ↦ v k) rfl)
  have ht : MemVectorL2 (openCubeSet Q) fun x k ↦ t k x := MemLp.of_eval fun k ↦ (t k).memL2
  obtain ⟨m₀, hm₀⟩ :=
    eventually_atTop.1 (Domain.domain_cells_meeting_compact hφc.isCompact isOpen_interior hφχ hφQ)
  choose S hS hSχ hSφ using fun m : ℕ ↦ hm₀ (m + m₀) (Nat.le_add_left _ _)
  have h := Domain.domain_pairing_zero_of_scale_estimate (a := γ + γ / 4) (C := C * B)
    (B := 2 * ‖f‖)
    (T := ‖toHilbertVectorL2OfVecField ht‖)
    (D := Real.sqrt (∑ k : Fin d, ∑ l : Fin d, ∫ x in openCubeSet Q, (t k).grad x l ^ 2))
    (r := fun m ↦ cubeScaleFactor Q / (3 : ℝ) ^ (m + m₀)) (g := fun n ↦ ‖(J n).1.2‖)
    (by linarith only [ha']) (mul_nonneg hC (zero_le_one.trans hB)) (norm_nonneg _)
    (Real.sqrt_nonneg _)
    (fun m ↦ by unfold cubeScaleFactor; positivity)
    ((Domain.domain_cell_scale_tendsto_zero Q).comp (tendsto_add_atTop_nat m₀)) hP hz hJn fun m n ↦
      ?_
  · rw [neg_eq_zero] at h
    exact setIntegral_univ.symm.trans h
  · rw [← integral_weighted_vecNormSq_grad_eq (hwg n) χ (ν n).1]
    refine hpair hγ j Q (ν n) hB (hcell hγ j Q (ν n) _ (hc n)) (Set.subset_univ _) (w n) (J n)
      (by rw [hwg n]; exact hJ n) (m + m₀) (S m) (hS m) χ h0 t
      (fun x hx ↦ interior_subset (s := {x | χ x = 1}) (hSχ m hx)) ?_ ht
    filter_upwards [hSφ m] with x hx hxN
    funext k
    change (φ x • e) k = 0
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxN (hx h), zero_smul]
    rfl

/-- **Lemma 13.1(d), one sample.** If the local dissipations `∫ χ ν_n |∇u_n|²` of the resolvents
tend to `0`, for a nonnegative `χ` in the cube `□_M` and viscosities with a bounded cost factor on
`□_M`, then the limit `θ` of the resolvents has zero distributional gradient on `{χ > 0}`. -/
theorem gradient_zero_of_dissipation_zero [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ)
    (hlam : 0 < lam) (f θ : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (M : ℕ+)
    (χ : Vec d → ℝ)
    (hχ : Continuous χ) (hs : tsupport χ ⊆ (triadicCube d M : Set (Vec d))) (h0 : ∀ x, 0 ≤ χ x)
    (ν : ℕ → {v : ℝ // 0 < v}) (u : ℕ → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) {K : ℝ≥0∞} (hK : K < ⊤)
    (hu : ∀ n, isWholeSpaceWeakResolvent hγ j (ν n) lam f (u n))
    (hθ : Tendsto (fun n ↦ (u n).1) atTop (𝓝 θ))
    (hc : ∀ n, cellCostFactor hγ j (originCube d (M : ℤ)) (ν n) (γ / 4) ≤ K)
    (hz : Tendsto (fun n ↦ ∫ x, χ x * ((ν n).1 * ‖(u n).2 x‖ ^ 2)) atTop (𝓝 0))
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ {x | 0 < χ x}) (i : Fin d) :
    ∫ x, θ x * fderiv ℝ φ x (basisVec i) = 0 := by
  let U : Opens (Vec d) := ⟨{x | 0 < χ x}, isOpen_lt continuous_const hχ⟩
  have hUQ : {x | 0 < χ x} ⊆ openCubeSet (originCube d (M : ℤ)) := by
    refine Set.Subset.trans (fun x hx ↦ subset_tsupport χ (ne_of_gt hx)) (hs.trans ?_)
    exact (Cellpair.triadicCube_eq_cellpair_openCubeSet d M).le
  -- a cutoff `η ≤ c χ` which is `1` near the support of `φ`
  obtain ⟨η, hη0, hηφ⟩ := Domain.domain_exists_nonneg_cutoff U hφc.isCompact hφs
  obtain ⟨c, hc0, hηχ⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, η x ≤ c * χ x := by
    obtain ⟨b, hb⟩ := η.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (f := fun x ↦ η x / χ x) (η.continuous.continuousOn.div hχ.continuousOn fun x hx ↦
        (η.tsupport_subset hx).ne')
    refine ⟨max b 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport η
    · have hpos : 0 < χ x := η.tsupport_subset hx
      exact (div_le_iff₀ hpos).1 (((le_abs_self _).trans (hb x hx)).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact mul_nonneg (le_max_right _ _) (h0 x)
  let η' : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨η, η.contDiff, η.hasCompactSupport, Set.subset_univ _⟩
  have hint (g : Vec d → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) (n : ℕ) :
      Integrable fun x ↦ g x * ((ν n).1 * ‖(u n).2 x‖ ^ 2) := by
    obtain ⟨b, hb⟩ := hgc.exists_bound_of_continuous hg
    exact ((Lp.memLp (u n).2).norm.integrable_sq.const_mul _).bdd_mul hg.aestronglyMeasurable
      (.of_forall hb)
  have hχc : HasCompactSupport χ := hasCompactSupport_of_tsupport_subset_triadicCube hs
  have hen (n : ℕ) (x : Vec d) : 0 ≤ (ν n).1 * ‖(u n).2 x‖ ^ 2 :=
    mul_nonneg (ν n).2.le (sq_nonneg _)
  refine gradient_zero_of_cutoff_one hd hlam (originCube d (M : ℤ)) hK hu hθ hc η' hη0 ?_ hφ hφc hηφ
    (hφs.trans hUQ) i
  refine squeeze_zero (fun n ↦ integral_nonneg fun x ↦ mul_nonneg (hη0 x) (hen n x)) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hz.const_mul c)
  rw [← integral_const_mul]
  refine integral_mono (hint η η.continuous η.hasCompactSupport n)
    ((hint χ hχ hχc n).const_mul c) fun x ↦ ?_
  exact (mul_le_mul_of_nonneg_right (hηχ x) (hen n x)).trans_eq (mul_assoc _ _ _)

end ScalarMultifractal.Forced
