module

public import SpontaneousStochasticity.Resolvent.Killed.LocalToGlobalHolder
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
public import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionBox
public import Homogenization.Sobolev.Foundations.AxisCube
import SpontaneousStochasticity.Resolvent.Killed.CubePatchGeometry
import SpontaneousStochasticity.Resolvent.Killed.CubeRepresentativeGlue
import SpontaneousStochasticity.Resolvent.Killed.VectorBoundaryEstimate
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.ContinuousCoeffResolvent

/-!
# Half-Hölder regularity on the closed cube

Use a common cover for all translates and all streams with a prescribed
seminorm bound, and glue the continuous representatives on the patches.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

variable {d : ℕ}

private theorem killed_norm_ae_le_linf {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} {f : X → Y} (hf : MemLp f ⊤ μ) :
    ∀ᵐ y ∂μ, ‖f y‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with y hy
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, ← ofReal_norm] at hy
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono hf.eLpNorm_ne_top hy

/-- Extend a continuous skew coefficient measurably by zero off its closed domain. -/
theorem killed_continuous_coeff_extension {K : Set (Vec d)}
    (hK : MeasurableSet K) {k : CoeffField d} (hc : ContinuousOn k K)
    (hs : ∀ y ∈ K, matTranspose (k y) = -k y) :
    ∃ b : CoeffField d, Measurable b ∧ ContinuousOn b K ∧
      (∀ y, matTranspose (b y) = -b y) ∧ Set.EqOn b k K := by
  classical
  let b := K.piecewise k (fun _ => 0)
  have he : Set.EqOn b k K := fun y hy => Set.piecewise_eq_of_mem _ _ _ hy
  refine ⟨b, hc.measurable_piecewise continuousOn_const hK, hc.congr he, ?_, he⟩
  intro y
  by_cases hy : y ∈ K
  · rw [he hy]
    exact hs y hy
  · have hb : b y = 0 := Set.piecewise_eq_of_notMem _ _ _ hy
    rw [hb]
    simp [matTranspose]

/-- The undiscounted Dirichlet solution has a half-Hölder representative.
The constant is uniform in translation, viscosity above the lower bound,
and every skew stream with the prescribed Hölder seminorm bound. -/
theorem killed_cube_holder [NeZero d] (hd : 2 ≤ d) {L θ m K : ℝ} (hL : 0 < L)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hm : 0 < m) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {nu : ℝ}, m ≤ nu →
      ∀ {k : CoeffField d},
      ContinuousOn k {y | MemAxisCubeClosure z L y} →
      (∀ y, MemAxisCubeClosure z L y → matTranspose (k y) = -k y) →
      (∀ x y, MemAxisCubeClosure z L x → MemAxisCubeClosure z L y →
        ‖matrixToHilbertOperator (k y - k x)‖ ≤ K * euclideanNorm (y - x) ^ θ) →
      ∀ {g : Vec d → ℝ} {G : Vec d → Vec d},
      MemScalarLInfOn (axisCube z L) g → MemLp G ⊤ (volume.restrict (axisCube z L)) →
      ∀ (u : H10Function (axisCube z L)),
      IsMatrixDivFormWeakSolutionZerothOrderOn (fun y => nu • (1 : Mat d) + k y)
        (axisCube z L) u.toH1Function g G →
      ∃ V : Vec d → ℝ, ContinuousOn V {y | MemAxisCubeClosure z L y} ∧
        V =ᵐ[volume.restrict (axisCube z L)] u.toH1Function.toFun ∧
        (∀ y, MemAxisCubeClosure z L y → y ∉ axisCube z L → V y = 0) ∧
        EuclideanHolderBoundOn {y | MemAxisCubeClosure z L y} (1 / 2)
          (C * (scalarLInfSizeOn (axisCube z L) g +
              (eLpNorm (hilbertifyVecField G) ⊤ (volume.restrict (axisCube z L))).toReal +
              ‖u.toH1Function.gradToHilbertVectorL2‖)) V := by
  classical
  let δ := smallContrastThreshold d (1 / 2 : ℝ)
  have hδ : 0 < δ := by dsimp [δ, smallContrastThreshold]; positivity
  let Q₀ : Set (Vec d) := {y | MemAxisCubeClosure 0 L y}
  have hRadii (x : Q₀) := killed_exists_holder_patch_radius 0 hL hθ.1 hK hm hδ x.property
  choose r hr hclear hsize using hRadii
  have hEst (x : Q₀) := killed_boundary_local_vector_estimate hd hm (hr x)
  choose c hc hlocal using hEst
  let U (x : Q₀) := euclideanBall (x : Vec d) (r x / 2)
  have hU : Q₀ ⊆ ⋃ x, U x := fun x hx =>
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, center_mem_euclideanBall x (half_pos (hr ⟨x, hx⟩))⟩
  obtain ⟨C, hC, hglobal⟩ := killed_holder_global_of_local
    (isCompact_memAxisCubeClosure (0 : Vec d) L) (killed_convex_closedCube (0 : Vec d) L)
    U c (fun x : Q₀ => isOpen_euclideanBall (x : Vec d) (r x / 2)) hU hc
  refine ⟨C, hC, ?_⟩
  intro z nu hnu k hkcont hk hkmod g G hg hG u hu
  let Q := axisCube z L
  let Qc : Set (Vec d) := {y | MemAxisCubeClosure z L y}
  obtain ⟨b, hbm, hbc, hbs, hbk⟩ :=
    killed_continuous_coeff_extension (isCompact_memAxisCubeClosure z L).measurableSet hkcont hk
  have hu' : IsMatrixDivFormWeakSolutionZerothOrderOn (fun y => nu • (1 : Mat d) + b y)
      Q u.toH1Function g G := by
    intro φ
    refine (setIntegral_congr_fun (isOpen_axisCube z L).measurableSet fun y hy => ?_).trans (hu φ)
    simp only [hbk (axisCube_subset_closureSet z L hy)]
  let M := scalarLInfSizeOn Q g
  let N := (eLpNorm (hilbertifyVecField G) ⊤ (volume.restrict Q)).toReal
  let E := ‖u.toH1Function.gradToHilbertVectorL2‖
  let T := E + M + N
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hgM : ∀ᵐ y ∂volume.restrict Q, |g y| ≤ M := by
    simpa only [M, Q, scalarLInfSizeOn, Real.norm_eq_abs] using killed_norm_ae_le_linf hg
  have hGhilbert : MemLp (hilbertifyVecField G) ⊤ (volume.restrict Q) :=
    (HilbertVec.ofVecL d).comp_memLp' hG
  have hGN : ∀ᵐ y ∂volume.restrict Q, euclideanNorm (G y) ≤ N := by
    simpa only [hilbertifyVecField, euclideanNorm_eq_norm_ofVec] using
      killed_norm_ae_le_linf hGhilbert
  have hpatch (x : Q₀) :
      ∃ V : Vec d → ℝ, ContinuousOn V (euclideanBall (z + (x : Vec d)) (r x / 2)) ∧
        V =ᵐ[volume.restrict (euclideanBall (z + (x : Vec d)) (r x / 2) ∩ Q)] u.toH1Function.toFun ∧
        (∀ y ∈ euclideanBall (z + (x : Vec d)) (r x / 2), MemAxisCubeClosure z L y → y ∉ Q → V y = 0) ∧
        EuclideanHolderBoundOn (euclideanBall (z + (x : Vec d)) (r x / 2)) (1 / 2) (c x * T) V := by
    have hx : MemAxisCubeClosure z L (z + (x : Vec d)) := (killed_mem_closedCube_add z x L).2 x.property
    apply hlocal x z hL (z + (x : Vec d)) (killed_faceClearance_add (hclear x)) hnu hM hN
      hbs hbm hbc _ hg hG hgM hGN u hu'
    intro y hy hyc
    rw [hbk hyc, hbk hx]
    have hn : euclideanNorm (y - (z + (x : Vec d))) ≤ r x := by
      change euclideanSqDist y (z + (x : Vec d)) < (r x) ^ 2 at hy
      rw [euclideanSqDist_eq_euclideanDist_sq] at hy
      apply (sq_le_sq₀ (euclideanNorm_nonneg _) (hr x).le).1
      exact hy.le
    exact (hkmod _ y hx hyc).trans <|
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (euclideanNorm_nonneg _) hn hθ.1.le) hK).trans
        (hsize x)
  have hpatchAll (y : Vec d) (hy : MemAxisCubeClosure z L y) :
      ∃ s > 0, ∃ V : Vec d → ℝ, ContinuousOn V (euclideanBall y s) ∧
        V =ᵐ[volume.restrict (euclideanBall y s ∩ Q)] u.toH1Function.toFun ∧
        ∀ w ∈ euclideanBall y s, MemAxisCubeClosure z L w → w ∉ Q → V w = 0 := by
    have he : z + (y - z) = y := by abel
    let x : Q₀ := ⟨y - z, (killed_mem_closedCube_add z (y - z) L).1 (by rwa [he])⟩
    obtain ⟨V, hvc, hva, hvz, -⟩ := hpatch x
    have he' : z + (x : Vec d) = y := he
    rw [he'] at hvc hva hvz
    exact ⟨r x / 2, half_pos (hr x), V, hvc, hva, hvz⟩
  obtain ⟨V, hVc, hVa, hVz, hEq⟩ := killed_cube_representative_of_local z L _ hpatchAll
  let V₀ : Vec d → ℝ := fun y => V (z + y)
  have hVl (x : Q₀) : EuclideanHolderBoundOn (Q₀ ∩ U x) (1 / 2) (c x * T) V₀ := by
    obtain ⟨W, hWc, hWa, hWz, hWH⟩ := hpatch x
    have hx : MemAxisCubeClosure z L (z + (x : Vec d)) := (killed_mem_closedCube_add z x L).2 x.property
    have heq := hEq (z + (x : Vec d)) hx _ (half_pos (hr x)) W hWc hWa hWz
    intro y hy y' hy'
    have hmem (p : Vec d) (hp : p ∈ Q₀ ∩ U x) :
        z + p ∈ Qc ∩ euclideanBall (z + (x : Vec d)) (r x / 2) :=
      ⟨(killed_mem_closedCube_add z p L).2 hp.1, (killed_mem_euclideanBall_add z x p _).2 hp.2⟩
    change |V (z + y) - V (z + y')| ≤ _
    rw [heq (hmem y hy), heq (hmem y' hy')]
    simpa only [show z + y - (z + y') = y - y' by abel] using
      hWH (z + y) (hmem y hy).2 (z + y') (hmem y' hy').2
  have hVh := hglobal (show 0 ≤ T from by dsimp only [T]; positivity) hVl
  refine ⟨V, hVc, hVa, hVz, ?_⟩
  intro y hy w hw
  have hyEq : z + (y - z) = y := by abel
  have hwEq : z + (w - z) = w := by abel
  have hy₀ : y - z ∈ Q₀ := (killed_mem_closedCube_add z (y - z) L).1 (by rwa [hyEq])
  have hw₀ : w - z ∈ Q₀ := (killed_mem_closedCube_add z (w - z) L).1 (by rwa [hwEq])
  have h := hVh (y - z) hy₀ (w - z) hw₀
  change |V (z + (y - z)) - V (z + (w - z))| ≤ _ at h
  rw [hyEq, hwEq, show y - z - (w - z) = y - w by abel] at h
  simpa only [T, E, M, N, add_comm, add_left_comm, add_assoc] using h

end SpontaneousStochasticity.Resolvent
