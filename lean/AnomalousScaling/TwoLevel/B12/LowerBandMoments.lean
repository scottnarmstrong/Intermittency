module

public import AnomalousScaling.TwoLevel.B12.LowerBandPairing
public import AnomalousScaling.TwoLevel.B12.CellMomentBound
public import AnomalousScaling.TwoLevel.B12.ShellResponse
import AnomalousScaling.TwoLevel.B12.Duality
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# Moments of a lower-band dipole pairing

Combine the conditional concentration bound with the spatial square-sum
estimate. The resulting deterministic norm of the test field is exactly
the cell sum to which the two dipole estimates apply.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SubGaussian
open scoped ENNReal Real Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem memLp_twoLevel_vecNorm {ν : Measure (Vec d)} {f : Vec d → Vec d}
    (hf : MemLp f 2 ν) : MemLp (fun x ↦ vecNorm (f x)) 2 ν :=
  ((HilbertVec.ofVecL d).comp_memLp' hf).norm

/-- A lower-band pairing has the moment bound from the cell mass of its deterministic test
field and a uniform pointwise moment bound for its upper-band forcing. -/
theorem exists_eLpNorm'_twoLevel_lowerBandPairing_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (c L m : ℤ), L ≤ m →
      let Ω := ℤ → ShellField d
      let G : MeasurableSpace Ω :=
        ⨆ j ∈ Set.Ioc L m, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
      let U := openCubeSet (originCube d m)
      ∀ (g : Vec d → Vec d), MemVectorL2 U g →
      ∀ (F : Ω × Vec d → Vec d), Measurable[G.prod inferInstance] F →
        (∀ ω, MemVectorL2 U (fun x ↦ F (ω, x))) →
        ∀ (q : ℝ), 2 ≤ q → ∀ (B : ℝ≥0∞),
        (∀ x ∈ U, eLpNorm' (fun ω ↦ vecNorm (F (ω, x))) q (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) ≤ B) →
        let Z (ω : Ω) := ∑ k ∈ Finset.Ioc c L,
          ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))
        AEStronglyMeasurable[MeasurableSpace.pi] Z (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) ∧
        eLpNorm' Z q (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) ≤
          ENNReal.ofReal (C * √q * √(∑ k ∈ Finset.Ioc c L, ((3 : ℝ) ^ (γ * k)) ^ 2 *
            ∑ z ∈ (descendantsAtScale (originCube d m) k).image TriadicCube.index,
              (∫ x in openCubeSet (⟨k, z⟩ : TriadicCube d), vecNorm (g x)) ^ 2)) * B := by
  obtain ⟨C, hC, h⟩ := exists_condPsi2Le_twoLevel_lowerBandPairing d
  refine ⟨2 * C, by positivity, ?_⟩
  intro M γ cstar hM c L m hLm Ω G U g₀ hg₀ F hF hFL q hq B hB Z₀
  let g := hg₀.aestronglyMeasurable.mk g₀
  have hg : Measurable g := hg₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgg : g₀ =ᵐ[volume.restrict U] g := hg₀.aestronglyMeasurable.ae_eq_mk
  have hgL : MemVectorL2 U g := hg₀.ae_eq hgg
  let : MeasurableSpace Ω := MeasurableSpace.pi
  let μ : Measure Ω := M.P.toMeasure
  let K := Finset.Ioc c L
  let S (k : ℤ) := (descendantsAtScale (originCube d m) k).image TriadicCube.index
  let cell (k : ℤ) (z : Fin d → ℤ) := openCubeSet (⟨k, z⟩ : TriadicCube d)
  let a (k : ℤ) := (3 : ℝ) ^ (γ * k)
  let w (p : Σ _ : ℤ, Fin d → ℤ) (x : Vec d) := a p.1 * vecNorm (g x)
  let ν (p : Σ _ : ℤ, Fin d → ℤ) := volume.restrict (cell p.1 p.2)
  let Z (ω : Ω) := ∑ k ∈ K, ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))
  let A (ω : Ω) := √(∑ k ∈ K, a k ^ 2 * ∑ z ∈ S k,
    (∫ x in cell k z, vecNorm (g x) * vecNorm (F (ω, x))) ^ 2)
  have hG : G ≤ (MeasurableSpace.pi : MeasurableSpace Ω) := iSup₂_le fun j _ ↦
    (measurable_pi_apply j).comap_le
  have ha (k : ℤ) : 0 ≤ a k := by dsimp only [a]; positivity
  have hgN := memLp_twoLevel_vecNorm hgL
  have hgI : IntegrableOn (fun x ↦ vecNorm (g x)) U := by
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 (isBounded_openCubeSet (originCube d m)).measure_lt_top.ne
    exact hgN.integrable one_le_two
  have hU : U = cube (0 : Vec d) m := by simp only [U, cube, zero_vadd]
  have hp (ω : Ω) (k : ℤ) :
      IntegrableOn (fun x ↦ vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) U := by
    apply integrableOn_vecDot_of_memVectorL2 hgL
    rw [hU] at hFL ⊢
    exact memLp_twoLevel_shell_mulVec (ω k) (hFL ω)
  have hcond : CondPsi2Le (mΩ := MeasurableSpace.pi) Z (fun ω ↦ C * A ω) G μ :=
    h M γ cstar hM c L m hLm g hg F hF
      (fun ω ↦ hgN.integrable_mul (memLp_twoLevel_vecNorm (hFL ω))) (fun ω k _ ↦ hp ω k)
  have hZ : Measurable Z := by
    refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
    have hΦ := @measurable_twoLevel_shell_pairing d Ω G U g hg.aestronglyMeasurable F hF
    have hm : @Measurable Ω Ω MeasurableSpace.pi G id := measurable_id'' hG
    have hk : Measurable fun ω : Ω ↦ ω k := measurable_pi_apply k
    have hm' : @Measurable Ω (Ω × ShellField d) MeasurableSpace.pi (G.prod inferInstance)
        (fun ω ↦ (ω, ω k)) := hm.prodMk hk
    have hh := hΦ.comp hm'
    change Measurable (fun ω : Ω ↦ ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) at hh
    exact hh
  have hsub (k : ℤ) (hk : k ∈ K) (z : Fin d → ℤ) (hz : z ∈ S k) : cell k z ⊆ U := by
    obtain ⟨R, hR, hRz⟩ := Finset.mem_image.1 hz
    have hkm := (Finset.mem_Ioc.1 hk).2.trans hLm
    have hs := scale_eq_sub_of_mem_descendantsAtScale (Q := originCube d m) hkm hR
    change R.scale = m - ((m - k).toNat : ℤ) at hs
    have hRs : R.scale = k := by omega
    have hRc : R = ⟨k, z⟩ := by cases R; congr
    change openCubeSet (⟨k, z⟩ : TriadicCube d) ⊆ U
    rw [← hRc]
    exact openCubeSet_subset_of_mem_descendantsAtDepth
      ((descendantsAtScale_eq_descendantsAtDepth (originCube d m) hkm) ▸ hR)
  have hZZ : Z₀ = Z := by
    funext ω
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
    exact hgg.mono fun x hx ↦ congrArg (fun v ↦ vecDot v (matVecMul (ω k x) (F (ω, x)))) hx
  have hggInt (k : ℤ) (hk : k ∈ K) (z : Fin d → ℤ) (hz : z ∈ S k) :
      ∫ x in cell k z, vecNorm (g₀ x) = ∫ x in cell k z, vecNorm (g x) :=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (hsub k hk z hz) hgg).mono
      fun _ hx ↦ congrArg vecNorm hx)
  rw [hZZ]
  refine ⟨hZ.aestronglyMeasurable, ?_⟩
  have hmass : (∑ k ∈ K, a k ^ 2 * ∑ z ∈ S k, (∫ x in cell k z, vecNorm (g₀ x)) ^ 2) =
      ∑ k ∈ K, a k ^ 2 * ∑ z ∈ S k, (∫ x in cell k z, vecNorm (g x)) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ congrArg (a k ^ 2 * ·) ?_
    exact Finset.sum_congr rfl fun z hz ↦ congrArg (· ^ 2) (hggInt k hk z hz)
  change eLpNorm' Z q μ ≤ ENNReal.ofReal (2 * C * √q *
    √(∑ k ∈ K, a k ^ 2 * ∑ z ∈ S k, (∫ x in cell k z, vecNorm (g₀ x)) ^ 2)) * B
  rw [hmass]
  have hNF : Measurable fun p : Ω × Vec d ↦ vecNorm (F p) := by
    have hFm : Measurable F :=
      hF.comp (((measurable_id'' hG).comp measurable_fst).prodMk measurable_snd)
    exact Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.measurable.comp hFm
  have hng : Measurable fun x ↦ vecNorm (g x) :=
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.measurable.comp hg
  have hA := eLpNorm'_sqrt_sum_sq_weightedSpatialIntegral_le (μ := μ) (K.sigma S)
    (ν := ν) (w := w) (fun p _ ↦ hng.const_mul (a p.1))
    (fun p hp ↦ ((hgI.mono_set (hsub p.1 (Finset.mem_sigma.1 hp).1 p.2 (Finset.mem_sigma.1 hp).2)).const_mul _))
    (fun p _ x ↦ mul_nonneg (ha p.1) (vecNorm_nonneg _)) hNF hq
    (fun p hp ↦ ae_restrict_of_forall_mem (isOpen_openCubeSet _).measurableSet fun x hx ↦
      hB x (hsub p.1 (Finset.mem_sigma.1 hp).1 p.2 (Finset.mem_sigma.1 hp).2 hx))
  simp only [ν, w, Finset.sum_sigma, mul_assoc, integral_const_mul, mul_pow, ← Finset.mul_sum] at hA
  change eLpNorm' A q μ ≤ _ at hA
  refine (hcond.eLpNorm'_le hG hZ.aestronglyMeasurable (by linarith)).trans ?_
  have hmul := (eLpNorm'_const_smul_le (c := C) (show 0 < q by linarith) (f := A) (μ := μ)).trans
    (mul_le_mul_right hA _)
  rw [Real.enorm_of_nonneg hC.le] at hmul
  refine (mul_le_mul_right hmul _).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end AnomalousScaling.TwoLevel
