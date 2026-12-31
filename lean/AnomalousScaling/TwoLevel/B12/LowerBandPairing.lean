module

public import AnomalousScaling.TwoLevel.B12.GridPairing
import Mathlib.Probability.Independence.ZeroOne

/-!
# Conditional concentration over the lower band

The upper band supplies a common forcing vector to the lower shells.
After conditioning, Hoeffding over the lower scales adds the squares of
the bounds from the spatial grid.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem measurable_shell_pairing_in_sup (k : ℤ)
    (G : MeasurableSpace (ℤ → ShellField d))
    {U : Set (Vec d)} {g : Vec d → Vec d} (hg : Measurable g)
    {F : (ℤ → ShellField d) × Vec d → Vec d} (hF : Measurable[G.prod inferInstance] F) :
    let J := MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance
    Measurable[G ⊔ J] (fun ω ↦ ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) := by
  intro J
  let Ω := ℤ → ShellField d
  let Φ (p : Ω × ShellField d) := ∫ x in U, vecDot (g x) (matVecMul (p.2 x) (F (p.1, x)))
  have hΦ : Measurable[G.prod inferInstance] Φ :=
    @measurable_twoLevel_shell_pairing d Ω G U g hg.aestronglyMeasurable F hF
  have hk : Measurable[J] fun ω : Ω ↦ ω k := Measurable.of_comap_le le_rfl
  have hl : @Measurable Ω Ω (G ⊔ J) G id := measurable_id'' le_sup_left
  have hr : Measurable[G ⊔ J] fun ω : Ω ↦ ω k :=
    hk.mono (show J ≤ G ⊔ J from le_sup_right) le_rfl
  have hmap : @Measurable Ω (Ω × ShellField d) (G ⊔ J) (G.prod inferInstance)
      (fun ω ↦ (ω, ω k)) := hl.prodMk hr
  have hh := hΦ.comp hmap
  change Measurable[G ⊔ J] (fun ω : Ω ↦ ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) at hh
  exact hh

/-- Conditional concentration for the lower-band sum paired with a test field on the parent. -/
theorem exists_condPsi2Le_twoLevel_lowerBandPairing (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (c L m : ℤ), L ≤ m →
      let Ω := ℤ → ShellField d
      let G : MeasurableSpace Ω :=
        ⨆ j ∈ Set.Ioc L m, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
      let U := openCubeSet (originCube d m)
      ∀ (g : Vec d → Vec d), Measurable g →
      ∀ (F : Ω × Vec d → Vec d), Measurable[G.prod inferInstance] F →
        (∀ ω, IntegrableOn (fun x ↦ vecNorm (g x) * vecNorm (F (ω, x))) U) →
        (∀ ω k, k ∈ Finset.Ioc c L →
          IntegrableOn (fun x ↦ vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) U) →
        CondPsi2Le (mΩ := MeasurableSpace.pi)
          (fun ω ↦ ∑ k ∈ Finset.Ioc c L, ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x))))
          (fun ω ↦ C * √(∑ k ∈ Finset.Ioc c L, ((3 : ℝ) ^ (γ * k)) ^ 2 *
            ∑ z ∈ (descendantsAtScale (originCube d m) k).image TriadicCube.index,
              (∫ x in openCubeSet (⟨k, z⟩ : TriadicCube d), vecNorm (g x) * vecNorm (F (ω, x))) ^ 2))
          G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
  obtain ⟨C, hC, h⟩ := exists_condPsi2Le_twoLevel_parentPairing d
  refine ⟨√48 * C, by positivity, ?_⟩
  intro M γ cstar hM c L m hLm Ω G U g hg F hF hi hp
  let μ : @Measure Ω MeasurableSpace.pi := @ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P
  let J (k : ℤ) := MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance
  let K := Finset.Ioc c L
  let Lower := ↥K
  have hm (k : ℤ) : Measurable[MeasurableSpace.pi] fun ω : Ω ↦ ω k := measurable_pi_apply k
  have hJ (k : ℤ) : J k ≤ (MeasurableSpace.pi : MeasurableSpace Ω) := (hm k).comap_le
  have hG : G ≤ (MeasurableSpace.pi : MeasurableSpace Ω) := iSup₂_le fun k _ ↦ hJ k
  have hK : Disjoint (Set.Ioc L m) (Set.Ioc c L) := by
    refine Set.disjoint_left.2 fun k ha hb ↦ ?_
    exact (not_le_of_gt ha.1) hb.2
  have hind : Indep (_mΩ := MeasurableSpace.pi) G (⨆ k ∈ Set.Ioc c L, J k) μ :=
    indep_iSup_of_disjoint hJ M.shellPrefix.independent.iIndep hK
  have hmem (k : Lower) : (k : ℤ) ∈ Set.Ioc c L := Finset.mem_Ioc.1 k.2
  have hind' : Indep (_mΩ := MeasurableSpace.pi) G (⨆ k : Lower, J k) μ :=
    indep_of_indep_of_le_right hind (iSup_le fun k ↦ le_iSup_of_le (k : ℤ)
      (le_iSup_of_le (hmem k) le_rfl))
  have hindk (k : Lower) : Indep (_mΩ := MeasurableSpace.pi) G (J k) μ :=
    indep_of_indep_of_le_right hind' (le_iSup (fun k : Lower ↦ J k) k)
  let W (k : Lower) (ω : Ω) := ω k
  have hW : iIndepFun (_mΩ := MeasurableSpace.pi) W μ :=
    M.shellPrefix.independent.precomp Subtype.val_injective
  let Y (k : ℤ) (ω : Ω) := ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))
  let A (k : ℤ) (ω : Ω) :=
    ∑ z ∈ (descendantsAtScale (originCube d m) k).image TriadicCube.index,
      (∫ x in openCubeSet (⟨k, z⟩ : TriadicCube d), vecNorm (g x) * vecNorm (F (ω, x))) ^ 2
  let a (k : Lower) (ω : Ω) := C * (3 : ℝ) ^ (γ * (k : ℤ)) * √(A k ω)
  have ha (k : Lower) : CondPsi2Le (mΩ := MeasurableSpace.pi) (Y k) (a k) G μ :=
    h M γ cstar hM m k ((hmem k).2.trans hLm) G hG (hindk k) g hg F hF hi (fun ω ↦ hp ω k k.2)
  have hY (k : Lower) : Measurable[G ⊔ J k] (Y k) :=
    measurable_shell_pairing_in_sup k G hg hF
  have h0 (k : Lower) : CondCentred (mΩ := MeasurableSpace.pi) (Y k) G μ :=
    condCentred_twoLevel_shell_pairing M k G hG (hindk k) hg hF
  have hb := (condPsi2Le_sum_of_iIndepFun hG (W := W) (fun k ↦ hm k) hW hind' Finset.univ
    (fun k _ ↦ hY k) (fun k _ ↦ h0 k) (fun k _ ↦ ha k)).1
  have hy (ω : Ω) : (∑ k : Lower, Y k ω) = ∑ k ∈ K, Y k ω := Finset.sum_attach K (fun k ↦ Y k ω)
  have he (ω : Ω) : √(48 * ∑ k : Lower, a k ω ^ 2) =
      √48 * C * √(∑ k ∈ K, ((3 : ℝ) ^ (γ * k)) ^ 2 * A k ω) := by
    have hAs (k : ℤ) : 0 ≤ A k ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hv (k : Lower) : a k ω ^ 2 = C ^ 2 * (((3 : ℝ) ^ (γ * (k : ℤ))) ^ 2 * A k ω) := by
      dsimp only [a]
      rw [mul_pow, mul_pow, Real.sq_sqrt (hAs k), mul_assoc]
    simp_rw [hv, ← Finset.mul_sum]
    have hsum : (∑ k : Lower, ((3 : ℝ) ^ (γ * (k : ℤ))) ^ 2 * A k ω) =
        ∑ k ∈ K, ((3 : ℝ) ^ (γ * k)) ^ 2 * A k ω :=
      by
        change (∑ k ∈ K.attach, ((3 : ℝ) ^ (γ * (k : ℤ))) ^ 2 * A k ω) = _
        exact Finset.sum_attach K (fun k ↦ ((3 : ℝ) ^ (γ * k)) ^ 2 * A k ω)
    rw [hsum,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48), Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
    ring
  simpa only [hy, he, Y, A, K] using hb

end AnomalousScaling.TwoLevel
