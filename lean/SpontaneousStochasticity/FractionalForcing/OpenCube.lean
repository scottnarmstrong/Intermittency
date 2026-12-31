module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Deterministic.CoarsePoincareRHS.Regularity
public import Homogenization.Deterministic.MultiscaleQuantities
public import Homogenization.PDE.DirichletRHS
public import Homogenization.PDE.EnergyIdentities
import SpontaneousStochasticity.FractionalForcing.Energy
import Homogenization.CoarseGraining.CoarseBounds.AeBridge
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliRHS.ZeroTraceValue
import Homogenization.Sobolev.PotentialSolenoidalCubeBridge

/-!
# Zero-trace forcing on translated open cubes

A translate is evaluated on the centered triadic partition. The boundary
extension used for the half-open cube leaves the weak equation and the
coarsened ellipticity unchanged by almost-everywhere equality.
-/

public section

namespace SpontaneousStochasticity.FractionalForcing

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support (normalizedL2On)

variable {d : ℕ}

private theorem forcing_openCube_eq_translate (z : Vec d) (j : ℤ) :
    openCube z ((3 : ℝ) ^ j) = translateSet z (openCubeSet (originCube d j)) := by
  ext x
  rw [mem_translateSet_iff_sub_mem, mem_openCubeSet_originCube_iff]
  change (∀ i ∈ Set.univ, x i ∈ Set.Ioo (z i - (3 : ℝ) ^ j / 2) (z i + (3 : ℝ) ^ j / 2)) ↔ _
  simp only [Set.mem_univ, true_implies, Set.mem_Ioo, Pi.sub_apply]
  constructor <;> intro hx i <;> obtain ⟨hl, hu⟩ := hx i <;>
    exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem forcing_lambdaSq_finite_eq_of_ae {Q : Homogenization.TriadicCube d}
    {a b : CoeffField d} (hab : a =ᵐ[volume.restrict (cubeSet Q)] b) :
    lambdaSq Q (1 / 4) (.finite 2) a = lambdaSq Q (1 / 4) (.finite 2) b := by
  have hmax (n : ℕ) :
      maxDescendantSigmaStarInvNormAtScale Q (Q.scale - (n : ℤ)) a =
        maxDescendantSigmaStarInvNormAtScale Q (Q.scale - (n : ℤ)) b := by
    unfold maxDescendantSigmaStarInvNormAtScale finsetSsup
    apply congrArg sSup
    apply Set.image_congr
    intro R hR
    have hsub := cubeSet_subset_of_mem_descendantsAtScale
      (show Q.scale - (n : ℤ) ≤ Q.scale by omega) hR
    have hRae : a =ᵐ[volume.restrict (cubeSet R)] b :=
      hab.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
    unfold coarseSigmaStarInvBlockNorm
    rw [coarseBlockMatrix_congr_of_ae_eq hRae]
  unfold lambdaSq lambdaSqFinite
  simp only [hmax]

private theorem forcing_elliptic_extension {Q : Homogenization.TriadicCube d}
    {c : CoeffField d} {b₀ : Mat d} {lam Lam : ℝ}
    (hc : IsEllipticFieldOn lam Lam (openCubeSet Q) c)
    (hb₀ : IsEllipticMatrix lam Lam b₀) :
    IsEllipticFieldOn lam Lam (cubeSet Q)
      (fun x => @ite (Mat d) (x ∈ openCubeSet Q) (Classical.propDecidable _) (c x) b₀) := by
  classical
  refine ⟨?_, ?_⟩
  · have hm : Measurable (fun x =>
        if x ∈ openCubeSet Q then c x else (0 : Mat d)) := by
      have heq : (fun x => if x ∈ openCubeSet Q then c x else (0 : Mat d)) =
          (fun x i k => if x ∈ openCubeSet Q then c x i k else 0) := by
        funext x i k
        split <;> rfl
      rw [heq]
      exact hc.1
    have hm' : Measurable (fun x =>
        if x ∈ openCubeSet Q then c x else b₀) := by
      have h := @Measurable.ite (Vec d) (Mat d) _ _ _ _ (fun x => x ∈ openCubeSet Q)
        (Classical.decPred _) (measurableSet_openCubeSet Q) hm (measurable_const (a := b₀))
      have hEq : (fun x => if x ∈ openCubeSet Q then
          (if x ∈ openCubeSet Q then c x else (0 : Mat d)) else b₀) =
          (fun x => if x ∈ openCubeSet Q then c x else b₀) := by
        funext x
        by_cases hx : x ∈ openCubeSet Q <;> simp [hx]
      rwa [hEq] at h
    have hm'' : Measurable (fun x =>
        if x ∈ cubeSet Q then (if x ∈ openCubeSet Q then c x else b₀) else (0 : Mat d)) :=
      @Measurable.ite (Vec d) (Mat d) _ _ _ _ (fun x => x ∈ cubeSet Q)
        (Classical.decPred _) (measurableSet_cubeSet Q) hm' measurable_const
    have heq : (fun x i k => if x ∈ cubeSet Q then
        (if x ∈ openCubeSet Q then c x else b₀) i k else 0) =
        (fun x => if x ∈ cubeSet Q then
          (if x ∈ openCubeSet Q then c x else b₀) else (0 : Mat d)) := by
      funext x i k
      by_cases h₁ : x ∈ cubeSet Q <;> by_cases h₂ : x ∈ openCubeSet Q <;>
        simp [h₁, h₂]
    rw [heq]
    exact hm''

  · intro x _
    by_cases hx : x ∈ openCubeSet Q
    · simpa only [ite_eq_left hx] using hc.2 x hx
    · simpa only [ite_eq_right hx] using hb₀

private theorem forcing_centered_elliptic {z : Vec d} {j : ℤ} {a : CoeffField d} {lam Lam : ℝ}
    (ha : IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a) :
    IsEllipticFieldOn lam Lam (openCubeSet (originCube d j)) (fun x => a (x + z)) := by
  classical
  have hmem (x : Vec d) :
      x ∈ openCubeSet (originCube d j) ↔ x + z ∈ openCube z ((3 : ℝ) ^ j) := by
    rw [forcing_openCube_eq_translate, mem_translateSet_iff_sub_mem, add_sub_cancel_right]
  refine ⟨?_, fun x hx => ha.2 _ ((hmem x).1 hx)⟩
  have heq : (fun x i k => if x ∈ openCubeSet (originCube d j) then a (x + z) i k else 0) =
      (fun (x : Vec d) => fun (i k : Fin d) =>
        if x ∈ openCube z ((3 : ℝ) ^ j) then a x i k else (0 : ℝ)) ∘
        (fun x => x + z) := by
    funext x i k
    rw [Function.comp_apply, hmem]
  rw [heq]
  exact ha.1.comp (measurable_id.add_const z)

private theorem forcing_origin_average (j : ℤ) (f : Vec d → ℝ) :
    volumeAverage (openCubeSet (originCube d j)) f = cubeAverage (originCube d j) f := by
  rw [volumeAverage, cubeAverage, volume_openCubeSet_toReal,
    setIntegral_cubeSet_eq_setIntegral_openCubeSet]

/-- Joint energy and value estimates on an arbitrary translated triadic
cube, with the negative sign in the weak right-hand side. -/
theorem exists_half_besov_zero_trace_openCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : Vec d) (j : ℤ) (a : CoeffField d) (F : Vec d → Vec d)
        (v : H10Function (openCube z ((3 : ℝ) ^ j))) (lam Lam : ℝ),
        IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a →
        IsZeroTraceDirichletRhsWeakSolution a (openCube z ((3 : ℝ) ^ j)) v (-F) →
        CubeVectorBesovHRegularity (originCube d j) (1 / 2) (fun x => -F (x + z)) →
        let L := (lambdaSq (originCube d j) (1 / 4) (.finite 2) (fun x => a (x + z)))⁻¹
        let B := cubeBesovPositiveVectorSeminormTwo (originCube d j) (1 / 2)
          (fun x => -F (x + z))
        Real.sqrt (volumeAverage (openCube z ((3 : ℝ) ^ j))
            (coefficientEnergyDensity a v.toH1Function.grad)) ≤ C * Real.sqrt L * B ∧
        (3 : ℝ) ^ (-j) * normalizedL2On (openCube z ((3 : ℝ) ^ j)) v.toH1Function.toFun ≤
          C * L * B := by
  obtain ⟨C, hC, h⟩ := exists_half_besov_zero_trace_estimates d
  refine ⟨C, hC, ?_⟩
  intro z j a F v lam Lam ha hw hF L B
  classical
  let Q := originCube d j
  let U := openCube z ((3 : ℝ) ^ j)
  let c : CoeffField d := fun x => a (x + z)
  let b : CoeffField d := fun x => if x ∈ openCubeSet Q then c x else a z
  let w : H10Function (openCubeSet Q) :=
    (v.castDomain (forcing_openCube_eq_translate z j)).untranslate z
  have hzero : (0 : Vec d) ∈ openCubeSet Q := by
    rw [mem_openCubeSet_originCube_iff]
    intro i
    simp only [Pi.zero_apply]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) * (3 : ℝ) ^ j := by positivity
    rw [neg_mul]
    exact ⟨neg_lt_zero.mpr hp, hp⟩
  have hb₀ : IsEllipticMatrix lam Lam (a z) := by
    have hz : z ∈ translateSet z (openCubeSet Q) := by
      rwa [mem_translateSet_iff_sub_mem, sub_self]
    exact ha.2 z (forcing_openCube_eq_translate z j ▸ hz)
  have hb := forcing_elliptic_extension (forcing_centered_elliptic ha) hb₀
  change IsEllipticFieldOn lam Lam (cubeSet Q) b at hb
  have hbc : b =ᵐ[volume.restrict (cubeSet Q)] c := by
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet Q)] with x hx
    exact ite_eq_left hx
  have hgrad : w.toH1Function.grad = fun x => v.toH1Function.grad (x + z) := by
    funext x
    simp only [w, H10Function.untranslate_toH1Function, H1Function.untranslate_grad,
      H10Function.castDomain_toH1Function_grad]
  have hval : w.toH1Function.toFun = fun x => v.toH1Function.toFun (x + z) := by
    funext x
    simp only [w, H10Function.untranslate_toH1Function, H1Function.untranslate_toFun,
      H10Function.castDomain_toH1Function_toFun]
  have hweak : IsZeroTraceDirichletRhsWeakSolution b (cubeSet Q) w.toCubeSet
      (fun x => -F (x + z)) := by
    intro φ
    let ψ : H10Function U := (φ.toOpenCubeSet.translate z).castDomain
      (forcing_openCube_eq_translate z j).symm
    have hψ : ∀ x, ψ.toH1Function.grad (x + z) = φ.toH1Function.grad x := by
      intro x
      simp only [ψ, H10Function.castDomain_toH1Function_grad, H10Function.translate_toH1Function,
        H1Function.translate_grad, H10Function.toOpenCubeSet_toH1Function_grad, add_sub_cancel_right]
    have hsrc := hw ψ
    change (∫ x in U, _) = ∫ x in U, _ at hsrc
    rw [congrArg volume.restrict (forcing_openCube_eq_translate z j),
      ← setIntegral_comp_addRight_translateSet,
      ← setIntegral_comp_addRight_translateSet] at hsrc
    simp only [hψ, Pi.neg_apply] at hsrc
    rw [H10Function.toCubeSet_toH1Function_grad, hgrad,
      setIntegral_cubeSet_eq_setIntegral_openCubeSet, setIntegral_cubeSet_eq_setIntegral_openCubeSet]
    refine (setIntegral_congr_fun (measurableSet_openCubeSet Q) ?_).trans hsrc
    intro x hx
    dsimp only
    rw [show b x = a (x + z) from ite_eq_left hx]
  obtain ⟨he, hv⟩ := h Q b (fun x => -F (x + z)) w.toCubeSet lam Lam hb hweak hF
  rw [forcing_lambdaSq_finite_eq_of_ae hbc, H10Function.toCubeSet_toH1Function_grad,
    ← forcing_origin_average, hgrad] at he
  rw [forcing_lambdaSq_finite_eq_of_ae hbc, H10Function.toCubeSet_toH1Function_toFun] at hv
  constructor
  · rw [congrArg (fun V => volumeAverage V (coefficientEnergyDensity a v.toH1Function.grad))
          (forcing_openCube_eq_translate z j),
      Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]
    refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) he
    unfold volumeAverage coefficientEnergyDensity
    congr 1
    apply setIntegral_congr_fun (measurableSet_openCubeSet Q)
    intro x hx
    dsimp only
    rw [show b x = a (x + z) from ite_eq_left hx]
  · have hn := Book.Ch03.normalizedL2SqOnSet_openCubeSet_eq_cubeLpNorm_two_sq
        Q w.toH1Function.toFun w.toH1Function.memL2_normalizedCubeMeasure
    change volumeAverage (openCubeSet Q) (fun x => w.toH1Function.toFun x ^ 2) = _ at hn
    rw [hval] at hn
    rw [normalizedL2On,
      congrArg (fun V => volumeAverage V (fun x => v.toH1Function.toFun x ^ 2))
        (forcing_openCube_eq_translate z j),
      Book.Ch01.volumeAverage_translateSet_eq_comp_addRight, hn,
      Real.sqrt_sq (cubeLpNorm_nonneg _ _ _)]
    have hwgt : cubeBesovScaleWeight 1 Q = (3 : ℝ) ^ (-j) := by
      change cubeBesovScaleWeight 1 (originCube d j) = _
      rw [cubeBesovScaleWeight, cubeScaleFactor_originCube, Real.rpow_neg (by positivity),
        Real.rpow_one, zpow_neg]
    rw [hwgt, hval] at hv
    exact hv

end SpontaneousStochasticity.FractionalForcing
