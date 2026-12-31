module

public import AZCondensed.Maximal.FunctionB.AffineMeasurable
public import AZCondensed.Maximal.FunctionB.ForcedMoments
public import AZCondensed.Maximal.FunctionB.AffineChain
public import Algsuperdiff.Section4.Support.AffineExcess
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.BoundsEaL.MinkowskiLp
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm

/-! # The oscillation defect for random affine data. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open AZCondensed.Maximal
open scoped ENNReal

namespace AZCondensed

private def affineChainCentre {d : ℕ} (z x : Vec d) (m i : ℤ) : Vec d :=
  if i = m then z else x

private theorem affineChainCentre_valid {d : ℕ} {z x : Vec d} {m i : ℤ}
    (hx : x ∈ cube z (m - 2)) (hi : i ≤ m) :
    affineChainCentre z x m i ∈ cube z (m - 2) ∧ i < m ∨
      affineChainCentre z x m i = z ∧ i = m := by
  rcases hi.lt_or_eq with h | rfl
  · exact Or.inl ⟨by simpa only [affineChainCentre, ite_eq_right h.ne] using hx, h⟩
  · exact Or.inr ⟨ite_eq_left rfl, rfl⟩

private def affineChainRestrict {d : ℕ} {z x : Vec d} {m : ℤ}
    (hx : x ∈ cube z (m - 2)) (u : H1Function (cube z m)) (i : ℤ) (hi : i ≤ m) :
    H1Function (cube (affineChainCentre z x m i) i) :=
  u.restrict (Model.cube_isDomain (affineChainCentre z x m i) i).1
    (local_cube_subset_of_centre (affineChainCentre_valid hx hi))

private noncomputable def affineChainResidualAt {d : ℕ} [NeZero d] {z x : Vec d} {m : ℤ}
    (hx : x ∈ cube z (m - 2)) (u : H1Function (cube z m)) (i : ℤ) (hi : i ≤ m) : ℝ :=
  localHarmonicResidual (affineChainCentre z x m i) i (affineChainRestrict hx u i hi)

private noncomputable def affineChainResidual {d : ℕ} [NeZero d] {z x : Vec d} {m : ℤ}
    (hx : x ∈ cube z (m - 2)) (u : H1Function (cube z m)) (i : ℤ) : ℝ :=
  affineChainResidualAt hx u (min i m) (min_le_right ..)

private theorem affineChain_min_eq {m i : ℤ} (hi : i ≤ m) :
    (⟨min i m, min_le_right ..⟩ : {k : ℤ // k ≤ m}) = ⟨i, hi⟩ := Subtype.ext (min_eq_left hi)

private theorem affineChainResidual_eq {d : ℕ} [NeZero d] {z x : Vec d} {m : ℤ}
    (hx : x ∈ cube z (m - 2)) (u : H1Function (cube z m)) (i : ℤ) (hi : i ≤ m) :
    affineChainResidual hx u i = affineChainResidualAt hx u i hi :=
  congrArg (fun k : {k : ℤ // k ≤ m} ↦ affineChainResidualAt hx u k.1 k.2) (affineChain_min_eq hi)

private theorem affineChainResidual_aemeasurable {d : ℕ} [NeZero d] (M : ABKModel d)
    {z x : Vec d} {m : ℤ} (hx : x ∈ cube z (m - 2)) (i : ℤ)
    (η : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → Vec d)
    (hη : AEMeasurable η M.P.toMeasure.completion) :
    AEMeasurable (fun ω : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure ↦
      ENNReal.ofReal (affineChainResidual hx (harmonicCubeSobolev M z m ω (η ω)) i))
      M.P.toMeasure.completion := by
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let μ := M.P.toMeasure.completion
  let l := min i m
  let y := affineChainCentre z x m l
  let v (ω : Ω) := affineChainRestrict hx (harmonicCubeSobolev M z m ω (η ω)) l (min_le_right ..)
  have hV : AEStronglyMeasurable (fun ω : Ω ↦ (v ω).gradToHilbertVectorL2) μ :=
    (affine_cube_quantities_aemeasurable M z m (cube y l) (Model.cube_isDomain y l).1
      (local_cube_subset_of_centre (affineChainCentre_valid hx (min_le_right ..))) l η hη).2.2.1
  have hn := ((harmonicCorrectionL2 y l).continuous.comp_aestronglyMeasurable hV).norm.aemeasurable
  have hh := (hn.const_mul ((3 : ℝ) ^ (-l))).div_const (Real.sqrt (volume (cube y l)).toReal)
  refine hh.ennreal_ofReal.congr ?_
  exact Filter.Eventually.of_forall fun ω ↦ congrArg ENNReal.ofReal
    (localHarmonicResidual_eq_norm_correction y l (v ω)).symm

private noncomputable def affineChainComparison {d : ℕ} [NeZero d] {z x : Vec d} {m : ℤ}
    (hx : x ∈ cube z (m - 2)) (u : H1Function (cube z m)) (ξ : Vec d) (i : ℤ) (y : Vec d) : ℝ :=
  if hi : i ≤ m then
    localHarmonicReplacement (affineChainCentre z x m i) i (affineChainRestrict hx u i hi) y -
      vecDot ξ y
  else
    localHarmonicReplacement z m u y - vecDot ξ y

private theorem affineChainComparison_eq {d : ℕ} [NeZero d] {z x : Vec d} {m : ℤ}
    (hx : x ∈ cube z (m - 2)) (u : H1Function (cube z m)) (ξ : Vec d) (i : ℤ) (hi : i ≤ m) :
    affineChainComparison hx u ξ i = fun y ↦
      localHarmonicReplacement (affineChainCentre z x m i) i (affineChainRestrict hx u i hi) y -
        vecDot ξ y := by
  funext y
  rw [affineChainComparison, dite_eq_left hi]

private theorem affineChainComparison_residual {d : ℕ} [NeZero d] {z x : Vec d} {m : ℤ}
    (hx : x ∈ cube z (m - 2)) (u : H1Function (cube z m)) (ξ : Vec d) (i : ℤ) (hi : i ≤ m) :
    (3 : ℝ) ^ (-i) * normalizedL2On (cube (affineChainCentre z x m i) i)
      (fun y ↦ u y - vecDot ξ y - affineChainComparison hx u ξ i y) =
      affineChainResidual hx u i := by
  rw [affineChainResidual_eq hx u i hi, affineChainComparison_eq hx u ξ i hi]
  let w := localHarmonicReplacement (affineChainCentre z x m i) i (affineChainRestrict hx u i hi)
  have he (a b c : ℝ) : a - b - (c - b) = a - c := by ring
  exact congrArg (fun g : Vec d → ℝ ↦
    (3 : ℝ) ^ (-i) * normalizedL2On (cube (affineChainCentre z x m i) i) g)
      (funext fun y ↦ he (u y) (vecDot ξ y) (w y))

private theorem affineChainResidual_top {d : ℕ} [NeZero d] {z x : Vec d} {m : ℤ}
    (hx : x ∈ cube z (m - 2)) (u : H1Function (cube z m)) :
      affineChainResidual hx u m = localHarmonicResidual z m u := by
  have H (y : Vec d) (hy : y = z) (hsub : cube y m ⊆ cube z m) :
      localHarmonicResidual y m (u.restrict (Model.cube_isDomain y m).1 hsub) =
        localHarmonicResidual z m u := by
    subst y
    have hself : u.restrict (Model.cube_isDomain z m).1 hsub = u := by cases u; rfl
    exact congrArg (localHarmonicResidual z m) hself
  rw [affineChainResidual_eq hx u m le_rfl]
  exact H (affineChainCentre z x m m) (ite_eq_left rfl)
    (local_cube_subset_of_centre (affineChainCentre_valid hx le_rfl))

section
variable (d : ℕ) (hd : 2 ≤ d)
variable
    (e_local_split_chain : letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b : ℤ), a ≤ b → ∀ z : ℤ → Vec d,
    (∀ j ∈ Finset.Ioc a b, cube (z (j - 1)) (j - 1) ⊆ cube (z j) j) →
    (∀ j ∈ Finset.Ioc a b, ∀ x ∈ cube (z (j - 1)) (j - 1),
      ∀ y ∈ frontier (cube (z j) j), (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ (u : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemL2On (cube (z b) b) u →
    (∀ j ∈ Finset.Ioc a b, MemL2On (cube (z j) j) (v j) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (cube (z j) j) (v j)) →
    let r := fun j ↦ (3 : ℝ) ^ (-j) * normalizedL2On (cube (z j) j) (fun x ↦ u x - v j x)
    oscillationScaled a (cube (z a) a) u ≤
      C * oscillationScaled b (cube (z b) b) u + C * ∑ j ∈ Finset.Ioc a b, r j ∧
    affineExcessScaled a (cube (z a) a) u ≤
      C * (3 : ℝ) ^ (-(b - a)) * affineExcessScaled b (cube (z b) b) u +
        C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j - a)) * r j)

include e_local_split_chain in
private theorem affine_cube_chain_pointwise :
    letI : NeZero d := ⟨by omega⟩
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (M : ABKModel d) (z x : Vec d) (m j : ℤ),
    0 ≤ m - j → ∀ hx : x ∈ cube z (m - 2), affineChainCentre z x m j = x →
    ∀ (ω : ℤ → ShellField d) (ξ : Vec d),
    let U := harmonicCubeSobolev M z m ω ξ
    let r := affineChainResidual hx U
    oscillationScaled j (cube x j) (fun y ↦ U y - vecDot ξ y) ≤
      L * (r m + ∑ i ∈ Finset.Ioc j m, r i) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨H, hH, hc⟩ := e_local_split_chain
  refine ⟨max 1 H, le_max_left .., ?_⟩
  intro M z x m j hj hx hzj ω ξ U r
  let Z := affineChainCentre z x m
  let v := affineChainComparison hx U ξ
  let f (y : Vec d) := U y - vecDot ξ y
  have hzm : Z m = z := ite_eq_left rfl
  have hf : MemL2On (cube (Z m) m) f := by
    rw [hzm]
    exact U.memL2.sub (vecDot_memLp_cube ξ z m)
  have hv (i : ℤ) (hi : i ∈ Finset.Ioc j m) : MemL2On (cube (Z i) i) (v i) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (cube (Z i) i) (v i) := by
    have him := (Finset.mem_Ioc.1 hi).2
    change MemL2On _ (affineChainComparison hx U ξ i) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn _ (affineChainComparison hx U ξ i)
    rw [affineChainComparison_eq hx U ξ i him]
    exact localHarmonicReplacement_sub_affine (Z i) i (affineChainRestrict hx U i him) ξ
  have hh := (hc j m (by omega) Z (fun i hi ↦ (local_affine_chain_geometry hx
    (Finset.mem_Ioc.1 hi).2).1) (fun i hi ↦ (local_affine_chain_geometry hx
      (Finset.mem_Ioc.1 hi).2).2) f v hf hv).1
  have hsum : (∑ i ∈ Finset.Ioc j m, (3 : ℝ) ^ (-i) * normalizedL2On (cube (Z i) i)
      (fun y ↦ f y - v i y)) = ∑ i ∈ Finset.Ioc j m, r i :=
    Finset.sum_congr rfl fun i hi ↦ affineChainComparison_residual hx U ξ i (Finset.mem_Ioc.1 hi).2
  have htop : oscillationScaled m (cube z m) f ≤ r m :=
    (affine_cube_oscillation_le_top_residual M z m ω ξ).trans_eq (affineChainResidual_top hx U).symm
  change _ ≤ H * _ + H * ∑ i ∈ Finset.Ioc j m, _ at hh
  change Z j = x at hzj
  rw [hsum, hzj, hzm, ← mul_add] at hh
  have hr₀ (i : ℤ) : 0 ≤ r i := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  exact (hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left htop _) hH.le)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..)
      (add_nonneg (hr₀ m) (Finset.sum_nonneg fun i _ ↦ hr₀ i)))

end

/-- Equation (7.5). The oscillation from affine data is bounded by the sum of harmonic residuals. -/
theorem affine_solution_oscillation_defect_le_of_inputs
    (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_local_split_chain : letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b : ℤ), a ≤ b → ∀ z : ℤ → Vec d,
    (∀ j ∈ Finset.Ioc a b, cube (z (j - 1)) (j - 1) ⊆ cube (z j) j) →
    (∀ j ∈ Finset.Ioc a b, ∀ x ∈ cube (z (j - 1)) (j - 1),
      ∀ y ∈ frontier (cube (z j) j), (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ (u : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemL2On (cube (z b) b) u →
    (∀ j ∈ Finset.Ioc a b, MemL2On (cube (z j) j) (v j) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (cube (z j) j) (v j)) →
    let r := fun j ↦ (3 : ℝ) ^ (-j) * normalizedL2On (cube (z j) j) (fun x ↦ u x - v j x)
    oscillationScaled a (cube (z a) a) u ≤
      C * oscillationScaled b (cube (z b) b) u + C * ∑ j ∈ Finset.Ioc a b, r j ∧
    affineExcessScaled a (cube (z a) a) u ≤
      C * (3 : ℝ) ^ (-(b - a)) * affineExcessScaled b (cube (z b) b) u +
        C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j - a)) * r j)

    (e_local_energy_osc : letI : NeZero d := ⟨by omega⟩
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ K C γ₀ : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ hx : x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀,
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let μ := M.P.toMeasure.completion
    ∀ (η : Ω → Vec d), AEMeasurable η μ →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    let u := fun ω ↦ harmonicCubeSobolev M z₀ m₀ ω (η ω)
    let v := fun ω ↦ (u ω).restrict (Model.cube_isDomain x j).1 (local_cube_subset_of_centre hx)
    let G := fun ω ↦ ENNReal.ofReal
      (Real.sqrt (M.nu / sigmaBar M j) * vectorNormalizedL2On (cube x j) (u ω).grad)
    let R := fun ω ↦ ENNReal.ofReal (localHarmonicResidual x j (v ω))
    lintegralRootMoment μ q G + lintegralRootMoment μ q R / ENNReal.ofReal (Real.sqrt (q * γ)) ≤
      ENNReal.ofReal K * lintegralRootMoment μ (4 * q / 3) G ∧
    ENNReal.ofReal K * lintegralRootMoment μ (4 * q / 3) G ≤
      ENNReal.ofReal C * lintegralRootMoment μ (2 * q) (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω)))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      AEMeasurable (fun ω ↦ Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
        (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
          (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * (1 + ((m₀ - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) *
        (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω)) ^ (2 * q)
          ∂M.P.toMeasure) ^ (1 / (2 * q)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨L, hL, Hpoint⟩ := affine_cube_chain_pointwise d hd e_local_split_chain
  obtain ⟨C₀, hC₀, HE⟩ := e_local_energy_osc
  refine ⟨C₀, hC₀, ?_⟩
  intro A hA
  obtain ⟨_K, C, γ₀, _hK, hC, hγ₀, hγC₀, HE⟩ := HE A hA
  refine ⟨L * C, γ₀, one_le_mul_of_one_le_of_one_le hL hC, hγ₀, hγC₀, ?_⟩
  intro γ hγ hsmall p hp hpr M hM hR z x m j hj hgap hx η hη q hq hqA
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let μ := M.P.toMeasure.completion
  let idΩ : Ω → (ℤ → ShellField d) := id
  have hmp : MeasurePreserving idΩ μ M.P.toMeasure := by
    have hm : Measurable idΩ := fun _ h ↦ h.nullMeasurableSet
    refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hm hs]
    rfl
  let η' : Ω → Vec d := η
  have hη' : AEMeasurable η' μ := hη.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  let Z := affineChainCentre z x m
  have hx' : x ∈ cube z (m - 2) := by
    rcases hx with ⟨h, _⟩ | ⟨he, _⟩
    · exact h
    · rw [he]
      change z ∈ cubeSetAt z (m - 2)
      rw [mem_cubeSetAt_iff_norm_sub_lt, sub_self, norm_zero]
      positivity
  have hzj : Z j = x := by
    rcases hx with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact ite_eq_right h.ne
    · exact ite_eq_left rfl
  let U := fun ω : Ω ↦ harmonicCubeSobolev M z m ω (η' ω)
  let r (i : ℤ) (ω : Ω) := affineChainResidual hx' (U ω) i
  let R (i : ℤ) (ω : Ω) := ENNReal.ofReal (r i ω)
  let f (ω : Ω) (y : Vec d) := U ω y - vecDot (η' ω) y
  let ov (ω : Ω) := oscillationScaled j (cube x j) (f ω)
  have hov : AEMeasurable ov μ :=
    (affine_cube_quantities_aemeasurable M z m (cube x j) (Model.cube_isDomain x j).1
      (local_cube_subset_of_centre hx) j η' hη').2.2.2
  have hov' : AEMeasurable (fun ω : ℤ → ShellField d ↦ ov ω) M.P.toMeasure := by
    have H₀ : NullMeasurable (fun ω : ℤ → ShellField d ↦ ov ω) M.P.toMeasure :=
      fun s hs ↦ hov.nullMeasurable.measurable_of_complete hs
    exact H₀.aemeasurable
  refine ⟨hov', ?_⟩
  have hRmeas (i : ℤ) : AEMeasurable (R i) μ := affineChainResidual_aemeasurable M hx' i η' hη'
  have hr₀ (i : ℤ) (ω : Ω) : 0 ≤ r i ω :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  let I := Finset.Ioc j m
  have hcardNat : I.card = (m - j).toNat := Int.card_Ioc j m
  have hpoint (ω : Ω) : ENNReal.ofReal (ov ω) ≤ ENNReal.ofReal L *
      (R m ω + ∑ i ∈ I, R i ω) := by
    have hreal := Hpoint M z x m j hj hx' hzj ω (η' ω)
    have hh := ENNReal.ofReal_le_ofReal hreal
    rwa [ENNReal.ofReal_mul (zero_le_one.trans hL), ENNReal.ofReal_add (hr₀ m ω)
      (Finset.sum_nonneg fun i _ ↦ hr₀ i ω), ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hr₀ i ω)] at hh
  let T := lintegralRootMoment μ (2 * q) (fun ω : Ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η' ω)))
  let B := ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt (q * γ)) * T
  have hmom (i : ℤ) (hji : j ≤ i) (him : i ≤ m) : lintegralRootMoment μ q (R i) ≤ B := by
    have hdi : ((m - i : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) := by
      have h : ((m - i : ℤ) : ℝ) ≤ ((m - j : ℤ) : ℝ) := by exact_mod_cast (show m - i ≤ m - j by omega)
      exact h.trans hgap
    obtain ⟨h₁, h₂⟩ := HE γ hγ hsmall p hp hpr M hM hR z (Z i) m i (by omega) hdi
      (affineChainCentre_valid hx' him) η' hη' q hq hqA
    have hdiv : lintegralRootMoment μ q (R i) / ENNReal.ofReal (Real.sqrt (q * γ)) ≤ ENNReal.ofReal C * T := by
      have hh (g r : ℝ≥0∞) : r ≤ g + r := le_add_of_nonneg_left zero_le
      have H := (hh _ _).trans (h₁.trans h₂)
      have hReq : R i = fun ω : Ω ↦ ENNReal.ofReal (affineChainResidualAt hx' (U ω) i him) :=
        funext fun ω ↦ congrArg ENNReal.ofReal (affineChainResidual_eq hx' (U ω) i him)
      rw [hReq]
      exact H
    have hf : ENNReal.ofReal (Real.sqrt (q * γ)) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero]
      exact not_le.mpr (Real.sqrt_pos.2 (by positivity))
    have hh := (ENNReal.div_le_iff_le_mul (.inl hf) (.inl ENNReal.ofReal_ne_top)).1 hdiv
    exact hh.trans_eq (by unfold B; ring)
  have hsumMeas : AEMeasurable (fun ω : Ω ↦ ∑ i ∈ I, R i ω) μ :=
    Finset.aemeasurable_fun_sum I fun i _ ↦ hRmeas i
  have hsum := Algsuperdiff.Section4.Provider.BoundsEaL.lintegral_rpow_finsetSum_le
    hq R hRmeas I
  have hbound : lintegralRootMoment μ q (fun ω : Ω ↦ ENNReal.ofReal (ov ω)) ≤ ENNReal.ofReal L *
      (B + (I.card : ℝ≥0∞) * B) := by
    have h₁ := lintegralRootMoment_mono (μ := μ) (r := q) (zero_le_one.trans hq)
      (Filter.Eventually.of_forall hpoint)
    refine h₁.trans ?_
    rw [lintegralRootMoment_scale (f := fun ω : Ω ↦ R m ω + ∑ i ∈ I, R i ω)
      ((hRmeas m).add hsumMeas) _ (by positivity)]
    apply mul_le_mul' le_rfl
    refine (ENNReal.lintegral_Lp_add_le (hRmeas m) hsumMeas hq).trans ?_
    apply add_le_add (hmom m (by omega) le_rfl)
    exact hsum.trans ((Finset.sum_le_sum fun i hi ↦
      hmom i (Finset.mem_Ioc.1 hi).1.le (Finset.mem_Ioc.1 hi).2).trans_eq (by simp [hcardNat]))
  have hcard : (I.card : ℝ) = ((m - j : ℤ) : ℝ) := by
    rw [hcardNat]
    exact_mod_cast (Int.toNat_of_nonneg hj)
  have hT := (lintegralRootMoment_completion M.P.toMeasure
    (((Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm (d := d)).measurable.comp_aemeasurable hη).ennreal_ofReal)
    (2 * q)).2
  have hbase : lintegralRootMoment M.P.toMeasure q
      (fun ω : ℤ → ShellField d ↦ ENNReal.ofReal (ov ω)) ≤ lintegralRootMoment μ q
        (fun ω : Ω ↦ ENNReal.ofReal (ov ω)) := by
    apply ENNReal.rpow_le_rpow _ (by positivity)
    have hh := lintegral_map_le (μ := μ) (fun ω : ℤ → ShellField d ↦ ENNReal.ofReal (ov ω) ^ q)
      hmp.measurable.aemeasurable
    rwa [hmp.map_eq] at hh
  refine hbase.trans (hbound.trans_eq ?_)
  change _ = _ * lintegralRootMoment M.P.toMeasure (2 * q)
    (fun ω : ℤ → ShellField d ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω)))
  have hc : (1 : ℝ≥0∞) + I.card = ENNReal.ofReal (1 + ((m - j : ℤ) : ℝ)) := by
    rw [← ENNReal.ofReal_natCast, hcard, ENNReal.ofReal_add zero_le_one (by exact_mod_cast hj),
      ENNReal.ofReal_one]
  rw [← one_add_mul, hc]
  dsimp only [B]
  rw [show T = _ from hT,
    ENNReal.ofReal_mul (by positivity : 0 ≤ L * C * (1 + ((m - j : ℤ) : ℝ))),
    ENNReal.ofReal_mul (by positivity : 0 ≤ L * C),
    ENNReal.ofReal_mul (by positivity : 0 ≤ L)]
  simp only [Function.comp_apply]
  ring

end AZCondensed
