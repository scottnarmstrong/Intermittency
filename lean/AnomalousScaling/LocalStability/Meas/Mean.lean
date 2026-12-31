module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockFresh
public import AnomalousScaling.Frozen.Defs.condSlope
public import AnomalousScaling.Frozen.Defs.farSigma
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.LocalStability.Defs.Slope
public import AnomalousScaling.LocalStability.Defs.Weight
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.eq_coarseSlope_iff
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.Block.Block.Factors
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.LocalStability.Meas.CondExp
import AnomalousScaling.LocalStability.Meas.Field
import AnomalousScaling.LocalStability.Meas.Moments
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.Defs.Expansion

/-!
# The modified mean

AZ Lemma `l.loc.meas`, `sections/12-local-stability.tex:55-69`, and the statement of
`(e.loc.goal)`, `:72`. With `𝒜 = 𝒢_i ∨ 𝓕_{(L',m]}`:

* `measurable_patch_of_pair`: the modified fields (jointly in the point and the sample), the
  solutions `ũ[ξ]`, `ṽ[ξ]` and the slope `Σ̃_i` are `𝒜`-measurable;
* `loc_meas`: `Σ_i`, `Σ̃_i` and `X̃_i` are integrable, `X̃_i` has a `𝒢_i`-measurable version
  and `X_i - X̃_i = E[Σ_i - Σ̃_i | 𝓕_{≤L'}]`.

The comparators `σ̄_l` are an argument with the two bounds of `AnomalousScaling.LocalStability.modifiedSlope`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ} [NeZero d] {n L' L m : ℤ} {σbar : ℤ → ℝ}

/-- **`(e.loc.goal)`** (`12:72`), the target of the section:
`E[(1 + w) |ζ·(Σ_i - Σ̃_i)ξ|] ≤ C p γ` for all unit vectors `ζ`, `ξ`. -/
@[expose] def LocGoal (M : ABKModel d) (e e' : Vec d) (p C : ℝ)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (hlo : ∃ c > 0, ∀ l, c ≤ σbar l) (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B)
    (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
    (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m) : Prop :=
  ∀ ζ ξ : Vec d, Book.Ch02.vecNorm ζ = 1 → Book.Ch02.vecNorm ξ = 1 →
    ∫⁻ ω, (1 + locWeight M n e e' p hs.1 i.1.2 ω) * ENNReal.ofReal
        |vecDot ζ (matVecMul (coarseSlope M hs i ω -
          modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω) ξ)|
      ∂M.P.toMeasure.completion ≤ ENNReal.ofReal (C * p * M.gamma)

/-- The fresh matrix `T_z` is `𝓕_{(L,m]}`-measurable. -/
private theorem locMeas_measurable_blockFresh (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (a c : Fin d) :
    Measurable[sigmaIoc M L m] fun ω ↦ blockFresh M hs i ω a c := by
  have hD : MeasurableSet (cube (latticePt n i.1.1) (L - 2)) ∧
      cube (latticePt n i.1.1) (L - 2) ⊆ cube (latticePt n 0) m ∧
      0 < volume (cube (latticePt n i.1.1) (L - 2)) :=
    subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1)
  have h : Measurable[sigmaIoc M L m] (blockFresh M hs i) := by
    have h := (Fresh.freshMatrix_measurable_and_map_neg M (latticePt n 0) m (m - L).toNat _ hD).1
    rwa [show m - ((m - L).toNat : ℤ) = L by omega] at h
  exact (measurable_pi_apply c).comp ((measurable_pi_apply a).comp h)

omit [NeZero d] in
private theorem locMeas_sigmaIoc_le (M : ABKModel d) {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    sigmaIoc M a b ≤ sigmaIoc M a' b' :=
  Block.blk_shellSigma_mono M (Set.Ioc_subset_Ioc ha hb)

/-- **`l.loc.meas`, first assertion** (`12:56`): the fields `ã_L`, `ã_m` (jointly in `(x, ω)`),
the solutions `ũ[ξ] - ℓ_ξ`, `ṽ[ξ] - ℓ_{(I+T_z)ξ}` and the slope `Σ̃_i` are measurable for
`𝒢_i ∨ 𝓕_{(L',m]}`. -/
theorem measurable_patch_of_pair (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (hlo : ∃ c > 0, ∀ l, c ≤ σbar l)
    (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B)
    (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
    (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m) :
    let 𝒜 := farSigma M i ⊔ sigmaIoc M L' m
    let W' := cube (latticePt n i.1.2) L'
    (∀ a c, @Measurable (Vec d × (ℤ → ShellField d)) ℝ
      ((inferInstance : MeasurableSpace (Vec d)).prod 𝒜) _
      (fun q ↦ patchCoeff M.nu σbar W' L' L q.2 q.1 a c)) ∧
    (∀ a c, @Measurable (Vec d × (ℤ → ShellField d)) ℝ
      ((inferInstance : MeasurableSpace (Vec d)).prod 𝒜) _
      (fun q ↦ patchCoeffFine M.nu σbar W' L' L m q.2 q.1 a c)) ∧
    (∀ ξ : Vec d, StronglyMeasurable[𝒜] fun ω ↦
      solutionZeroTrace (cube (0 : Vec d) m) (cube_isDomain 0 m)
        (patchCoeffFine M.nu σbar W' L' L m ω)
        (isUniformlyElliptic_patchCoeffFine M.nu_pos hlo hhi (cube_isDomain 0 m).2.1) ξ 0) ∧
    (∀ ξ : Vec d, StronglyMeasurable[𝒜] fun ω ↦
      solutionZeroTrace (cube (latticePt n i.1.1) L) (cube_isDomain _ L)
        (patchCoeff M.nu σbar W' L' L ω)
        (isUniformlyElliptic_patchCoeff M.nu_pos hlo hhi (cube_isDomain _ L).2.1)
        (matVecMul (1 + blockFresh M hs i ω) ξ) 0) ∧
    Measurable[𝒜] fun ω ↦ modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω := by
  intro 𝒜 W'
  have hgood : MeasurableSet[𝒜] {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω} := by
    refine (le_sup_left : farSigma M i ≤ 𝒜) _ (MeasurableSet.of_compl
      (le_sup_right (α := MeasurableSpace (ℤ → ShellField d)) _
        (MeasurableSpace.measurableSet_generateFrom ?_)))
    exact ae_iff.1 (Cutoff.ae_lowerTailGood M)
  have hfar : ∀ k ≤ L', ∀ x : Vec d, WithLp.toLp 2 x ∉ nearNeighbourhood W' L' →
      ∀ a c, Measurable[𝒜] fun ω : ℤ → ShellField d ↦ ω k x a c := by
    intro k hk x hx a c
    have hxS : x ∈ {x : Vec d | ∀ y ∈ W',
        2 * Real.sqrt d * (3 : ℝ) ^ L' ≤ Book.Ch02.vecNorm (x - y)} := by
      intro y hy
      refine not_lt.1 fun h ↦ hx (Metric.mem_thickening_iff.2 ⟨_, ⟨y, hy, rfl⟩, ?_⟩)
      rwa [dist_eq_norm]
    have h : Measurable[farSigma M i] fun ω : ℤ → ShellField d ↦ ω k x := by
      refine Measurable.of_comap_le (le_trans ?_ le_sup_left)
      exact le_iSup₂_of_le k hk (le_iSup₂_of_le x hxS le_rfl)
    exact (measurable_pi_apply c).comp ((measurable_pi_apply a).comp
      (h.mono le_sup_left le_rfl))
  have hfresh : ∀ k, L' < k → k ≤ m → ∀ (x : Vec d) (a c : Fin d),
      Measurable[𝒜] fun ω : ℤ → ShellField d ↦ ω k x a c := by
    intro k hk hkm x a c
    have h : Measurable[sigmaIoc M L' m] fun ω : ℤ → ShellField d ↦ ω k :=
      Block.blk_measurable_shell M (S := Set.Ioc L' m) ⟨hk, hkm⟩
    exact (measurable_pi_apply c).comp ((measurable_pi_apply a).comp
      ((ShellField.measurable_eval x).comp (h.mono le_sup_right le_rfl)))
  let : MeasurableSpace (ℤ → ShellField d) := 𝒜
  have hF := fun a c ↦ measurable_patchCoeff_prod (mΩ := 𝒜) M.nu σbar W' hs.2.1 hs.2.2 hgood
    hfar hfresh a c
  have hT : ∀ a c, Measurable fun ω ↦ blockFresh M hs i ω a c := fun a c ↦
    (locMeas_measurable_blockFresh M hs i a c).mono
      ((locMeas_sigmaIoc_le M hs.2.1 le_rfl).trans le_sup_right) le_rfl
  have hslope (ξ : Vec d) : Measurable fun ω ↦ matVecMul (1 + blockFresh M hs i ω) ξ :=
    Measurable.of_eval fun k ↦ Finset.measurable_sum _ fun l _ ↦
      ((measurable_const (a := (1 : Mat d) k l)).add (hT k l)).mul_const _
  refine ⟨fun a c ↦ (hF a c).1, fun a c ↦ (hF a c).2, fun ξ ↦ ?_, fun ξ ↦ ?_, ?_⟩
  · exact stronglyMeasurable_solutionZeroTrace_of_prod (cube_isDomain 0 m)
      (fun a c ↦ (hF a c).2) _ (ξ := fun _ ↦ ξ) measurable_const 0
  · exact stronglyMeasurable_solutionZeroTrace_of_prod (cube_isDomain _ L)
      (fun a c ↦ (hF a c).1) _ (hslope ξ) 0
  · exact Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦
      measurable_compareSlope_of_prod (cube_isDomain 0 m) (cube_isDomain _ L) h₁ h₂
        (fun a c ↦ (hF a c).2) (fun a c ↦ (hF a c).1) _ _ hT a c

/-- The coarse slope `Σ_i` is the comparison slope of `a_m` and `a_L`.

AZ Definition `d.remainders`(a) (`sections/03-renormalization.tex:199-203`): for every environment
`ω`, the coarse slope `coarseSlope M hs i ω` of the pair `(Q_{L'}, Q_L)` inside `Q_m` equals
`compareSlope` of the three cubes `Q_m ⊇ Q_L ⊇ Q_{L'}` (with the inclusions `h₁`, `h₂`), the
uniformly elliptic fields `a_m ω`, `a_L ω`, and the fresh matrix `blockFresh M hs i ω`.

The identity holds pointwise, for every `ω : ℤ → ShellField d`, not only almost surely as in
`osaG_top_ae`. This pointwise form is what transfers the product-space measurability of
`compareSlope` (`measurable_compareSlope_of_prod`) to `ω ↦ coarseSlope M hs i ω`. -/
theorem locMeas_coarseSlope_eq (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
    (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) :
    coarseSlope M hs i ω = compareSlope (cube_isDomain 0 m) (cube_isDomain _ L)
      (cube_isDomain _ L') h₁ h₂
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
      (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
      (blockFresh M hs i ω) := by
  have h0 : latticePt n (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext k
    simp [latticePt]
  have key : ∀ (y : Vec d) (_ : y = 0) (h : cube (latticePt n i.1.1) L ⊆ cube y m),
      coarseSlope M hs i ω = compareSlope (cube_isDomain y m) (cube_isDomain _ L)
        (cube_isDomain _ L') h₁ h
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain y m).2.1)
        (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
        (blockFresh M hs i ω) →
      coarseSlope M hs i ω = compareSlope (cube_isDomain 0 m) (cube_isDomain _ L)
        (cube_isDomain _ L') h₁ h₂
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
        (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
        (blockFresh M hs i ω) := by
    rintro y rfl h e
    exact e
  refine key _ h0 (h0 ▸ h₂) ((eq_compareSlope_iff _ _ _ h₁ _ _ _ _ _).2 fun ξ ↦ ?_)
  rw [(eq_coarseSlope_iff M hs i ω _).1 rfl ξ]
  refine congrArg _ (Lp.ext ?_)
  exact (MemLp.coeFn_toLp _).trans (coeFn_compareDifference _ _ _ h₁ _ _ _ _ ξ).symm

/-- A comparison slope of jointly measurable fields bounded by `B + Λ` on the two cubes is
integrable under the completed law. -/
private theorem locMeas_integrable_compareSlope (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
    (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m) {lam B : ℝ} (hlam : 0 < lam)
    (hB : 0 ≤ B) {aU aW : (ℤ → ShellField d) → CoeffField d}
    (haU : ∀ ω, IsUniformlyElliptic (cube (0 : Vec d) m) (aU ω))
    (haW : ∀ ω, IsUniformlyElliptic (cube (latticePt n i.1.1) L) (aW ω))
    (hco : ∀ ω x (ζ : Vec d), lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (aU ω x) ζ) ∧
      lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (aW ω x) ζ))
    (hbd : ∀ ω, Cutoff.LowerTailGood ω → ∀ x ∈ openCubeSet (originCube d m), ∀ a c,
      |aU ω x a c| ≤ B + locMeasTail m ω ∧ |aW ω x a c| ≤ B + locMeasTail m ω)
    (hmeas : AEStronglyMeasurable[completedSigma M] (fun ω ↦
      compareSlope (cube_isDomain 0 m) (cube_isDomain _ L) (cube_isDomain _ L') h₁ h₂
        (haU ω) (haW ω) (blockFresh M hs i ω)) (completedLaw M)) :
    Integrable (fun ω ↦
      compareSlope (cube_isDomain 0 m) (cube_isDomain _ L) (cube_isDomain _ L') h₁ h₂
        (haU ω) (haW ω) (blockFresh M hs i ω)) M.P.toMeasure.completion := by
  have hC := fun a c ↦ exists_abs_compareSlope_le (cube_isDomain (0 : Vec d) m)
    (cube_isDomain (latticePt n i.1.1) L) h₁ h₂ hlam a c
  choose C hC0 hC using hC
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ a, ∑ c, C a c := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦ hC0 a c
  obtain ⟨g, hg⟩ : ∃ g : (ℤ → ShellField d) → ℝ, ∀ ω, g ω =
      K * ((1 + (B + locMeasTail m ω)) * (1 + ‖blockFresh M hs i ω‖)) := ⟨_, fun _ ↦ rfl⟩
  have hgi : Integrable g M.P.toMeasure := by
    have hX : MemLp (fun ω ↦ 1 + (B + locMeasTail (d := d) m ω)) 2 M.P.toMeasure :=
      (memLp_const (1 : ℝ)).add ((memLp_const B).add (memLp_two_locMeasTail M m))
    have hY : MemLp (fun ω ↦ 1 + ‖blockFresh M hs i ω‖) 2 M.P.toMeasure :=
      (memLp_const (1 : ℝ)).add (memLp_two_blockFresh M hM hs i)
    exact ((hX.integrable_mul hY).const_mul K).congr (ae_of_all _ fun ω ↦ (hg ω).symm)
  have hgc : Integrable g (completedLaw M) := by
    have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
      Measure.ext fun s hs ↦ by
        rw [trim_measurableSet_eq _ hs]
        rfl
    have hae : hgi.1.mk g =ᵐ[completedLaw M] g := by
      have h : M.P.toMeasure {ω | hgi.1.mk g ω ≠ g ω} = 0 := ae_iff.1 hgi.1.ae_eq_mk.symm
      exact ae_iff.2 h
    refine Integrable.congr (integrable_of_integrable_trim (pi_le_completedSigma M) ?_) hae
    rw [htrim]
    exact hgi.congr hgi.1.ae_eq_mk
  refine Integrable.mono' (μ := completedLaw M) hgc hmeas ?_
  have hgood : ∀ᵐ ω ∂completedLaw M, Cutoff.LowerTailGood ω := Cutoff.ae_lowerTailGood M
  filter_upwards [hgood] with ω hω
  have hX0 : 0 ≤ B + locMeasTail m ω := add_nonneg hB (locMeasTail_nonneg m ω)
  have hg0 : 0 ≤ (1 + (B + locMeasTail m ω)) * (1 + ‖blockFresh M hs i ω‖) :=
    mul_nonneg (add_nonneg zero_le_one hX0) (add_nonneg zero_le_one (norm_nonneg _))
  refine (Matrix.norm_le_iff (hg ω ▸ mul_nonneg hK0 hg0)).2 fun a c ↦ ?_
  have hQ : cube (0 : Vec d) m = openCubeSet (originCube d m) := by
    ext x
    simp [cube, Set.mem_vadd_set_iff_neg_vadd_mem]
  have hU : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), x ∈ openCubeSet (originCube d m) :=
    ae_restrict_of_forall_mem (cube_isDomain 0 m).1.measurableSet fun x hx ↦ hQ ▸ hx
  have hW : ∀ᵐ x ∂volume.restrict (cube (latticePt n i.1.1) L),
      x ∈ openCubeSet (originCube d m) :=
    ae_restrict_of_forall_mem (cube_isDomain _ L).1.measurableSet fun x hx ↦ hQ ▸ h₂ hx
  have h := hC a c (aU ω) (aW ω) (haU ω) (haW ω) (blockFresh M hs i ω) _ hX0
    (ae_of_all _ fun x ζ ↦ (hco ω x ζ).1) (ae_of_all _ fun x ζ ↦ (hco ω x ζ).2)
    (hU.mono fun x hx a c ↦ (hbd ω hω x hx a c).1)
    (hW.mono fun x hx a c ↦ (hbd ω hω x hx a c).2)
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  rw [hg, hK, mul_assoc]
  exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := fun c ↦ C a c)
    (fun c _ ↦ hC0 a c) (Finset.mem_univ c)).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ c, C a c)
      (fun a _ ↦ Finset.sum_nonneg fun c _ ↦ hC0 a c) (Finset.mem_univ a))) hg0

/-- **`l.loc.meas`** (`12:55-57`), integrability, the `𝒢_i`-measurable version of `X̃_i` and the
identity `X_i - X̃_i = E[Σ_i - Σ̃_i | 𝓕_{≤L'}]`. -/
theorem loc_meas (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (hlo : ∃ c > 0, ∀ l, c ≤ σbar l) (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B)
    (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
    (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m) :
    let Sig := fun ω ↦ modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω
    let Xt := modifiedMean M hlo hhi h₁ h₂ (blockFresh M hs i)
    Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
    Integrable Sig M.P.toMeasure.completion ∧
    Integrable Xt M.P.toMeasure.completion ∧
    (∃ X : (ℤ → ShellField d) → Mat d, Measurable[farSigma M i] X ∧
      Xt =ᵐ[M.P.toMeasure.completion] X) ∧
    (fun ω ↦ condSlope M hs i ω - Xt ω) =ᵐ[M.P.toMeasure.completion]
      condExp (sigmaLE M L' Set.univ) M.P.toMeasure.completion
        (fun ω ↦ coarseSlope M hs i ω - Sig ω) := by
  intro Sig Xt
  have hfarle : farSigma M i ≤ completedSigma M := sigmaLE_le_completedSigma M _ _
  have hIoc (a b : ℤ) : sigmaIoc M a b ≤ completedSigma M :=
    completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)
  have hSm : Measurable[farSigma M i ⊔ sigmaIoc M L' m] Sig :=
    (measurable_patch_of_pair M hs i hlo hhi h₁ h₂).2.2.2.2
  have hstrong {mΩ : MeasurableSpace (ℤ → ShellField d)} {f : (ℤ → ShellField d) → Mat d}
      (hf : Measurable[mΩ] f) : StronglyMeasurable[mΩ] f :=
    Measurable.stronglyMeasurable (β := Fin d → Fin d → ℝ) hf
  obtain ⟨c, hc, hlo'⟩ := id hlo
  obtain ⟨B, hhi'⟩ := id hhi
  have h0 : ∀ l, 0 ≤ σbar l := fun l ↦ hc.le.trans (hlo' l)
  have hB0 : 0 ≤ B := (h0 L').trans (hhi' L' (by omega))
  have hν := M.nu_pos
  -- `Σ̃_i` is integrable
  have hSi : Integrable Sig M.P.toMeasure.completion := by
    refine locMeas_integrable_compareSlope M hM hs i h₁ h₂ (lam := min c M.nu) (B := B + M.nu)
      (lt_min hc hν) (add_nonneg hB0 hν.le)
      (aU := fun ω ↦ patchCoeffFine M.nu σbar (cube (latticePt n i.1.2) L') L' L m ω)
      (aW := fun ω ↦ patchCoeff M.nu σbar (cube (latticePt n i.1.2) L') L' L ω)
      (fun ω ↦ isUniformlyElliptic_patchCoeffFine hν hlo hhi (cube_isDomain 0 m).2.1)
      (fun ω ↦ isUniformlyElliptic_patchCoeff hν hlo hhi (cube_isDomain _ L).2.1)
      (fun ω x ζ ↦ ?_) (fun ω hω x hx a b ↦ ?_)
      (hstrong (hSm.mono (sup_le hfarle (hIoc _ _)) le_rfl)).aestronglyMeasurable
    · classical
      have h : min c M.nu * vecNormSq ζ ≤ vecDot ζ (matVecMul
          (patchCoeff M.nu σbar (cube (latticePt n i.1.2) L') L' L ω x) ζ) := by
        rw [vecDot_patchCoeff]
        refine mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)
        split_ifs
        · refine (min_le_left _ _).trans ?_
          set t := localScale (cube (latticePt n i.1.2) L') L' x
          have hs0 : 0 ≤ t - ⌊t⌋ := sub_nonneg.2 (Int.floor_le _)
          have hs1 : t - ⌊t⌋ ≤ 1 := by linarith only [Int.lt_floor_add_one t]
          unfold interpDiffusivity
          nlinarith only [hs0, hs1, hlo' ⌊t⌋, hlo' (⌊t⌋ + 1)]
        · exact min_le_right _ _
      exact ⟨by rwa [vecDot_patchCoeffFine], h⟩
    · have h := abs_patchCoeff_le_tail (ν := M.nu) (W' := cube (latticePt n i.1.2) L') hν.le h0
        hhi' hs.2.1 hs.2.2 hω hx a b
      exact ⟨h.2, h.1⟩
  -- `Σ_i` is integrable
  have hSig : coarseSlope M hs i = fun ω ↦ compareSlope (cube_isDomain 0 m) (cube_isDomain _ L)
      (cube_isDomain _ L') h₁ h₂
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
      (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
      (blockFresh M hs i ω) := funext fun ω ↦ locMeas_coarseSlope_eq M hs i h₁ h₂ ω
  have hCm : Measurable[completedSigma M] (coarseSlope M hs i) := by
    rw [hSig]
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    have ha (l : ℤ) (a b : Fin d) : Measurable fun q : Vec d × (ℤ → ShellField d) ↦
        coeffField M.nu l q.2 q.1 a b :=
      measurable_coeffField_prod M.nu l a b fun x ↦
        ((measurable_apply_entry x a b).comp (measurable_coeffField M.nu l)).mono
          (pi_le_completedSigma M) le_rfl
    exact Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
      measurable_compareSlope_of_prod (cube_isDomain 0 m) (cube_isDomain _ L) h₁ h₂
        (ha m) (ha L) _ _
        (fun a b ↦ (locMeas_measurable_blockFresh M hs i a b).mono (hIoc _ _) le_rfl) a b
  have hCi : Integrable (coarseSlope M hs i) M.P.toMeasure.completion := by
    have hsm := (hstrong hCm).aestronglyMeasurable (μ := completedLaw M)
    rw [hSig] at hsm ⊢
    refine locMeas_integrable_compareSlope M hM hs i h₁ h₂ (lam := M.nu) (B := M.nu) hν hν.le
      _ _ (fun ω x ζ ↦ ?_) (fun ω hω x hx a b ↦ ?_) hsm
    · exact ⟨(vecDot_matVecMul_of_add_swap (coeffField_add_swap M.nu m ω x) ζ).ge,
        (vecDot_matVecMul_of_add_swap (coeffField_add_swap M.nu L ω x) ζ).ge⟩
    · exact ⟨abs_coeffField_le_tail hν.le hω le_rfl hx a b,
        abs_coeffField_le_tail hν.le hω hs.2.2 hx a b⟩
  refine ⟨hCi, hSi, integrable_condExp, ?_, ?_⟩
  · have hX : StronglyMeasurable[farSigma M i]
        (condExp (farSigma M i) M.P.toMeasure.completion Sig) := stronglyMeasurable_condExp
    refine ⟨condExp (farSigma M i) M.P.toMeasure.completion Sig, ?_, ?_⟩
    · have h (a b : Fin d) :=
        ((continuous_id.matrix_elem a b).comp_stronglyMeasurable hX).measurable
      let : MeasurableSpace (ℤ → ShellField d) := farSigma M i
      exact Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ h a b
    have hAB : farSigma M i ≤ sigmaLE M L' Set.univ :=
      sup_le_sup_right (iSup₂_mono fun _ _ ↦ biSup_mono fun _ _ ↦ Set.mem_univ _) _
    have hind : Indep (sigmaIoc M L' m) (sigmaLE M L' Set.univ) M.P.toMeasure :=
      indep_of_indep_of_le_right
        (Block.blk_indep_shellSigma M (S := Set.Ioc L' m) (T := Set.Iic L')
          (Set.Iic_disjoint_Ioc le_rfl).symm)
        (Block.blk_sigmaLE_le_shellSigma M L' Set.univ)
    exact condExp_ae_eq_condExp_of_indep_sup (mΩ := completedSigma M) (μ := completedLaw M)
      hAB (sigmaLE_le_completedSigma M _ _) (hIoc _ _)
      ((Indep_iff _ _ _).2 fun s t hs ht ↦ (Indep_iff _ _ _).1 hind s t hs ht)
      (hstrong hSm) hSi
  · exact (condExp_sub hCi hSi _).symm

end AnomalousScaling.LocalStability
