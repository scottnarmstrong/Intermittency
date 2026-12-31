module

public import AnomalousScaling.LocalStability.Defs.Choices
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.Weighted.Robust.Observable

/-!
# Translations of the weights at the root

AZ, Definition 14.1(a) and Lemma 14.8 (`sections/14-increments.tex:11,65-71`). The coarse slope is
bounded for a parent centred at the origin, while the windows of the chain have other parents, so
the source uses that the notion of a `C₁`-weight is stationary. Here this is the statement that the
bound at the root is stable under translations: if `w` has the bound `RootBound` at the window
`(I, 3^n (x + z), l)`, then `ω ↦ w(ω^{I, -3^n x})` has it at `(I, 3^n z, l)`, with the same
constant.

The families `𝒜^pl_V` and `𝒜^+_V` consist of triadic cubes of the lattice of `ℝ^d`, of scales up to
`l + 2`; so the translations are by elements of `3^{l+2} ℤ^d`, as are the centres of the parents.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.SecondOrder
open scoped ENNReal Pointwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem rigidPull_one_apply (y : Vec d) (f : CoeffField d) (z : Vec d) :
    rigidPull 1 y f z = f (z + y) := by
  have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  have h2 : matVecMul (1 : Mat d) (z + y) = z + y := Matrix.one_mulVec _
  rw [rigidPull, h1, h2, Matrix.one_mul, Matrix.mul_one]

private theorem coeffField_translate (ν : ℝ) (k : ℤ) (ω : ℤ → ShellField d) (y z : Vec d) :
    coeffField ν k ω (z + y) = coeffField ν k (envPull 1 y ω) z := by
  rw [← rigidPull_coeffField (one_mem _), rigidPull_one_apply]

private theorem add_mem_cube_iff (x y z : Vec d) (l : ℤ) :
    z + y ∈ cube (x + y) l ↔ z ∈ cube x l := by
  simp only [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [show -(x + y) + (z + y) = -x + z by abel]

private theorem volumeAverageMat_translate (x y : Vec d) (l : ℤ) (f : CoeffField d) :
    volumeAverageMat (rotCube 1 (x + y) l) f =
      volumeAverageMat (rotCube 1 x l) fun z ↦ f (z + y) := by
  have h1 (z : Vec d) : matVecMul (1 : Mat d) z = z := Matrix.one_mulVec _
  have hset : (fun z : Vec d ↦ matVecMul (1 : Mat d) (z + y)) ⁻¹' cube (x + y) l = cube x l :=
    Set.ext fun z ↦ by rw [Set.mem_preimage, h1, add_mem_cube_iff]
  rw [compare_rotCube_one, compare_rotCube_one]
  funext i j
  have h := volumeAverage_comp_rigid (one_mem _) y (cube (x + y) l) fun z ↦ f z i j
  rw [hset] at h
  simp only [h1] at h
  exact h.symm

private theorem coarseJ_translate (x y : Vec d) (l : ℤ) (a : CoeffField d) (σ : ℝ) :
    coarseJ (rotCube 1 (x + y) l) a σ = coarseJ (rotCube 1 x l) (fun z ↦ a (z + y)) σ := by
  have h := coarseJ_image_rigid (one_mem _) y (rotCube 1 x l) a σ
  rw [show rigidPull 1 y a = fun z ↦ a (z + y) from funext (rigidPull_one_apply y a)] at h
  rw [← h]
  have hc : (matVecMul (1 : Mat d) '' (y +ᵥ rotCube 1 x l)) = rotCube 1 (x + y) l := by
    rw [show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec, Set.image_id,
      compare_rotCube_one, compare_rotCube_one, cube, cube, vadd_vadd, add_comm]
  rw [hc]

/-- The unrotated window `V'` is the window `V` translated by `y ∈ 3^{l+2} ℤ^d`. -/
private structure IsTranslate (V V' : Window d) (y : Vec d) : Prop where
  rot : (V.rot : Mat d) = 1
  rot' : (V'.rot : Mat d) = 1
  scale : V'.scale = V.scale
  centre : V'.centre = V.centre + y
  lattice : ∃ w : Fin d → ℤ, y = (3 : ℝ) ^ (V.scale + 2) • fun i ↦ (w i : ℝ)

private theorem IsTranslate.symm {V V' : Window d} {y : Vec d} (h : IsTranslate V V' y) :
    IsTranslate V' V (-y) := by
  obtain ⟨w, hw⟩ := h.lattice
  refine ⟨h.rot', h.rot, h.scale.symm, by rw [h.centre, add_neg_cancel_right], -w, ?_⟩
  rw [h.scale, hw]
  funext i
  simp

/-- The translation in the lattice of a smaller scale. -/
private theorem IsTranslate.lattice_of_le {V V' : Window d} {y : Vec d} (h : IsTranslate V V' y)
    {k : ℤ} (hk : k ≤ V.scale + 2) :
    ∃ w : Fin d → ℤ, y = (3 : ℝ) ^ k • fun i ↦ (w i : ℝ) := by
  obtain ⟨w, hw⟩ := h.lattice
  refine ⟨fun i ↦ 3 ^ (V.scale + 2 - k).toNat * w i, hw.trans (funext fun i ↦ ?_)⟩
  have h3 : (3 : ℝ) ^ (V.scale + 2) = (3 : ℝ) ^ k * 3 ^ (V.scale + 2 - k).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ three_ne_zero]
    congr 1
    omega
  simp only [Pi.smul_apply, smul_eq_mul, h3]
  push_cast
  ring

private theorem smul_sub_lattice (k : ℤ) (z w : Fin d → ℤ) :
    ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) - (3 : ℝ) ^ k • (fun i ↦ (w i : ℝ)) =
      (3 : ℝ) ^ k • fun i ↦ ((z i - w i : ℤ) : ℝ) := by
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem IsTranslate.add_mem_nbhd {V V' : Window d} {y : Vec d} (h : IsTranslate V V' y)
    (a : ℝ) {z : Vec d} (hz : z ∈ V.nbhd a) : z + y ∈ V'.nbhd a := by
  obtain ⟨u, hu, hzu⟩ := hz
  refine ⟨u + y, ?_, by rwa [add_sub_add_right_eq_sub, h.scale]⟩
  rw [Window.carrier, h.rot, compare_rotCube_one] at hu
  rwa [Window.carrier, h.rot', compare_rotCube_one, h.scale, h.centre, add_mem_cube_iff]

private theorem IsTranslate.sub_mem_nbhd {V V' : Window d} {y : Vec d} (h : IsTranslate V V' y)
    (a : ℝ) {z : Vec d} (hz : z ∈ V'.nbhd a) : z - y ∈ V.nbhd a := by
  simpa only [sub_eq_add_neg] using h.symm.add_mem_nbhd a hz

private theorem cube_sub_subset {x x' y : Vec d} {l l' : ℤ} (h : cube x l ⊆ cube x' l') :
    cube (x - y) l ⊆ cube (x' - y) l' := fun z hz ↦ by
  rw [← add_mem_cube_iff _ y, sub_add_cancel] at hz ⊢
  exact h hz

private theorem IsTranslate.sub_mem_family {V V' : Window d} {y : Vec d} (h : IsTranslate V V' y)
    {F : Flavor} {l : ℤ} {x : Vec d} (hx : x ∈ V'.family F l) : x - y ∈ V.family F l := by
  have key : ∀ top : ℤ, top ≤ V.scale + 2 → l ≤ top →
      (∃ z : Fin d → ℤ, x = (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) →
      (∃ w : Fin d → ℤ, cube x l ⊆ cube ((3 : ℝ) ^ top • fun i ↦ (w i : ℝ)) top ∧
        V'.IsNear (rotCube (V'.rot : Mat d) ((3 : ℝ) ^ top • fun i ↦ (w i : ℝ)) top)) →
      (∃ z : Fin d → ℤ, x - y = (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) ∧
      ∃ w : Fin d → ℤ, cube (x - y) l ⊆ cube ((3 : ℝ) ^ top • fun i ↦ (w i : ℝ)) top ∧
        V.IsNear (rotCube (V.rot : Mat d) ((3 : ℝ) ^ top • fun i ↦ (w i : ℝ)) top) := by
    rintro top ht hl ⟨z, hz⟩ ⟨w, hw, u, huQ, hu⟩
    obtain ⟨z₀, hz₀⟩ := h.lattice_of_le (hl.trans ht)
    obtain ⟨w₀, hw₀⟩ := h.lattice_of_le ht
    refine ⟨⟨fun i ↦ z i - z₀ i, by rw [← smul_sub_lattice, ← hz, ← hz₀]⟩,
      fun i ↦ w i - w₀ i, ?_⟩
    rw [← smul_sub_lattice, ← hw₀]
    refine ⟨cube_sub_subset hw, u - y, ?_, h.sub_mem_nbhd _ hu⟩
    rw [h.rot', compare_rotCube_one] at huQ
    rwa [h.rot, compare_rotCube_one, ← add_mem_cube_iff _ y, sub_add_cancel, sub_add_cancel]
  cases F with
  | cor =>
    obtain ⟨hl, z, hz, rfl⟩ := hx
    rw [h.scale] at hl hz
    exact ⟨hl, z, hz, by rw [h.centre, add_right_comm, add_sub_cancel_right]⟩
  | pl =>
    obtain ⟨hl, hz, hw⟩ := hx
    simp only [h.scale] at hl hz hw
    exact ⟨hl, key _ (by simp only [Flavor.top]; omega) hl hz hw⟩
  | plus =>
    obtain ⟨hl, hz, hw⟩ := hx
    simp only [h.scale] at hl hz hw
    exact ⟨hl, key _ le_rfl hl hz hw⟩

private theorem IsTranslate.canonicalField {V V' : Window d} {y : Vec d} (h : IsTranslate V V' y)
    (ν : ℝ) (cV : ℤ) (F : Flavor) (ω : ℤ → ShellField d) (z : Vec d) :
    canonicalField ν V' cV F ω (z + y) = canonicalField ν V cV F (envPull 1 y ω) z := by
  simp only [Root.canonicalField, Window.bigCube, h.rot, h.rot', h.scale, h.centre,
    volumeAverageMat_translate, coeffField_translate]

private theorem IsTranslate.canonicalLevel_le {V V' : Window d} {y : Vec d}
    (h : IsTranslate V V' y) (ν γ : ℝ) (σbar : ℤ → ℝ) (cV : ℤ) (F : Flavor) (r : ℝ) (l : ℤ)
    (ω : ℤ → ShellField d) :
    canonicalLevel ν γ σbar V' cV F r l ω ≤ canonicalLevel ν γ σbar V cV F r l (envPull 1 y ω) := by
  refine iSup₂_le fun x hx ↦ iSup₂_le fun K hK ↦ ?_
  have hK' : rigidPull 1 y K ∈ V.perturbations γ r :=
    Weighted.robustRigidPull_mem_perturbations (one_mem _) y h.scale.symm (fun z hz ↦ by
      rw [show matVecMul (1 : Mat d) (z + y) = z + y from Matrix.one_mulVec _]
      exact h.add_mem_nbhd _ hz) hK
  rw [show rigidPull 1 y K = fun z ↦ K (z + y) from funext (rigidPull_one_apply y K)] at hK'
  refine le_iSup₂_of_le (x - y) (h.sub_mem_family hx) (le_iSup₂_of_le _ hK' (le_of_eq ?_))
  have hcube : rotCube (1 : Mat d) x l = rotCube 1 (x - y + y) l := by rw [sub_add_cancel]
  rw [h.rot, h.rot', hcube, coarseJ_translate, h.scale]
  simp only [h.canonicalField, Window.bigCube, h.rot, h.rot', h.scale,
    h.centre, volumeAverageMat_translate]

private theorem envPull_neg_cancel (y : Vec d) (ω : ℤ → ShellField d) :
    envPull 1 (-y) (envPull 1 y ω) = ω := by
  rw [so_envPull_one_add, neg_add_cancel, so_envPull_one_zero]

private theorem IsTranslate.canonicalLevel {V V' : Window d} {y : Vec d}
    (h : IsTranslate V V' y) (ν γ : ℝ) (σbar : ℤ → ℝ) (cV : ℤ) (F : Flavor) (r : ℝ) (l : ℤ)
    (ω : ℤ → ShellField d) :
    canonicalLevel ν γ σbar V' cV F r l ω = canonicalLevel ν γ σbar V cV F r l (envPull 1 y ω) := by
  refine (h.canonicalLevel_le ν γ σbar cV F r l ω).antisymm ?_
  simpa only [envPull_neg_cancel] using h.symm.canonicalLevel_le ν γ σbar cV F r l (envPull 1 y ω)

private theorem IsTranslate.rootError {V V' : Window d} {y : Vec d} (h : IsTranslate V V' y)
    (ν γ : ℝ) (σbar : ℤ → ℝ) (cV : ℤ) (s₀ rs : ℝ) (j : RootAtom × ℕ) (ω : ℤ → ShellField d) :
    rootError ν γ σbar V' cV s₀ rs j ω = rootError ν γ σbar V cV s₀ rs j (envPull 1 y ω) := by
  simp only [Root.rootError, canonicalError, h.scale, h.canonicalLevel]

/-! ### The count -/

private theorem IsTranslate.pathCentre {V V' : Window d} {y : Vec d} (h : IsTranslate V V' y)
    (T : Finset ℤ) {l : ℤ} (hl : l ≤ V.scale) (x : Vec d) :
    pathCentre T l (x + y) = pathCentre T l x + y := by
  unfold AnomalousScaling.pathCentre
  split_ifs with hT
  · set t := (T.filter fun t ↦ t + 2 ≤ l).max' hT
    have ht : t + 2 ≤ l := (Finset.mem_filter.1 ((T.filter fun t ↦ t + 2 ≤ l).max'_mem hT)).2
    obtain ⟨w, hw⟩ := h.lattice_of_le (show t + 1 ≤ V.scale + 2 by omega)
    have h3 : (3 : ℝ) ^ (t + 1) ≠ 0 := zpow_ne_zero _ three_ne_zero
    funext i
    have hyi : y i = (3 : ℝ) ^ (t + 1) * w i := by rw [hw, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.add_apply]
    rw [hyi, add_div, mul_div_cancel_left₀ _ h3, add_right_comm, Int.floor_add_intCast]
    push_cast
    ring
  · rfl

private theorem homogErrorS_translate [NeZero d] (s : ℝ) (x y : Vec d) (l : ℤ) (a : CoeffField d)
    (σ : ℝ) : homogErrorS s 1 (x + y) l a σ = homogErrorS s 1 x l (fun z ↦ a (z + y)) σ := by
  have h : rigidPull 1 (x + y) a = rigidPull 1 x fun z ↦ a (z + y) := by
    funext z
    simp only [rigidPull_one_apply, add_assoc]
  simp only [homogErrorS, homogError, h]

private theorem IsTranslate.pathError [NeZero d] {V V' : Window d} {y : Vec d}
    (h : IsTranslate V V' y) (ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ) {l : ℤ} (hl : l ≤ V.scale)
    (m : ℤ) (x : Vec d) (ω : ℤ → ShellField d) :
    pathError ν σbar T 1 ω (x + y) l m = pathError ν σbar T 1 (envPull 1 y ω) x l m := by
  simp only [AnomalousScaling.pathError, h.pathCentre T hl, homogErrorS_translate,
    volumeAverageMat_translate, coeffField_translate]

private theorem IsTranslate.windowCount_le [NeZero d] {V V' : Window d} {y : Vec d}
    (h : IsTranslate V V' y) (ν : ℝ) (σbar : ℤ → ℝ) (δcnt ε₀ : ℝ) (k : ℕ) (T : Finset ℤ) (cV : ℤ)
    (ω : ℤ → ShellField d) :
    windowCount ν σbar δcnt ε₀ k T V' cV ω ≤
      windowCount ν σbar δcnt ε₀ k T V cV (envPull 1 y ω) := by
  have h1 (z : Vec d) : matVecMul (1 : Mat d) z = z := Matrix.one_mulVec _
  simp only [windowCount, badScaleCount, h.scale, h.rot, h.rot', Set.mem_preimage, h1]
  refine iSup₂_le fun l₀ hl₀ ↦ iSup₂_le fun z hz ↦ ?_
  obtain ⟨w, hw⟩ := h.lattice_of_le (show l₀ - 1 ≤ V.scale + 2 by omega)
  have hzw : ((3 : ℝ) ^ (l₀ - 1) • fun i ↦ ((z i - w i : ℤ) : ℝ)) + y =
      (3 : ℝ) ^ (l₀ - 1) • fun i ↦ (z i : ℝ) := by
    rw [← smul_sub_lattice, ← hw, sub_add_cancel]
  refine le_iSup₂_of_le l₀ hl₀ (le_iSup₂_of_le (fun i ↦ z i - w i) ?_ (le_of_eq ?_))
  · rw [← smul_sub_lattice, ← hw]
    exact h.sub_mem_nbhd _ hz
  · refine congrArg ENNReal.ofReal (congrArg (fun S : Finset ℤ ↦ (S.card : ℝ) - _) ?_)
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [← hzw, h.pathError ν σbar T (Finset.mem_Icc.1 hi).2]

private theorem IsTranslate.rootCountExp [NeZero d] {V V' : Window d} {y : Vec d}
    (h : IsTranslate V V' y) (ν : ℝ) (σbar : ℤ → ℝ) (CX δcnt ε₀ : ℝ) (k : ℕ) (T : Finset ℤ) (cV : ℤ)
    (ω : ℤ → ShellField d) :
    rootCountExp ν σbar CX δcnt ε₀ k T V' cV ω =
      rootCountExp ν σbar CX δcnt ε₀ k T V cV (envPull 1 y ω) := by
  refine congrArg (countExponential CX) ((h.windowCount_le ν σbar δcnt ε₀ k T cV ω).antisymm ?_)
  simpa only [envPull_neg_cancel] using
    h.symm.windowCount_le ν σbar δcnt ε₀ k T cV (envPull 1 y ω)

/-! ### Expansions -/

private theorem IsTranslate.measurable_outsideSigma {V V' : Window d} {y : Vec d}
    (h : IsTranslate V V' y) (M : ABKModel d) (hrot : IsRotationInvariant M) :
    @Measurable _ _ (outsideSigma M V') (outsideSigma M V) (envPull (d := d) 1 y) := by
  refine measurable_iff_comap_le.2 ?_
  unfold outsideSigma
  rw [MeasurableSpace.comap_sup, h.scale]
  refine sup_le_sup (so_envPull_measurable_sigmaGT M hrot _ _).comap_le
    (so_measurable_sigmaLE_of_add_mem M hrot V.scale (U := (closure (V.nbhd (rho2 d)))ᶜ)
      (U' := (closure (V'.nbhd (rho2 d)))ᶜ) fun x hx hxy ↦ hx ?_).comap_le
  have hc : Continuous fun z : Vec d ↦ z - y := by fun_prop
  have hx' := (Set.MapsTo.closure (fun z hz ↦ h.sub_mem_nbhd _ hz) hc) hxy
  simpa only [add_sub_cancel_right] using hx'

/-- The expansion of `Y` at `(V, c_V)` is one of `Y(ω^{I,y})` at `(V + y, c_V)`, with the same
indices and the same norms. -/
private theorem IsTranslate.exists_expansion [NeZero d] {V V' : Window d} {y : Vec d}
    (h : IsTranslate V V' y) (M : ABKModel d) (hrot : IsRotationInvariant M) {CX δcnt ε₀ : ℝ}
    {k : ℕ} {T : Finset ℤ} {cV : ℤ} {s₀ rs : ℝ} {ι : Type} [Countable ι]
    {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ k T V cV s₀ rs ι Y) :
    ∃ E' : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ k T V' cV s₀ rs ι
      (fun ω ↦ Y (envPull 1 y ω)), E'.index = E.index ∧
      ∀ (profile : ℕ → ℝ≥0∞) (q : ℝ≥0∞), E'.norm CX profile q = E.norm CX profile q := by
  refine ⟨⟨fun i ω ↦ E.coeff i (envPull 1 y ω), fun i ↦
    (E.measurable_coeff i).comp (h.measurable_outsideSigma M hrot), E.index, ?_⟩, rfl,
      fun profile q ↦ tsum_congr fun i ↦ congrArg _ ?_⟩
  · filter_upwards [so_ae_translate M hrot y E.dominates] with ω hω
    simpa only [PureIndex.eval, h.rootCountExp, h.rootError] using hω
  · let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    exact eLpNorm_comp_measurePreserving ((E.measurable_coeff i).mono
      (outsideSigma_le_completedSigma M V) le_rfl).aestronglyMeasurable
        (so_measurePreserving_completed M hrot y)

/-- Integrals of translated variables, which need not be measurable. -/
private theorem lintegral_envPull (M : ABKModel d) (hrot : IsRotationInvariant M) (y : Vec d)
    (f : (ℤ → ShellField d) → ℝ≥0∞) :
    ∫⁻ ω, f (envPull 1 y ω) ∂completedLaw M = ∫⁻ ω, f ω ∂completedLaw M := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have h := so_measurePreserving_completed M hrot y
  let e : (ℤ → ShellField d) ≃ᵐ (ℤ → ShellField d) :=
    { toFun := envPull 1 y
      invFun := envPull 1 (-y)
      left_inv := envPull_neg_cancel y
      right_inv := fun ω ↦ by simpa only [neg_neg] using envPull_neg_cancel (-y) ω
      measurable_toFun := h.measurable
      measurable_invFun := (so_measurePreserving_completed M hrot (-y)).measurable }
  exact h.lintegral_comp_emb e.measurableEmbedding f

/-- **The bound at the root is stationary**: if `w` has it at the window `(I, 3^n (x + z), l)`,
`l = m_b`, with `3^n x ∈ 3^{l+2} ℤ^d`, then `ω ↦ w(ω^{I, -3^n x})` has it at `(I, 3^n z, l)`, with
the same constant. -/
theorem RootBound.translate [NeZero d] {κ : ℝ} {P : ExpansionParams} {cstar : ℝ} {M : ABKModel d}
    (hrot : IsRotationInvariant M) {p : ℝ} {n : ℤ} {r : Fin (blockLength κ M.gamma).toNat} {b : ℕ}
    {x z : Fin d → ℤ} (hx : ∀ k, (3 : ℤ) ^
      (residueScale n (blockLength κ M.gamma) r b + 2 - n).toNat ∣ x k)
    {w : (ℤ → ShellField d) → ℝ≥0∞} {C : ℝ} (h : RootBound P cstar M p n r b (x + z) w C) :
    RootBound P cstar M p n r b z (fun ω ↦ w (envPull 1 (latticePt n (-x)) ω)) C := by
  intro l hlr hl hz k V rs T cV hTa hroot ι hι Y E hE
  rw [← hlr] at hx
  have hz' (j) : (3 : ℤ) ^ (l - 2 - n).toNat ∣ (x + z) j :=
    dvd_add ((pow_dvd_pow _ (by omega)).trans (hx j)) (hz j)
  let V' := TwoLevel.rootWindow n l (x + z) hl hz'
  have hneg : latticePt n (-x) = -latticePt n x := by
    ext j
    simp [latticePt]
  have hV : IsTranslate V V' (latticePt n x) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · ext j
      change latticePt n (x + z) j = latticePt n z j + latticePt n x j
      simp only [latticePt, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      ring
    · choose u hu using hx
      refine ⟨u, funext fun j ↦ ?_⟩
      have h3 : (3 : ℝ) ^ (l + 2) = (3 : ℝ) ^ n * 3 ^ (l + 2 - n).toNat := by
        rw [← zpow_natCast, ← zpow_add₀ three_ne_zero]
        congr 1
        omega
      change latticePt n x j = _
      simp only [latticePt, Pi.smul_apply, smul_eq_mul, hu j, V, TwoLevel.rootWindow, h3]
      push_cast
      ring
  obtain ⟨E', hE', hnorm⟩ := hV.exists_expansion M hrot E
  have H := h l hlr hl hz' T cV hTa hroot ι _ E' (by rwa [hE'])
  rw [hnorm] at H
  refine (lintegral_envPull M hrot (latticePt n x) _).symm.trans_le (le_of_eq_of_le ?_ H)
  simp only [hneg, envPull_neg_cancel]

end AnomalousScaling.LocalStability
