module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Sobolev.H1.Translation
import all AnomalousScaling.Prelim.Defs.Rotation

/-!
# Transport from a rotated cube to the centred cube

The deterministic results of ABK26 are stated on `□_l`. On a rotated cube `R(x + □_l)` they apply
to the pull-back by `y ↦ R(y + x)` (AZ proof of Lemma `l.pre.homog`, `05:116`). This file records
that the pull-back preserves averages, `H¹` and `H¹₀`, the weak equation
`-∇·a∇u = ∇·g`, and the seminorms `𝔥_s` and `[·]_{B^{-s}_{2,2}}`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

theorem cube_zero_eq (l : ℤ) : cube (0 : Vec d) l = openCubeSet (originCube d l) := by
  rw [cube, zero_vadd]

private theorem measurableEmbedding_rigid (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) : MeasurableEmbedding fun y ↦ matVecMul R (y + x) := by
  have hc : ∀ A : Mat d, Continuous (matVecMul A) := fun A ↦
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  exact (Homeomorph.mk ⟨matVecMul R, matVecMul (matTranspose R), matVecMul_transpose_matVecMul hR,
    matVecMul_matVecMul_transpose hR⟩ (hc R) (hc _)).measurableEmbedding.comp
      (measurableEmbedding_addRight x)

/-- The preimage of `R(x + w + □_k)` under `y ↦ R(y + x)` is `w + □_k`. -/
theorem preimage_rigid_rotCube (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x w : Vec d) (k : ℤ) :
    (fun y ↦ matVecMul R (y + x)) ⁻¹' rotCube R (x + w) k = cube w k := by
  ext y
  simp only [Set.mem_preimage, rotCube, cube, Set.mem_image]
  constructor
  · rintro ⟨z, ⟨t, ht, rfl⟩, h⟩
    have h' := congrArg (matVecMul (matTranspose R)) h
    rw [matVecMul_transpose_matVecMul hR, matVecMul_transpose_matVecMul hR] at h'
    refine ⟨t, ht, add_right_cancel (b := x) ?_⟩
    rw [← h']
    simp only [vadd_eq_add]
    abel
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(x + w) +ᵥ t, ⟨t, ht, rfl⟩, congrArg (matVecMul R) ?_⟩
    simp only [vadd_eq_add]
    abel

/-- `y ↦ R(y + x)` carries Lebesgue measure on `w + □_k` to Lebesgue measure on
`R(x + w + □_k)`. -/
theorem measurePreserving_rigid_cube (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x w : Vec d) (k : ℤ) :
    MeasurePreserving (fun y ↦ matVecMul R (y + x)) (volume.restrict (cube w k))
      (volume.restrict (rotCube R (x + w) k)) := by
  have h := ((measurePreserving_matVecMul_orthogonal hR).comp
    (measurePreserving_add_right volume x)).restrict_preimage_emb
      (measurableEmbedding_rigid hR x) (rotCube R (x + w) k)
  rwa [show (matVecMul R ∘ fun y ↦ y + x) = fun y ↦ matVecMul R (y + x) from rfl,
    preimage_rigid_rotCube hR] at h

/-- The case `w = 0` of `measurePreserving_rigid_cube`. -/
theorem measurePreserving_rigid (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ) :
    MeasurePreserving (fun y ↦ matVecMul R (y + x))
      (volume.restrict (openCubeSet (originCube d l))) (volume.restrict (rotCube R x l)) := by
  simpa only [add_zero, cube_zero_eq] using measurePreserving_rigid_cube hR x 0 l

/-- A cube and its rigid image have the same volume. -/
theorem volume_cube_eq_rotCube (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x w : Vec d) (k : ℤ) : volume (cube w k) = volume (rotCube R (x + w) k) := by
  have h := (measurePreserving_rigid_cube hR x w k).measure_preimage
    (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using h

/-- Averages are preserved by the pull-back, over every set. -/
theorem volumeAverage_comp_rigid (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (V : Set (Vec d)) (f : Vec d → ℝ) :
    volumeAverage ((fun y ↦ matVecMul R (y + x)) ⁻¹' V) (fun y ↦ f (matVecMul R (y + x))) =
      volumeAverage V f := by
  have hmp : MeasurePreserving (fun y ↦ matVecMul R (y + x)) volume volume :=
    (measurePreserving_matVecMul_orthogonal hR).comp (measurePreserving_add_right volume x)
  unfold volumeAverage
  rw [hmp.measure_preimage_emb (measurableEmbedding_rigid hR x),
    (hmp.restrict_preimage_emb (measurableEmbedding_rigid hR x) V).integral_comp
      (measurableEmbedding_rigid hR x) f]

/-- The pulled-back flux of a pulled-back vector field is the pull-back of the flux. -/
theorem matVecMul_rigidPull_rigidPullVec (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (a : CoeffField d) (G : Vec d → Vec d) (y : Vec d) :
    matVecMul (rigidPull R x a y) (rigidPullVec R x G y) =
      rigidPullVec R x (fun z ↦ matVecMul (a z) (G z)) y := by
  change (matTranspose R * a (matVecMul R (y + x)) * R).mulVec
    ((matTranspose R).mulVec _) = (matTranspose R).mulVec _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, orthogonal_mul_transpose hR, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]
  rfl

/-- `g ∈ L²(R(x+□_l))` pulls back to `g^{R,x} ∈ L²(□_l)`. -/
theorem memVectorL2_rigidPullVec (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ}
    {g : Vec d → Vec d} (hg : MemVectorL2 (rotCube R x l) g) :
    MemVectorL2 (openCubeSet (originCube d l)) (rigidPullVec R x g) := by
  refine MemLp.of_eval fun i ↦ ?_
  have h : ∀ j, MemLp (fun y ↦ g (matVecMul R (y + x)) j) 2
      (volume.restrict (openCubeSet (originCube d l))) := fun j ↦
    (MemLp.eval hg j).comp_measurePreserving (measurePreserving_rigid hR x l)
  exact memLp_finsetSum Finset.univ fun j _ ↦ (h j).const_mul (R j i)

/-- `u(R(· + x)) ∈ H¹(□_l)` for `u ∈ H¹(R(x+□_l))`. -/
noncomputable def H1Function.rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (l : ℤ) (u : H1Function (rotCube R x l)) : H1Function (openCubeSet (originCube d l)) :=
  H1Function.untranslate x (H1Function.rotatePull hR (V := translateSet x _) (by
    ext y
    have h := Set.ext_iff.1 (preimage_rigid_rotCube hR x 0 l) (y - x)
    rw [add_zero, Set.mem_preimage, sub_add_cancel, cube_zero_eq] at h
    rw [mem_translateSet_iff_sub_mem, Set.mem_preimage, h]) u)

@[simp] theorem H1Function.rigidPull_toFun (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) (u : H1Function (rotCube R x l)) (y : Vec d) :
    (H1Function.rigidPull hR x l u).toFun y = u.toFun (matVecMul R (y + x)) := by
  rw [H1Function.rigidPull, H1Function.untranslate_toFun, H1Function.rotatePull_toFun]

@[simp] theorem H1Function.rigidPull_grad (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) (u : H1Function (rotCube R x l)) (y : Vec d) :
    (H1Function.rigidPull hR x l u).grad y = rigidPullVec R x u.grad y := by
  rw [H1Function.rigidPull, H1Function.untranslate_grad, H1Function.rotatePull_grad]
  rfl

private theorem rotCube_eq_preimage_translate (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) :
    rotCube R x l =
      matVecMul (matTranspose R) ⁻¹' translateSet x (openCubeSet (originCube d l)) := by
  ext z
  have h := Set.ext_iff.1 (preimage_rigid_rotCube hR x 0 l)
    (matVecMul (matTranspose R) z - x)
  rw [add_zero, Set.mem_preimage, sub_add_cancel, matVecMul_matVecMul_transpose hR,
    cube_zero_eq] at h
  rw [Set.mem_preimage, mem_translateSet_iff_sub_mem, h]

/-- `u(R(· + x)) ∈ H¹₀(□_l)` for `u ∈ H¹₀(R(x+□_l))`. -/
noncomputable def H10Function.rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (l : ℤ) (u : H10Function (rotCube R x l)) : H10Function (openCubeSet (originCube d l)) :=
  H10Function.untranslate x (H10Function.rotatePull hR (V := translateSet x _) (by
    ext y
    have h := Set.ext_iff.1 (preimage_rigid_rotCube hR x 0 l) (y - x)
    rw [add_zero, Set.mem_preimage, sub_add_cancel, cube_zero_eq] at h
    rw [mem_translateSet_iff_sub_mem, Set.mem_preimage, h]) u)

@[simp] theorem H10Function.rigidPull_toH1Function
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ)
    (u : H10Function (rotCube R x l)) :
    (H10Function.rigidPull hR x l u).toH1Function =
      H1Function.rigidPull hR x l u.toH1Function := by rfl

/-- The weak equation `-∇·a∇u = ∇·g` on `R(x+□_l)` becomes `-∇·a^{R,x}∇v = ∇·g^{R,x}` on `□_l`
for `v = u(R(· + x))` (AZ Lemma `l.pre.pullback`(b)). -/
theorem isDivFormWeakSolutionOn_rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {a : CoeffField d} {g : Vec d → Vec d} {u : H1Function (rotCube R x l)}
    (hu : IsDivFormWeakSolutionOn a (rotCube R x l) u g) :
    IsDivFormWeakSolutionOn (rigidPull R x a) (openCubeSet (originCube d l))
      (H1Function.rigidPull hR x l u) (rigidPullVec R x g) := by
  intro φ
  let ψ : H10Function (rotCube R x l) :=
    H10Function.rotatePull (orthogonal_transpose_mem hR) (rotCube_eq_preimage_translate hR x l)
      (H10Function.translate φ x)
  have hψ : ∀ y, ψ.toH1Function.grad (matVecMul R (y + x)) =
      matVecMul R (φ.toH1Function.grad y) := fun y ↦ by
    change (H1Function.rotatePull (orthogonal_transpose_mem hR)
      (rotCube_eq_preimage_translate hR x l) (φ.toH1Function.translate x)).grad _ = _
    rw [H1Function.rotatePull_grad, matVecMul_transpose_matVecMul hR,
      H1Function.translate_grad, add_sub_cancel_right]
    rfl
  have hdot : ∀ v w : Vec d, vecDot (matVecMul (matTranspose R) v) w =
      vecDot v (matVecMul R w) := fun v w ↦ by
    rw [← vecDot_matVecMul_orthogonal hR, matVecMul_matVecMul_transpose hR]
  have hflux : ∀ y, matVecMul (rigidPull R x a y) ((H1Function.rigidPull hR x l u).grad y) =
      matVecMul (matTranspose R)
        (matVecMul (a (matVecMul R (y + x))) (u.grad (matVecMul R (y + x)))) := fun y ↦ by
    rw [H1Function.rigidPull_grad]
    exact matVecMul_rigidPull_rigidPullVec hR x a u.grad y
  have h := hu ψ
  rw [← (measurePreserving_rigid hR x l).integral_comp (measurableEmbedding_rigid hR x),
    ← (measurePreserving_rigid hR x l).integral_comp (measurableEmbedding_rigid hR x)] at h
  simp only [hψ] at h
  simp only [hflux, rigidPullVec, hdot]
  exact h

/-- The energy `⨍ ∇u·a∇u = ‖𝐬^{1/2}∇u‖²` is preserved by the pull-back. -/
theorem volumeAverage_energy_rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) (a : CoeffField d) (G : Vec d → Vec d) :
    volumeAverage (openCubeSet (originCube d l)) (fun y ↦
        vecDot (rigidPullVec R x G y) (matVecMul (rigidPull R x a y) (rigidPullVec R x G y))) =
      volumeAverage (rotCube R x l) fun z ↦ vecDot (G z) (matVecMul (a z) (G z)) := by
  have h := volumeAverage_comp_rigid hR x (rotCube R x l)
    fun z ↦ vecDot (G z) (matVecMul (a z) (G z))
  have hpre := preimage_rigid_rotCube hR x 0 l
  rw [add_zero, cube_zero_eq] at hpre
  rw [hpre] at h
  rw [← h]
  refine congrArg (volumeAverage _) (funext fun y ↦ ?_)
  rw [matVecMul_rigidPull_rigidPullVec hR]
  exact vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) _ _

/-- `𝔥_s(g^{R,x}; w+□_k) = 𝔥_s(g; R(x+w+□_k))`. -/
theorem fracSeminorm_rigidPullVec (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (s : ℝ) (x w : Vec d) (k : ℤ) (g : Vec d → Vec d) :
    fracSeminorm s (cube w k) (rigidPullVec R x g) =
      fracSeminorm s (rotCube R (x + w) k) g := by
  have hvol := volume_cube_eq_rotCube hR x w k
  have hmp := measurePreserving_rigid_cube hR x w k
  have hemb := measurableEmbedding_rigid hR x
  unfold fracSeminorm
  rw [hvol, ← hmp.lintegral_comp_emb hemb]
  refine congrArg (fun t ↦ (_ * t) ^ (1 / 2 : ℝ)) (lintegral_congr fun y ↦ ?_)
  rw [← hmp.lintegral_comp_emb hemb]
  refine lintegral_congr fun z ↦ ?_
  have h1 : vecNormSq (rigidPullVec R x g y - rigidPullVec R x g z) =
      vecNormSq (g (matVecMul R (y + x)) - g (matVecMul R (z + x))) := by
    have h : rigidPullVec R x g y - rigidPullVec R x g z =
        matVecMul (matTranspose R) (g (matVecMul R (y + x)) - g (matVecMul R (z + x))) :=
      ((matTranspose R).mulVec_sub _ _).symm
    rw [h]
    exact vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) _ _
  have h2 : Homogenization.Book.Ch02.vecNorm (matVecMul R (y + x) - matVecMul R (z + x)) =
      Homogenization.Book.Ch02.vecNorm (y - z) := by
    have h : matVecMul R (y + x) - matVecMul R (z + x) = matVecMul R (y - z) := by
      change R.mulVec (y + x) - R.mulVec (z + x) = R.mulVec (y - z)
      rw [← Matrix.mulVec_sub, add_sub_add_right_eq_sub]
    rw [h, vecNorm_matVecMul_orthogonal hR]
  rw [h1, h2]

/-- `(F^{R,x})_{w+□_k} = Rᵗ(F)_{R(x+w+□_k)}`. -/
theorem volumeAverageVec_rigidPullVec
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x w : Vec d) (k : ℤ) {F : Vec d → Vec d}
    (hF : MemVectorL2 (rotCube R (x + w) k) F) :
    volumeAverageVec (cube w k) (rigidPullVec R x F) =
      matVecMul (matTranspose R) (volumeAverageVec (rotCube R (x + w) k) F) := by
  have : IsFiniteMeasure (volume.restrict (cube w k)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, cube, measure_vadd]
    exact (volume_openCubeSet_lt_top (originCube d k))
  have hint : ∀ j, Integrable (fun y ↦ F (matVecMul R (y + x)) j)
      (volume.restrict (cube w k)) := fun j ↦
    ((MemLp.eval hF j).comp_measurePreserving
      (measurePreserving_rigid_cube hR x w k)).integrable one_le_two
  funext i
  have hj : ∀ j, volumeAverageVec (rotCube R (x + w) k) F j =
      volumeAverage (cube w k) fun y ↦ F (matVecMul R (y + x)) j := fun j ↦
    preimage_rigid_rotCube hR x w k ▸
      (volumeAverage_comp_rigid hR x (rotCube R (x + w) k) fun z ↦ F z j).symm
  change volumeAverage (cube w k) (fun y ↦ ∑ j, R j i * F (matVecMul R (y + x)) j) =
    ∑ j, R j i * volumeAverageVec (rotCube R (x + w) k) F j
  simp only [hj, volumeAverage]
  rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring

private theorem vecNormSq_volumeAverageVec_rigidPullVec
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x w : Vec d) (k : ℤ) {F : Vec d → Vec d}
    (hF : MemVectorL2 (rotCube R (x + w) k) F) :
    vecNormSq (volumeAverageVec (cube w k) (rigidPullVec R x F)) =
      vecNormSq (volumeAverageVec (rotCube R (x + w) k) F) := by
  rw [volumeAverageVec_rigidPullVec hR x w k hF]
  exact vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) _ _

/-- A triadic subcube `R(x + z + □_k)`, `z ∈ 3^k ℤ^d ∩ □_l`, lies in `R(x + □_l)`. -/
theorem rotCube_subcube_subset (R : Mat d) (x : Vec d) {l : ℤ} {n : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d (l - n) l) :
    rotCube R (x + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n) ⊆ rotCube R x l := by
  refine Set.image_mono ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(3 : ℝ) ^ (l - n) • (fun i ↦ (z i : ℝ)) + t, ?_, (add_assoc _ _ _).symm⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (l - n) := zpow_pos three_pos _
  have hl : (3 : ℝ) ^ l = (3 : ℝ) ^ (l - n) * (3 : ℝ) ^ n := by
    rw [← zpow_natCast (3 : ℝ) n, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
  simp only [cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff, Pi.smul_apply,
    smul_eq_mul, Pi.add_apply] at hz ht ⊢
  intro i
  have h1 : -(3 : ℤ) ^ n < 2 * z i := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    have := (hz i).1
    rw [hl] at this
    nlinarith
  have h2 : 2 * z i < (3 : ℤ) ^ n := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    have := (hz i).2
    rw [hl] at this
    nlinarith
  have hodd : (3 : ℤ) ^ n % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
  have h1' : (1 : ℝ) - (3 : ℝ) ^ n ≤ 2 * (z i : ℝ) := by
    exact_mod_cast (by lia : (1 : ℤ) - 3 ^ n ≤ 2 * z i)
  have h2' : 2 * (z i : ℝ) ≤ (3 : ℝ) ^ n - 1 := by
    exact_mod_cast (by lia : 2 * z i ≤ (3 : ℤ) ^ n - 1)
  rw [hl]
  have h4 := mul_le_mul_of_nonneg_left h1' h3.le
  have h5 := mul_le_mul_of_nonneg_left h2' h3.le
  constructor <;> nlinarith [(ht i).1, (ht i).2]

/-- The negative Besov seminorm of `R(x+□_l)` is that of `□_l` at the pull-back. -/
theorem besovNegSeminorm_rigidPullVec (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (s : ℝ) (x : Vec d) (l : ℤ) {F : Vec d → Vec d} (hF : MemVectorL2 (rotCube R x l) F) :
    besovNegSeminorm s 1 0 l (rigidPullVec R x F) = besovNegSeminorm s R x l F := by
  unfold besovNegSeminorm
  refine congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr fun n ↦ ?_)
  refine congrArg (fun t ↦ _ * (t / _)) (finsum_mem_congr rfl fun z hz ↦ ?_)
  have hone : ∀ w : Vec d, rotCube 1 w (l - n) = cube w (l - n) := fun w ↦ by
    have h : matVecMul (1 : Mat d) = id := funext fun v ↦ Matrix.one_mulVec v
    rw [rotCube, h, Set.image_id]
  rw [zero_add, hone, vecNormSq_volumeAverageVec_rigidPullVec hR x _ _
    (hF.mono_measure (Measure.restrict_mono (rotCube_subcube_subset R x hz) le_rfl))]

end AnomalousScaling
