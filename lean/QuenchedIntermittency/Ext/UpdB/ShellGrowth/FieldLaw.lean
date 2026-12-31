module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShot
import AnomalousScaling.Prelim.Defs.Rotation
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.NoiseLaw

/-! # The symmetries of the law of the shells

The maps `(x, E) ↦ (x - z, E)`, `(Rx, R E Rᵗ)` and `(x, -E)` preserve the intensity of the noise.
By Campbell's formula they do not change the law of the shot field, and `clipShell` commutes
with them. So the law of the shell is invariant under every translation, under the conjugations by
orthogonal matrices and under the negation. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions AnomalousScaling
open scoped NNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The entries of a noise field. -/
private def entries (H : NoiseField d) (i : Vec d × Fin 2 × Fin d × Fin d) : ℝ :=
  H.1 i.1 i.2.1 i.2.2.1 i.2.2.2

private theorem measurable_entries : Measurable (entries : NoiseField d → _) :=
  measurable_pi_iff.2 fun i ↦ (((measurable_pi_apply i.2.1).comp
    ((measurable_pi_apply i.1).comp measurable_subtype_coe))).eval_matrix

private theorem measurableSet_comap_entries {t : Set (NoiseField d)} (ht : MeasurableSet t) :
    MeasurableSet[MeasurableSpace.comap entries inferInstance] t := by
  let m : MeasurableSpace (NoiseField d) := MeasurableSpace.comap entries inferInstance
  have hm : Measurable[m] (entries : NoiseField d → _) := comap_measurable entries
  exact @measurable_noiseField d _ m id
    (fun y s a b ↦ (measurable_pi_apply (y, s, a, b)).comp hm) t ht

/-- Two random noise fields whose entries have the same joint law have the same law. -/
private theorem map_noiseField_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G : Ω → NoiseField d} (hF : Measurable F) (hG : Measurable G)
    (h : μ.map (fun η ↦ entries (F η)) = μ.map fun η ↦ entries (G η)) : μ.map F = μ.map G := by
  ext t ht
  obtain ⟨t', ht', rfl⟩ := measurableSet_comap_entries ht
  have hF' := congrArg (fun ν : Measure (Vec d × Fin 2 × Fin d × Fin d → ℝ) ↦ ν t') h
  rw [Measure.map_apply hF (measurable_entries ht'), Measure.map_apply hG (measurable_entries ht')]
  exact (Measure.map_apply (measurable_entries.comp hF) ht').symm.trans
    (hF'.trans (Measure.map_apply (measurable_entries.comp hG) ht'))

/-- A map of positions and marks which preserves Lebesgue measure times the mark law does not change
the law of the shot field. -/
private theorem map_shotField_of_measurePreserving (lam₂ : ℝ≥0)
    {T : (Fin d → ℝ) × Mat d → (Fin d → ℝ) × Mat d}
    (hT : MeasurePreserving T (volume.prod (markLaw d)) (volume.prod (markLaw d)))
    {G : ShotConfig d → NoiseField d}
    (hG : ∀ η i, entries (G η) i = pointSum cellPoint (fun p ↦ shotEntry i (Prod.map id T p)) η)
    (hfin : ∀ i : Vec d × Fin 2 × Fin d × Fin d,
      CellFinite cellPoint fun p ↦ shotEntry i (Prod.map id T p)) :
    Measurable G ∧ (shotNoise d lam₂).map G = (shotNoise d lam₂).map shotField := by
  have hT' := measurePreserving_intensity (d := d) ![1, lam₂] (markLaw d) hT
  have hGm : Measurable G := measurable_noiseField fun y s a b ↦ by
    have h := measurable_pointSum measurable_cellPoint
      ((measurable_shotEntry (y, s, a, b)).comp hT'.measurable) (hfin (y, s, a, b))
    rw [show (fun η ↦ (G η).1 y s a b) = _ from funext fun η ↦ hG η (y, s, a, b)]
    exact h
  refine ⟨hGm, map_noiseField_congr hGm measurable_shotField ?_⟩
  have h := map_pointSum_comp measurable_cellPoint (fun c : Fin 2 × (Fin d → ℤ) ↦ ![1, lam₂] c.1)
    ((cubeUniform d).prod (markLaw d)) hT' (measurable_shotEntry (d := d)) cellFinite_shotEntry hfin
  simp only [← hG] at h
  exact h

private theorem map_shellLaw_of {A amp : ℝ} {lam₂ : ℝ≥0} {Θ : ShellField d → ShellField d}
    (hΘ : Measurable Θ) {G : ShotConfig d → NoiseField d}
    (hG : Measurable G ∧ (shotNoise d lam₂).map G = (shotNoise d lam₂).map shotField)
    (h : ∀ η, clipShell A amp (G η) = Θ (bumpShell A amp η)) :
    (bumpLaw d A amp lam₂).toMeasure.map Θ = (bumpLaw d A amp lam₂).toMeasure := by
  change ((shotNoise d lam₂).map (bumpShell A amp)).map Θ = (shotNoise d lam₂).map (bumpShell A amp)
  rw [Measure.map_map hΘ (measurable_bumpShell A amp),
    show Θ ∘ bumpShell A amp = clipShell A amp ∘ G from funext fun η ↦ (h η).symm,
    ← Measure.map_map (measurable_clipShell A amp) hG.1, hG.2,
    Measure.map_map (measurable_clipShell A amp) measurable_shotField]
  rfl

/-- The law of the shell is invariant under every real translation. -/
theorem map_translate_shellLaw (A amp : ℝ) (lam₂ : ℝ≥0) (z : Vec d) :
    (bumpLaw d A amp lam₂).toMeasure.map (ShellField.translate z) =
      (bumpLaw d A amp lam₂).toMeasure := by
  have hT : MeasurePreserving (Prod.map (fun x : Fin d → ℝ ↦ x - z) (id : Mat d → Mat d))
      (volume.prod (markLaw d)) (volume.prod (markLaw d)) :=
    (measurePreserving_sub_right volume z).prod (.id _)
  have hentry (i : Vec d × Fin 2 × Fin d × Fin d) : (fun p ↦ shotEntry i
      (Prod.map id (Prod.map (fun x : Fin d → ℝ ↦ x - z) (id : Mat d → Mat d)) p)) =
      shotEntry (i.1 + z, i.2) := by
    funext p
    simp only [shotEntry, Prod.map_fst, Prod.map_snd, id_eq, add_sub_right_comm, sub_sub_eq_add_sub]
  refine map_shellLaw_of (ShellField.measurable_translate z)
    (G := fun η ↦ ⟨fun y ↦ (shotField η).1 (y + z),
      (shotField η).2.comp (continuous_id.add continuous_const)⟩)
    (map_shotField_of_measurePreserving lam₂ hT (fun η i ↦ ?_) fun i ↦ ?_)
    fun η ↦ clipShell_translate A amp z fun _ ↦ rfl
  · rw [hentry]
    rfl
  · rw [hentry]
    exact cellFinite_shotEntry _

/-- The law of the shell is symmetric. -/
theorem map_negate_shellLaw (A amp : ℝ) (lam₂ : ℝ≥0) :
    (bumpLaw d A amp lam₂).toMeasure.map ShellField.negate =
      (bumpLaw d A amp lam₂).toMeasure := by
  have hT : MeasurePreserving (Prod.map (id : (Fin d → ℝ) → _) fun B : Mat d ↦ -B)
      (volume.prod (markLaw d)) (volume.prod (markLaw d)) :=
    (MeasurePreserving.id _).prod measurePreserving_neg_markLaw
  have hentry (i : Vec d × Fin 2 × Fin d × Fin d) : (fun p ↦ shotEntry i
      (Prod.map id (Prod.map (id : (Fin d → ℝ) → _) fun B : Mat d ↦ -B) p)) =
      fun p ↦ (-AddMonoidHom.id ℝ) (shotEntry i p) := by
    funext p
    simp only [shotEntry, Prod.map_fst, Prod.map_snd, id_eq, Matrix.neg_apply, mul_neg,
      AddMonoidHom.neg_apply, AddMonoidHom.id_apply]
    split_ifs <;> simp
  refine map_shellLaw_of ShellField.measurable_negate
    (G := fun η ↦ ⟨fun y ↦ -(shotField η).1 y, (shotField η).2.neg⟩)
    (map_shotField_of_measurePreserving lam₂ hT (fun η i ↦ ?_) fun i ↦ ?_)
    fun η ↦ clipShell_negate A amp fun _ ↦ rfl
  · rw [hentry, ← map_pointSum (cellFinite_shotEntry i)]
    rfl
  · rw [hentry]
    obtain ⟨t, ht⟩ := (cellFinite_shotEntry i).exists_finset
    exact .of_finset fun c hc y ↦ by rw [ht c hc y, map_zero]

private theorem continuous_conjField {R : Mat d} (H : NoiseField d) :
    Continuous fun y s ↦ R * H.1 (matVecMul (matTranspose R) y) s * matTranspose R := by
  have hR : Continuous fun y : Vec d ↦ matVecMul (matTranspose R) y :=
    (Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional
  exact continuous_pi fun s ↦ (continuous_const.matrix_mul
    ((continuous_apply s).comp (H.2.comp hR))).matrix_mul continuous_const

/-- The law of the shell is invariant under the conjugations `𝐣 ↦ R 𝐣(Rᵗ·) Rᵗ`, `R ∈ O(d)`. -/
theorem map_conjShell_shellLaw (A amp : ℝ) (lam₂ : ℝ≥0) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (bumpLaw d A amp lam₂).toMeasure.map (conjShell (matTranspose R)) =
      (bumpLaw d A amp lam₂).toMeasure := by
  have hR' := orthogonal_transpose_mem hR
  have hT : MeasurePreserving
      (Prod.map (matVecMul R) fun B : Mat d ↦ R * B * matTranspose R)
      (volume.prod (markLaw d)) (volume.prod (markLaw d)) :=
    (measurePreserving_matVecMul_orthogonal hR).prod (measurePreserving_conj_markLaw hR)
  have hspread (y x : Vec d) :
      spreadKernel (y - matVecMul R x) = spreadKernel (matVecMul (matTranspose R) y - x) := by
    refine spreadKernel_radial ?_
    rw [← vecNorm_matVecMul_orthogonal hR' (y - matVecMul R x),
      show matVecMul (matTranspose R) (y - matVecMul R x) = matVecMul (matTranspose R) y -
        matVecMul (matTranspose R) (matVecMul R x) from Matrix.mulVec_sub _ _ _,
      matVecMul_transpose_matVecMul hR]
  have hentry (i : Vec d × Fin 2 × Fin d × Fin d) : (fun p ↦ shotEntry i
      (Prod.map id (Prod.map (matVecMul R) fun B : Mat d ↦ R * B * matTranspose R) p)) =
      fun p ↦ ∑ k : Fin d × Fin d, R i.2.2.1 k.1 * R i.2.2.2 k.2 *
        shotEntry (matVecMul (matTranspose R) i.1, i.2.1, k.1, k.2) p := by
    funext p
    simp only [shotEntry, Prod.map_fst, Prod.map_snd, id_eq, hspread, conj_apply]
    split_ifs
    · rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    · simp
  have hsum (i : Vec d × Fin 2 × Fin d × Fin d) := sum_mul_pointSum Finset.univ
    (fun k : Fin d × Fin d ↦ R i.2.2.1 k.1 * R i.2.2.2 k.2) (pt := cellPoint)
    (f := fun k ↦ shotEntry (matVecMul (matTranspose R) i.1, i.2.1, k.1, k.2))
    fun k _ ↦ cellFinite_shotEntry _
  refine map_shellLaw_of (measurable_shellField fun x ↦ ?_)
    (G := fun η ↦ ⟨fun y s ↦ R * (shotField η).1 (matVecMul (matTranspose R) y) s * matTranspose R,
      continuous_conjField (shotField η)⟩)
    (map_shotField_of_measurePreserving lam₂ hT (fun η i ↦ ?_) fun i ↦ ?_)
    fun η ↦ clipShell_conj A amp hR fun _ ↦ rfl
  · have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
    change Measurable fun j : ShellField d ↦ matTranspose (matTranspose R) *
      j (matVecMul (matTranspose R) x) * matTranspose R
    have hc : Continuous fun B : Mat d ↦ matTranspose (matTranspose R) * B * matTranspose R :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hc.measurable.comp (ShellField.measurable_eval _)
  · rw [hentry, ← (hsum i).2 η, Fintype.sum_prod_type]
    exact conj_apply R _ i.2.2.1 i.2.2.2
  · rw [hentry]
    exact (hsum i).1

end QuenchedIntermittency.ShellGrowth
