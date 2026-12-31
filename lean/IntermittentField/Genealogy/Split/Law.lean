module

public import IntermittentField.Genealogy.Config.Law
public import IntermittentField.Genealogy.Split.Basic
public import IntermittentField.Frozen.Defs.designLaw
public import IntermittentField.Frozen.Defs.designPairLaw
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Genealogy.Descent.Average

/-! # The design law is the law of the cell tuple at the starting point `U^♯` (06:76)

`gnsplit_designLaw_eq`, `gnsplit_designPairLaw_eq`: for the design `gnsplitDesign`, the law `designLaw` (resp.
`designPairLaw`) of the normalized cell tuples at scale `s` is the image of `gnsplitU ⊗ P` (resp.
`gnsplitU ⊗ P ⊗ P`) under `(u, ω) ↦ b_s⁻¹ gnsplitB`. Both follow from one lemma on a general "decoration" `G`
of the lattice tuple of cell centres. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace IntermittentField

variable {d : ℕ} {k : ℕ} {lp h s : ℤ} {n : Fin k → ℤ} {r : Fin k → Vec d}

/-- The tuple of cell centres of the points `u + r_j`. -/
@[expose] noncomputable def gnsplitCentres (n : Fin k → ℤ) (r : Fin k → Vec d) (u : Vec d) :
    Fin k → Vec d := fun j ↦ latticePt (n j) (cellOf (n j) (u + r j))

/-- **The law of a decoration of the cell centres.** The mixture over the tiles `c` and the tuples `T`, with
weights `w T`, of the laws of `G (c_j)_j` (`c_j = 3^{l_+ + h} c + 3^{n_j} T_j`) is the image of `gnsplitU ⊗ P'`
under `(u, ω) ↦ G (cell centres of u + r_j) ω`, as soon as `gnsplitU` has the cell-tuple law `w`
(`gnsplitU_lintegral`). -/
private theorem gnsplit_mixture_eq {E Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω']
    (P' : Measure Ω') [SFinite P'] (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp) (w : GnTup d n (lp + h) → ℝ≥0∞) (G : (Fin k → Vec d) → Ω' → E)
    (hU : ∀ F : (Fin k → Vec d) → ℝ≥0∞, Measurable F →
      ∫⁻ U, F (gnsplitCentres n r U) ∂gnsplitU d lp h s =
        ((Nat.card (cellIndex d (lp + h) (s - 2)) : ℝ≥0∞))⁻¹ *
          ∑' c : cellIndex d (lp + h) (s - 2), ∑' T : GnTup d n (lp + h),
            w T * F fun j ↦ latticePt (lp + h) (c : Fin d → ℤ) + latticePt (n j) (T j : Fin d → ℤ))
    (hG : ∀ (c : cellIndex d (lp + h) (s - 2)) (T : GnTup d n (lp + h)),
      AEMeasurable (G fun j ↦ latticePt (lp + h) (c : Fin d → ℤ) + latticePt (n j) (T j : Fin d → ℤ)) P')
    (hG' : AEMeasurable (fun p : Vec d × Ω' ↦ G (gnsplitCentres n r p.1) p.2)
      ((gnsplitU d lp h s).prod P')) :
    ((Nat.card (cellIndex d (lp + h) (s - 2)) : ℝ≥0∞)⁻¹) •
      Measure.sum (fun c : cellIndex d (lp + h) (s - 2) ↦ Measure.sum fun T : GnTup d n (lp + h) ↦
        w T • P'.map (G fun j ↦
          latticePt (lp + h) (c : Fin d → ℤ) + latticePt (n j) (T j : Fin d → ℤ))) =
    ((gnsplitU d lp h s).prod P').map fun p ↦ G (gnsplitCentres n r p.1) p.2 := by
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_smul_measure, lintegral_sum_measure]
  simp_rw [lintegral_sum_measure, lintegral_smul_measure, lintegral_map' hF.aemeasurable (hG _ _)]
  rw [lintegral_map' hF.aemeasurable hG', lintegral_prod (fun p : Vec d × Ω' ↦ F (G (gnsplitCentres n r p.1) p.2))
    (hF.comp_aemeasurable hG')]
  set Ψ : (Fin k → Vec d) → ℝ≥0∞ := fun c ↦ ∫⁻ ω, F (G c ω) ∂P' with hΨ
  set Ψ' : (Fin k → Vec d) → ℝ≥0∞ := fun c ↦
    Ψ fun j ↦ latticePt (n j) (cellOf (n j) (c j)) with hΨ'
  have hmeas : Measurable Ψ' := by
    have : Measurable fun c : Fin k → Vec d ↦ fun j ↦ cellOf (n j) (c j) :=
      Measurable.of_eval fun j ↦ (gndesc_measurable_cellOf (n j)).comp (measurable_pi_apply j)
    exact (measurable_of_countable (fun z : Fin k → Fin d → ℤ ↦ Ψ fun j ↦ latticePt (n j) (z j))).comp this
  have hint : ∫⁻ u, ∫⁻ ω, F (G (gnsplitCentres n r u) ω) ∂P' ∂gnsplitU d lp h s =
      ∫⁻ u, Ψ' (gnsplitCentres n r u) ∂gnsplitU d lp h s := by
    refine lintegral_congr fun u ↦ ?_
    simp only [hΨ', hΨ, gnsplitCentres, gnsplit_cellOf_latticePt]
    rfl
  rw [hint, hU _ hmeas, smul_eq_mul]
  congr 1
  refine tsum_congr fun c ↦ tsum_congr fun T ↦ ?_
  simp only [smul_eq_mul]
  congr 1
  have hcell : ∀ j, cellOf (n j) (latticePt (lp + h) (c : Fin d → ℤ) + latticePt (n j) (T j : Fin d → ℤ)) =
      (3 ^ (lp + h - n j).toNat : ℤ) • (c : Fin d → ℤ) + (T j : Fin d → ℤ) := fun j ↦ by
    rw [gnsplit_cellOf_lattice_add (by linarith [hn j]), gnsplit_cellOf_latticePt]
  have hcent : (fun j ↦ latticePt (n j) (cellOf (n j)
      (latticePt (lp + h) (c : Fin d → ℤ) + latticePt (n j) (T j : Fin d → ℤ)))) =
      fun j ↦ latticePt (lp + h) (c : Fin d → ℤ) + latticePt (n j) (T j : Fin d → ℤ) :=
    funext fun j ↦ by rw [hcell, gn_latticePt_add (by linarith [hn j])]
  simp only [hΨ', hΨ, hcent]

/-- The points `u + r_j` of the starting point `U^♯` lie in `□_{s-2}` almost surely. -/
theorem gnsplitU_ae_mem (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp) (hs : lp + h ≤ s - 2) (j : Fin k) :
    ∀ᵐ u ∂gnsplitU d lp h s, u + r j ∈ cube (0 : Vec d) (s - 2) := by
  have hS : MeasurableSet {u : Vec d | u + r j ∉ cube (0 : Vec d) (s - 2)} :=
    (gnsplit_measurableSet_cube _ _).compl.preimage (measurable_id.add_const _)
  rw [ae_iff]
  change gnsplitU d lp h s {u | u + r j ∉ cube (0 : Vec d) (s - 2)} = 0
  simp only [gnsplitU, Measure.smul_apply, Measure.sum_apply _ hS, smul_eq_mul]
  refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun c ↦ ?_)
  rw [Measure.map_apply (measurable_const_add _) hS]
  refine measure_mono_null (t := (Metric.ball (0 : Vec d) (gnsplitCore lp h))ᶜ) (fun W hW ↦ ?_) ?_
  · intro hball
    apply hW
    have hn := gnsplit_norm_add_lt hball (hr j)
    have hc : (c : Fin d → ℤ) ∈ {y : Fin d → ℤ | cube (latticePt (lp + h) y) (lp + h) ⊆ cube 0 (s - 2)} := by
      rw [gndesc_cellIndex_eq (by omega)]; exact c.2
    refine hc ?_
    rw [gndesc_mem_cube_iff]
    intro i
    have h1 := (norm_le_pi_norm (W + r j) i).trans_lt hn
    rw [Real.norm_eq_abs] at h1
    simpa [add_assoc] using h1
  · simp [gnsplitNu, cond_apply measurableSet_ball]

/-- The first copy: `(u, (ω, ω')) ↦ (u, ω)` maps `μ ⊗ (P ⊗ Q)` to `μ ⊗ P`. -/
theorem gnsplit_map_fst {α Ω' Ω'' : Type*} [MeasurableSpace α] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure α} {P' : Measure Ω'} (Q : Measure Ω'') [IsProbabilityMeasure Q] [SFinite μ] [SFinite P'] :
    (μ.prod (P'.prod Q)).map (Prod.map id Prod.fst) = μ.prod P' := by
  rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, Measure.map_fst_prod]
  simp

/-- The second copy: `(u, (ω, ω')) ↦ (u, ω')` maps `μ ⊗ (Q ⊗ P)` to `μ ⊗ P`. -/
theorem gnsplit_map_snd {α Ω' Ω'' : Type*} [MeasurableSpace α] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure α} {P' : Measure Ω'} (Q : Measure Ω'') [IsProbabilityMeasure Q] [SFinite μ] [SFinite P'] :
    (μ.prod (Q.prod P')).map (Prod.map id Prod.snd) = μ.prod P' := by
  rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, Measure.map_snd_prod]
  simp

theorem gnsplit_ae_fst {α Ω' Ω'' E : Type*} [MeasurableSpace α] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    [MeasurableSpace E] {μ : Measure α} {P' : Measure Ω'} (Q : Measure Ω'') [IsProbabilityMeasure Q]
    [SFinite μ] [SFinite P'] {B : α × Ω' → E} (hB : AEMeasurable B (μ.prod P')) :
    AEMeasurable (fun p : α × (Ω' × Ω'') ↦ B (p.1, p.2.1)) (μ.prod (P'.prod Q)) :=
  ((gnsplit_map_fst (μ := μ) (P' := P') Q) ▸ hB).comp_measurable (measurable_id.prodMap measurable_fst)

theorem gnsplit_ae_snd {α Ω' Ω'' E : Type*} [MeasurableSpace α] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    [MeasurableSpace E] {μ : Measure α} {P' : Measure Ω'} (Q : Measure Ω'') [IsProbabilityMeasure Q]
    [SFinite μ] [SFinite P'] {B : α × Ω' → E} (hB : AEMeasurable B (μ.prod P')) :
    AEMeasurable (fun p : α × (Ω'' × Ω') ↦ B (p.1, p.2.2)) (μ.prod (Q.prod P')) :=
  ((gnsplit_map_snd (μ := μ) (P' := P') Q) ▸ hB).comp_measurable (measurable_id.prodMap measurable_snd)

/-- Every cell of a tile of `□_{s-2}` lies in `□_s`, so its cell matrix is a.e. measurable. -/
private theorem gn_cell_subset {c T : Fin d → ℤ} {nj : ℤ} (hs : lp + h ≤ s - 2) (hnj : nj ≤ lp + h)
    (hc : c ∈ cellIndex d (lp + h) (s - 2)) (hT : T ∈ cellIndex d nj (lp + h)) :
    cube (latticePt (lp + h) c + latticePt nj T) nj ⊆ cube (0 : Vec d) s := by
  rw [← gndesc_cellIndex_eq hs] at hc
  rw [← gndesc_cellIndex_eq hnj] at hT
  intro p hp
  have hp1 : p - latticePt (lp + h) c ∈ cube (latticePt nj T) nj := by
    rw [gndesc_mem_cube_iff] at hp ⊢
    intro i; simpa [sub_sub] using hp i
  have hp3 : p ∈ cube (latticePt (lp + h) c) (lp + h) := by
    have hp2 := hT hp1
    rw [gndesc_mem_cube_iff] at hp2 ⊢
    intro i; simpa using hp2 i
  exact gnsplit_cube_mono (by omega) (hc hp3)

variable [NeZero d]

private theorem gn_aemeasurable_cell (M : ABKModel d) (hn : ∀ j, n j ≤ lp) (hh : 1 ≤ h)
    (hs : lp + h ≤ s - 2) (c : cellIndex d (lp + h) (s - 2)) (T : GnTup d n (lp + h)) (j : Fin k) :
    AEMeasurable (cubeMatrix M.nu_pos s 0 (cube (latticePt (lp + h) (c : Fin d → ℤ) +
      latticePt (n j) (T j : Fin d → ℤ)) (n j))) M.P.toMeasure :=
  gndesc_aemeasurable_cubeMatrix M s 0 (gnsplit_measurableSet_cube _ _)
    (gn_cell_subset hs (by linarith [hn j]) c.2 (T j).2)

/-- The cell tuple is a.e. measurable in `(u, ω)` under the law of `U^♯`. -/
theorem gnsplit_aemeasurable_U (M : ABKModel d) (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp)
    (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp) (hs : lp + h + 2 ≤ s) :
    AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦ gnsplitB M s n r p.1 p.2)
      ((gnsplitU d lp h s).prod M.P.toMeasure) := by
  have hs' : lp + h ≤ s - 2 := by omega
  have := gnsplitU_isProbabilityMeasure (d := d) hh hs'
  exact gnsplitB_aemeasurable M (fun j ↦ by linarith [hn j]) r (gnsplitU d lp h s)
    fun j ↦ gnsplitU_ae_mem hr hs' j

/-- **`designLaw` is the law of the normalized cell tuple at `U^♯`** (`06:76`). -/
theorem gnsplit_designLaw_eq (M : ABKModel d) (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp)
    (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp) (hs : lp + h + 2 ≤ s) :
    designLaw M (gnsplitDesign hh hn hr) s hs =
      ((gnsplitU d lp h s).prod M.P.toMeasure).map fun p j ↦
        (meanFactor M s)⁻¹ • gnsplitB M s n r p.1 p.2 j := by
  have hs' : lp + h ≤ s - 2 := by omega
  have := gnsplitU_isProbabilityMeasure (d := d) hh hs'
  have hB := gnsplit_aemeasurable_U M hh hn hr hs
  exact gnsplit_mixture_eq (r := r) (s := s) M.P.toMeasure hh hn (gnsplitDesign hh hn hr).law
    (fun c ω j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0 (cube (c j) (n j)) ω)
    (fun F hF ↦ gnsplitU_lintegral hh hn hr hF)
    (fun c T ↦ aemeasurable_pi_iff.2 fun j ↦ (gn_aemeasurable_cell M hn hh hs' c T j).const_smul (meanFactor M s)⁻¹)
    (hB.const_smul (meanFactor M s)⁻¹ : AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦
      (meanFactor M s)⁻¹ • gnsplitB M s n r p.1 p.2) _)

/-- **`designPairLaw` is the law of the pair of normalized cell tuples at `U^♯`** (two independent copies of
the shells; `06:76`). -/
theorem gnsplit_designPairLaw_eq (M : ABKModel d) (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp)
    (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp) (hs : lp + h + 2 ≤ s) :
    designPairLaw M (gnsplitDesign hh hn hr) s hs =
      ((gnsplitU d lp h s).prod (M.P.toMeasure.prod M.P.toMeasure)).map fun p ↦
        ((fun j ↦ (meanFactor M s)⁻¹ • gnsplitB M s n r p.1 p.2.1 j),
          (fun j ↦ (meanFactor M s)⁻¹ • gnsplitB M s n r p.1 p.2.2 j)) := by
  have hs' : lp + h ≤ s - 2 := by omega
  have := gnsplitU_isProbabilityMeasure (d := d) hh hs'
  have hB := gnsplit_aemeasurable_U M hh hn hr hs
  have h1 := (gnsplit_ae_fst M.P.toMeasure hB).const_smul (meanFactor M s)⁻¹
  have h2 := (gnsplit_ae_snd M.P.toMeasure hB).const_smul (meanFactor M s)⁻¹
  exact gnsplit_mixture_eq (r := r) (s := s) (M.P.toMeasure.prod M.P.toMeasure) hh hn
    (gnsplitDesign hh hn hr).law
    (fun c ω ↦ ((fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0 (cube (c j) (n j)) ω.1),
      (fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0 (cube (c j) (n j)) ω.2)))
    (fun F hF ↦ gnsplitU_lintegral hh hn hr hF)
    (fun c T ↦ ((aemeasurable_pi_iff.2 fun j ↦
      (gn_aemeasurable_cell M hn hh hs' c T j).const_smul (meanFactor M s)⁻¹).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).prodMk
      ((aemeasurable_pi_iff.2 fun j ↦
      (gn_aemeasurable_cell M hn hh hs' c T j).const_smul (meanFactor M s)⁻¹).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))
    (h1.prodMk h2)

end IntermittentField
