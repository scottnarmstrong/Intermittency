module

public import IntermittentField.Genealogy.Split.Basic
public import IntermittentField.Genealogy.Descent.Moment
import IntermittentField.Genealogy.Descent.Point
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average

/-! # Second moments of the cell tuple at a random point (Lemma 9.1(1) with the factor `K`, `06:17,34`)

If the point law `μ` has density at most `K |□_{s-2}|⁻¹` then `E ‖𝔹_{□_s,Q_i}‖²` is at most `K C` for each mark:
`gnsplit_moment`. This is the moment bound that makes the cell tuples tight in Step 5. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- The elementwise norm squared of a tuple of matrices is at most the sum of the Frobenius norms squared. -/
theorem gnsplit_norm_sq_le {k : ℕ} (B : Fin k → Mat d) :
    ‖B‖ ^ 2 ≤ ∑ i, matInner (B i) (B i) := by
  set S := ∑ i, matInner (B i) (B i) with hS
  have hent : ∀ i a b, (B i a b) ^ 2 ≤ S := fun i a b ↦ by
    have h1 : (B i a b) ^ 2 ≤ ∑ b', (B i a b') ^ 2 :=
      Finset.single_le_sum (f := fun b' ↦ (B i a b') ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b', (B i a b') ^ 2 ≤ ∑ a', ∑ b', (B i a' b') ^ 2 :=
      Finset.single_le_sum (f := fun a' ↦ ∑ b', (B i a' b') ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have h3 : ∑ a', ∑ b', (B i a' b') ^ 2 = matInner (B i) (B i) := by
      simp only [FirstOrder.dec_matInner_eq, sq]
    have h4 : matInner (B i) (B i) ≤ S :=
      Finset.single_le_sum (f := fun i ↦ matInner (B i) (B i))
        (fun j _ ↦ by simp only [FirstOrder.dec_matInner_eq]; exact Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by
    simp only [FirstOrder.dec_matInner_eq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hn : ‖B‖ ≤ Real.sqrt S := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
    refine (Matrix.norm_le_iff (Real.sqrt_nonneg _)).2 fun a b ↦ ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (hent i a b)
  calc ‖B‖ ^ 2 ≤ Real.sqrt S ^ 2 := by gcongr
    _ = S := Real.sq_sqrt hS0

/-- Translating a law which has density at most `c` on `□_k` and puts `u + r` in `□_k` almost surely gives a law
with density at most `c` on `□_k`. -/
theorem gnsplit_map_add_le {μ : Measure (Vec d)} {c : ℝ≥0∞} {k : ℤ} (r : Vec d)
    (hdens : μ ≤ c • volume.restrict (cube (0 : Vec d) k)) (hr : ∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) k) :
    μ.map (· + r) ≤ c • volume.restrict (cube (0 : Vec d) k) := by
  refine Measure.le_intro fun A hA _ ↦ ?_
  have hf : Measurable fun u : Vec d ↦ u + r := measurable_id.add_const r
  have hC := gnsplit_measurableSet_cube (0 : Vec d) k
  rw [Measure.map_apply hf hA]
  have h1 : μ ((· + r) ⁻¹' A) = μ ((· + r) ⁻¹' (A ∩ cube 0 k)) := by
    refine measure_congr ?_
    filter_upwards [hr] with u hu
    simp [hu]
  rw [h1]
  refine (hdens _).trans ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hf (hA.inter hC)), Measure.restrict_apply (hA)]
  refine mul_le_mul_right ?_ c
  calc volume (((· + r) ⁻¹' (A ∩ cube 0 k)) ∩ cube 0 k) ≤ volume ((· + r) ⁻¹' (A ∩ cube 0 k)) :=
        measure_mono Set.inter_subset_left
    _ = volume (A ∩ cube 0 k) := measure_preimage_add_right _ _ _
    _ = _ := rfl

/-- **Second moments of the cell tuple.** Under a point law with density at most `K |□_{s-2}|⁻¹`, independent
of the shells, `E ‖𝔹_{□_s,Q_i}‖² ≤ K k C` for the tuple of `k` cells, when the heights are at most `T` and the
molecular ratios at most `R` (the constants are those of `gndesc_moment`). -/
theorem gnsplit_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T : ℝ) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (k : ℕ) (n : Fin k → ℤ) (s : ℤ), (∀ i, n i ≤ s - 2) →
    (∀ i, molecularRatio M.nu γ cstar (n i + 2) ≤ R) → (∀ i, height M.nu γ cstar s (n i) ≤ T) →
    ∀ K : ℝ, 0 ≤ K → ∀ μ : Measure (Vec d), IsProbabilityMeasure μ →
    μ ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) (s - 2))) • volume.restrict (cube (0 : Vec d) (s - 2)) →
    ∀ r : Fin k → Vec d, (∀ i, ∀ᵐ u ∂μ, u + r i ∈ cube (0 : Vec d) (s - 2)) →
      haveI := neZero_of_model M
      ∫⁻ p, ENNReal.ofReal (‖gnsplitB M s n r p.1 p.2‖ ^ 2) ∂μ.prod M.P.toMeasure ≤
        ENNReal.ofReal (k * (K * C)) := by
  obtain ⟨Hstar, hH, C, γ₀, hγ₀, h⟩ := gndesc_moment d hd cstar hcstar κ hκ T 2 le_rfl
  refine ⟨Hstar, hH, C, γ₀, hγ₀, fun R hR γ hγ hγγ₀ hblock M hM hRot k n s hn hmol hT K hK μ _ hdens r hr ↦ ?_⟩
  have := neZero_of_model M
  set P := μ.prod M.P.toMeasure with hP
  have hB := gnsplitB_aemeasurable M hn r μ hr
  have hmeas : ∀ i, AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦
      ENNReal.ofReal (matInner (gnsplitB M s n r p.1 p.2 i) (gnsplitB M s n r p.1 p.2 i))) P :=
    fun i ↦ by
      have h1 : Measurable fun B : Fin k → Mat d ↦ matInner (B i) (B i) := by
        simp only [FirstOrder.dec_matInner_eq]; fun_prop
      exact (h1.ennreal_ofReal.comp_aemeasurable hB)
  have hterm : ∀ i, ∫⁻ p, ENNReal.ofReal (matInner (gnsplitB M s n r p.1 p.2 i)
      (gnsplitB M s n r p.1 p.2 i)) ∂P ≤ ENNReal.ofReal (K * C) := fun i ↦ by
    classical
    have hnk := hn i
    have hmom := h R hR γ hγ hγγ₀ hblock M hM hRot (n i) s hnk (hmol i) (hT i)
    simp only [div_self (two_ne_zero' ℝ), Real.rpow_one] at hmom
    set Psh := M.P.toMeasure
    set cm : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun y ω ↦
      cubeMatrix M.nu_pos s 0 (cube (latticePt (n i) y) (n i)) ω with hcm
    set F : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ω ↦
      if y ∈ cellIndex d (n i) (s - 2) then matInner (cm y ω) (cm y ω) else 0 with hF
    have hPmap : P.map Prod.snd = Psh := by rw [hP, Measure.map_snd_prod]; simp
    have hBm : ∀ y : cellIndex d (n i) (s - 2), AEMeasurable (cm y) Psh := fun y ↦ by
      obtain ⟨hm, hsub⟩ := gndesc_cell_subset (x := 0) (y := (y : Fin d → ℤ)) (by omega : n i + 2 ≤ s) (by simp [y.2])
      have hz0 : latticePt (n i) (0 : Fin d → ℤ) = 0 := by ext j; simp [latticePt]
      rw [hz0] at hsub
      exact gndesc_aemeasurable_cubeMatrix M s 0 hm hsub
    have hmi : ∀ y : cellIndex d (n i) (s - 2), AEMeasurable (fun ω ↦ matInner (cm y ω) (cm y ω)) Psh :=
      fun y ↦ by
        have h1 : Measurable fun B : Mat d ↦ matInner B B := by
          simp only [FirstOrder.dec_matInner_eq]; fun_prop
        exact h1.comp_aemeasurable (hBm y)
    have hFm : ∀ y, AEMeasurable (F y) (P.map Prod.snd) := fun y ↦ by
      rw [hPmap]
      by_cases hy : y ∈ cellIndex d (n i) (s - 2)
      · simpa only [hF, hy, ite_true] using hmi ⟨y, hy⟩
      · simpa only [hF, hy, ite_false] using aemeasurable_const
    have hF0 : ∀ y ω, 0 ≤ F y ω := fun y ω ↦ by
      simp only [hF]; split_ifs
      · simp only [FirstOrder.dec_matInner_eq]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      · exact le_rfl
    have hx : Measurable fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r i :=
      measurable_fst.add_const _
    have hind : IndepFun (fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r i) Prod.snd P :=
      indepFun_prod (X := fun u : Vec d ↦ u + r i) (Y := fun ω : ℤ → ShellField d ↦ ω)
        (measurable_id.add_const _) measurable_id
    have hmapx : P.map (fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r i) = μ.map (· + r i) := by
      rw [show (fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r i) = (· + r i) ∘ Prod.fst from rfl,
        ← Measure.map_map (g := fun u : Vec d ↦ u + r i) (measurable_id.add_const _) measurable_fst, hP,
        Measure.map_fst_prod]
      simp
    have hdens' : P.map (fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r i) ≤
        (ENNReal.ofReal K / volume (cube (0 : Vec d) (s - 2))) • volume.restrict (cube (0 : Vec d) (s - 2)) := by
      rw [hmapx]; exact gnsplit_map_add_le (r i) hdens (hr i)
    have key := gndesc_lintegral_point hx measurable_snd hind hK hnk hdens' F hFm hF0
    have hae : ∀ᵐ p ∂P, p.1 + r i ∈ cube (0 : Vec d) (s - 2) :=
      Measure.quasiMeasurePreserving_fst.ae (hr i)
    have hL : ∫⁻ p, ENNReal.ofReal (matInner (gnsplitB M s n r p.1 p.2 i) (gnsplitB M s n r p.1 p.2 i)) ∂P ≤
        ∫⁻ p, ENNReal.ofReal (F (cellOf (n i) (p.1 + r i)) p.2) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with p hp
      have hc := gndesc_cellOf_mem hnk hp
      simp only [hF, hc, ite_true, gnsplitB, hcm, le_refl]
    refine hL.trans (key.trans ?_)
    have hcA : ∀ ω, cellAvg (cellIndex d (n i) (s - 2)) (fun y ↦ F y ω) =
        cellAvg (cellIndex d (n i) (s - 2)) fun y ↦ matInner (cm y ω) (cm y ω) := fun ω ↦ by
      congr 1; funext y; simp only [hF, y.2, ite_true]
    have hg : AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (n i) (s - 2)) fun y ↦
        matInner (cm y ω) (cm y ω))) Psh :=
      (gndesc_aemeasurable_cellAvg (finite_cellIndex d (n i) (s - 2)) hmi).ennreal_ofReal
    have hP' : ∫⁻ p, ENNReal.ofReal (cellAvg (cellIndex d (n i) (s - 2)) fun y ↦ F y p.2) ∂P =
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n i) (s - 2)) fun y ↦
          matInner (cm y ω) (cm y ω)) ∂Psh := by
      simp only [hcA]
      calc _ = ∫⁻ ω, _ ∂(P.map Prod.snd) :=
            (lintegral_map' (by rwa [hPmap]) measurable_snd.aemeasurable).symm
        _ = _ := by rw [hPmap]
    rw [hP', ENNReal.ofReal_mul hK]
    exact mul_le_mul_right hmom _
  calc ∫⁻ p, ENNReal.ofReal (‖gnsplitB M s n r p.1 p.2‖ ^ 2) ∂P
      ≤ ∫⁻ p, ∑ i, ENNReal.ofReal (matInner (gnsplitB M s n r p.1 p.2 i) (gnsplitB M s n r p.1 p.2 i)) ∂P := by
        refine lintegral_mono fun p ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
          simp only [FirstOrder.dec_matInner_eq]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _]
        exact ENNReal.ofReal_le_ofReal (gnsplit_norm_sq_le _)
    _ = ∑ i, ∫⁻ p, ENNReal.ofReal (matInner (gnsplitB M s n r p.1 p.2 i) (gnsplitB M s n r p.1 p.2 i)) ∂P :=
        lintegral_finsetSum' _ fun i _ ↦ hmeas i
    _ ≤ ∑ _i : Fin k, ENNReal.ofReal (K * C) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ENNReal.ofReal (k * (K * C)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end IntermittentField
