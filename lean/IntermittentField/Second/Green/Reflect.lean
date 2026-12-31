module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import AnomalousScaling.Frozen.Defs.cube

/-! # Odd reflection across the faces of the unit cube

`sections/10-second.tex:69` (Lemma 13.2(i)). The cube `Q = (-3/2, 3/2)^d` is, up to a null set, the union of
the `3^d` translates of `D = (-1/2, 1/2)^d`; the cell `α` is the image of `D` under the reflection
`sgref_map α`, an involution of `ℝ^d`. `sgref_ext c u` is `c α · u ∘ sgref_map α` on the cell `α`.
-/

public section

open MeasureTheory SpontaneousStochasticity Homogenization Set
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The slope of the reflection in one coordinate: `+1` in the central cell, `-1` in the two others. -/
@[expose] def sgref_sg (k : Fin 3) : ℝ := if k = 1 then 1 else -1

/-- The centre of the cell in one coordinate: `-1, 0, 1`. -/
@[expose] def sgref_sh (k : Fin 3) : ℝ := (k : ℝ) - 1

/-- The reflection mapping `D` onto the cell `α` (and the cell `α` onto `D`). -/
@[expose] def sgref_map (α : Fin d → Fin 3) (y : Vec d) : Vec d :=
  fun i => sgref_sh (α i) + sgref_sg (α i) * y i

/-- The orientation of the cell `α`. -/
@[expose] def sgref_sign (α : Fin d → Fin 3) : ℝ := ∏ i, sgref_sg (α i)

/-- The cell `α`. -/
abbrev sgref_cell (α : Fin d → Fin 3) : Set (Vec d) := openCube (fun i => sgref_sh (α i)) 1

/-- The function equal to `c α · u ∘ sgref_map α` on the cell `α`. -/
@[expose] noncomputable def sgref_ext (c : (Fin d → Fin 3) → ℝ) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ α, (sgref_cell α).indicator (fun x => c α * u (sgref_map α x)) x

theorem sgref_sg_mul_self (k : Fin 3) : sgref_sg k * sgref_sg k = 1 := by
  unfold sgref_sg; split <;> norm_num

theorem sgref_abs_sg (k : Fin 3) : |sgref_sg k| = 1 := by
  unfold sgref_sg; split <;> norm_num

theorem sgref_abs_sign (α : Fin d → Fin 3) : |sgref_sign α| = 1 := by
  simp [sgref_sign, Finset.abs_prod, sgref_abs_sg]

private theorem sgref_sh_cases (k : Fin 3) :
    (sgref_sh k = 0 ∧ sgref_sg k = 1) ∨ ((sgref_sh k = -1 ∨ sgref_sh k = 1) ∧ sgref_sg k = -1) := by
  fin_cases k <;> norm_num [sgref_sh, sgref_sg]

theorem sgref_map_involutive (α : Fin d → Fin 3) : Function.Involutive (sgref_map α) := by
  intro y
  funext i
  simp only [sgref_map]
  rcases sgref_sh_cases (α i) with ⟨h, h'⟩ | ⟨-, h'⟩
  · rw [h, h']; ring
  · rw [h']; ring

theorem sgref_measurableSet (z : Vec d) (r : ℝ) : MeasurableSet (openCube z r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private theorem sgref_mem_openCube {z : Vec d} {r : ℝ} {x : Vec d} :
    x ∈ openCube z r ↔ ∀ i, |x i - z i| < r / 2 := by
  simp only [openCube, mem_univ_pi, mem_Ioo, abs_lt]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

theorem sgref_map_mem_cell (α : Fin d → Fin 3) (y : Vec d) :
    sgref_map α y ∈ sgref_cell α ↔ y ∈ openCube (0 : Vec d) 1 := by
  simp only [sgref_mem_openCube, sgref_map, add_sub_cancel_left, abs_mul, sgref_abs_sg, one_mul,
    Pi.zero_apply, sub_zero]

theorem sgref_cell_subset (α : Fin d → Fin 3) : sgref_cell α ⊆ openCube (0 : Vec d) 3 := by
  intro x hx
  rw [sgref_mem_openCube] at hx ⊢
  intro i
  have h := abs_lt.1 (hx i)
  rw [Pi.zero_apply, sub_zero, abs_lt]
  rcases sgref_sh_cases (α i) with ⟨h0, -⟩ | ⟨h1 | h1, -⟩
  all_goals constructor <;> linarith [h.1, h.2]

theorem sgref_disjoint : Pairwise (Function.onFun Disjoint (sgref_cell (d := d))) := by
  intro α β hαβ
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hαβ
  refine disjoint_left.2 fun x hx hx' => ?_
  have h := abs_lt.1 (sgref_mem_openCube.1 hx i)
  have h' := abs_lt.1 (sgref_mem_openCube.1 hx' i)
  have hk : ∀ a b : Fin 3, a ≠ b → 1 ≤ |sgref_sh a - sgref_sh b| := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [sgref_sh]
  have h1 := hk _ _ hi
  have h2 : |sgref_sh (α i) - sgref_sh (β i)| < 1 := by
    rw [abs_lt]; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  linarith

theorem sgref_ext_of_mem_cell (c : (Fin d → Fin 3) → ℝ) (u : Vec d → ℝ) {α : Fin d → Fin 3}
    {x : Vec d} (hx : x ∈ sgref_cell α) : sgref_ext c u x = c α * u (sgref_map α x) := by
  rw [sgref_ext, Finset.sum_eq_single α, indicator_of_mem hx]
  · exact fun β _ hβ => indicator_of_notMem
      (fun h => disjoint_left.1 (sgref_disjoint hβ) h hx) _
  · exact fun h => absurd (Finset.mem_univ α) h

/-- The extension in the cell `α`, read on `D`. -/
theorem sgref_ext_apply (c : (Fin d → Fin 3) → ℝ) (u : Vec d → ℝ) (α : Fin d → Fin 3) {y : Vec d}
    (hy : y ∈ openCube (0 : Vec d) 1) : sgref_ext c u (sgref_map α y) = c α * u y := by
  rw [sgref_ext_of_mem_cell c u ((sgref_map_mem_cell α y).2 hy), sgref_map_involutive α y]

/-- The central cell: `sgref_map` is the identity and the extension is `c · u`. -/
theorem sgref_map_one : sgref_map (fun _ : Fin d => 1) = id := by
  funext y i
  simp [sgref_map, sgref_sh, sgref_sg]

theorem sgref_sign_one : sgref_sign (fun _ : Fin d => 1) = 1 := by
  simp [sgref_sign, sgref_sg]

theorem sgref_measurePreserving (α : Fin d → Fin 3) :
    MeasurePreserving (sgref_map α) (volume : Measure (Vec d)) volume := by
  refine volume_preserving_pi (f := fun i t => sgref_sh (α i) + sgref_sg (α i) * t) fun i => ?_
  rcases sgref_sh_cases (α i) with ⟨-, h⟩ | ⟨-, h⟩
  · simp only [h, one_mul]; exact measurePreserving_add_left volume _
  · simp only [h, neg_one_mul, ← sub_eq_add_neg]; exact Measure.measurePreserving_sub_left volume _

theorem sgref_map_embedding (α : Fin d → Fin 3) : MeasurableEmbedding (sgref_map α) :=
  (MeasurableEquiv.ofInvolutive _ (sgref_map_involutive α)
    (sgref_measurePreserving α).measurable).measurableEmbedding

private theorem sgref_preimage_cell (α : Fin d → Fin 3) :
    sgref_map α ⁻¹' sgref_cell α = openCube (0 : Vec d) 1 :=
  Set.ext fun y => sgref_map_mem_cell α y

private theorem sgref_setIntegral_cell (α : Fin d → Fin 3) (h : Vec d → ℝ) :
    ∫ x in sgref_cell α, h x = ∫ y in openCube (0 : Vec d) 1, h (sgref_map α y) := by
  rw [← sgref_preimage_cell α]
  exact ((sgref_measurePreserving α).setIntegral_preimage_emb (sgref_map_embedding α) h _).symm

private theorem sgref_ae_union :
    (⋃ α, sgref_cell α) =ᵐ[(volume : Measure (Vec d))] openCube (0 : Vec d) 3 := by
  have hnull : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i, x i ≠ -(1 / 2) ∧ x i ≠ 1 / 2 := by
    refine ae_all_iff.2 fun i => ?_
    have h : ∀ c : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), x i ≠ c := fun c =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => (volume : Measure ℝ)) i).ae
        (Measure.ae_ne volume c)
    exact (h _).and (h _)
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hnull] with x hx
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ?_⟩
  · obtain ⟨α, hα⟩ := mem_iUnion.1 h
    exact sgref_cell_subset α hα
  have key : ∀ i, ∃ k : Fin 3, |x i - sgref_sh k| < 1 / 2 := by
    intro i
    have h3 := abs_lt.1 (sgref_mem_openCube.1 h i)
    rw [Pi.zero_apply, sub_zero] at h3
    rcases lt_or_gt_of_ne (hx i).1 with h1 | h1
    · exact ⟨0, by norm_num [sgref_sh, abs_lt]; constructor <;> linarith [h3.1]⟩
    rcases lt_or_gt_of_ne (hx i).2 with h2 | h2
    · exact ⟨1, by norm_num [sgref_sh, abs_lt]; constructor <;> linarith⟩
    · exact ⟨2, by norm_num [sgref_sh, abs_lt]; constructor <;> linarith [h3.2]⟩
  choose α hα using key
  exact ⟨α, sgref_mem_openCube.2 hα⟩

/-- Change of variables over the `3^d` cells. -/
theorem sgref_integral {h : Vec d → ℝ} (hh : IntegrableOn h (openCube (0 : Vec d) 3)) :
    ∫ x in openCube (0 : Vec d) 3, h x =
      ∑ α, ∫ y in openCube (0 : Vec d) 1, h (sgref_map α y) := by
  rw [← setIntegral_congr_set sgref_ae_union, integral_iUnion_fintype
    (fun α => sgref_measurableSet _ _) sgref_disjoint
    (fun α => hh.mono_set (sgref_cell_subset α))]
  exact Finset.sum_congr rfl fun α _ => sgref_setIntegral_cell α h

theorem sgref_integrable (c : (Fin d → Fin 3) → ℝ) {u : Vec d → ℝ}
    (hu : IntegrableOn u (openCube (0 : Vec d) 1)) : Integrable (sgref_ext c u) := by
  refine integrable_finsetSum _ fun α _ =>
    (integrable_indicator_iff (sgref_measurableSet _ _)).2 ?_
  refine Integrable.const_mul (?_ : IntegrableOn (fun x => u (sgref_map α x)) (sgref_cell α)) _
  refine ((sgref_measurePreserving α).integrableOn_comp_preimage (sgref_map_embedding α)).1 ?_
  rw [sgref_preimage_cell]
  refine hu.congr_fun (fun y _ => ?_) (sgref_measurableSet _ _)
  simp only [Function.comp_apply, sgref_map_involutive α y]

/-- Pairing an extension with a test function folds the test function back to `D`. -/
theorem sgref_integral_mul (c : (Fin d → Fin 3) → ℝ) {u ψ : Vec d → ℝ}
    (hu : IntegrableOn u (openCube (0 : Vec d) 1)) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ x in openCube (0 : Vec d) 3, sgref_ext c u x * ψ x =
      ∫ y in openCube (0 : Vec d) 1, u y * ∑ α, c α * ψ (sgref_map α y) := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
  have hint : Integrable (fun x => sgref_ext c u x * ψ x) :=
    (sgref_integrable c hu).mul_bdd hψ.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have hterm : ∀ α, IntegrableOn (fun y => u y * (c α * ψ (sgref_map α y)))
      (openCube (0 : Vec d) 1) := fun α => by
    refine hu.mul_bdd (c := ‖c α‖ * M) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (continuous_const.mul (hψ.comp (continuous_pi fun i => by
        unfold sgref_map; fun_prop))).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  rw [sgref_integral hint.integrableOn]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun α _ => hterm α]
  refine Finset.sum_congr rfl fun α _ => ?_
  refine setIntegral_congr_fun (sgref_measurableSet _ _) fun y hy => ?_
  simp only [sgref_ext_apply c u α hy]
  ring

/-- The `L¹(Q)` norm of an extension with unit coefficients. -/
theorem sgref_integral_abs {c : (Fin d → Fin 3) → ℝ} (hc : ∀ α, |c α| = 1) {u : Vec d → ℝ}
    (hu : IntegrableOn u (openCube (0 : Vec d) 1)) :
    ∫ x in openCube (0 : Vec d) 3, |sgref_ext c u x| =
      (3 : ℝ) ^ d * ∫ y in openCube (0 : Vec d) 1, |u y| := by
  rw [sgref_integral (sgref_integrable c hu).abs.integrableOn]
  have h : ∀ α, ∫ y in openCube (0 : Vec d) 1, |sgref_ext c u (sgref_map α y)| =
      ∫ y in openCube (0 : Vec d) 1, |u y| := fun α =>
    setIntegral_congr_fun (sgref_measurableSet _ _) fun y hy => by
      simp only [sgref_ext_apply c u α hy, abs_mul, hc, one_mul]
  simp [h]

/-- A finite combination of reflected test functions is a test function. -/
theorem sgref_fold {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (c : (Fin d → Fin 3) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ α, c α * φ (sgref_map α y)) ∧
      HasCompactSupport (fun y => ∑ α, c α * φ (sgref_map α y)) ∧
      ∀ y k, fderiv ℝ (fun y => ∑ α, c α * φ (sgref_map α y)) y (basisVec k) =
        ∑ α, c α * sgref_sg (α k) * fderiv ℝ φ (sgref_map α y) (basisVec k) := by
  have hm : ∀ α : Fin d → Fin 3, ContDiff ℝ (⊤ : ℕ∞) (sgref_map α) := fun α =>
    contDiff_pi.2 fun i => contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i))
  have ht : ∀ α : Fin d → Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y => φ (sgref_map α y)) := fun α =>
    hφ.comp (hm α)
  have htc : ∀ α : Fin d → Fin 3, HasCompactSupport (fun y => φ (sgref_map α y)) := fun α =>
    hc.comp_homeomorph { toEquiv := (sgref_map_involutive α).toPerm _
                         continuous_toFun := (hm α).continuous
                         continuous_invFun := (hm α).continuous }
  refine ⟨ContDiff.sum fun α _ => contDiff_const.mul (ht α), ?_, fun y k => ?_⟩
  · rw [show (fun y => ∑ α, c α * φ (sgref_map α y)) = ∑ α, fun y => c α * φ (sgref_map α y) from
      funext fun y => by rw [Finset.sum_apply]]
    exact Finset.sum_induction _ HasCompactSupport (fun _ _ h h' => h.add h')
      HasCompactSupport.zero fun α _ => (htc α).mul_left
  rw [fderiv_fun_sum fun α _ => ((ht α).differentiable (by norm_num) y).const_mul _,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  let L : Vec d →L[ℝ] Vec d :=
    ContinuousLinearMap.pi fun i => sgref_sg (α i) • ContinuousLinearMap.proj i
  have hmap : HasFDerivAt (sgref_map α) L y :=
    hasFDerivAt_pi.2 fun i => ((hasFDerivAt_apply i y).const_mul _).const_add _
  have hL : L (basisVec k) = sgref_sg (α k) • basisVec k := by
    funext i
    by_cases h : i = k
    · subst h; simp [L]
    · simp [L, basisVec, Pi.single_eq_of_ne h]
  have e := ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp y hmap).fderiv
  rw [Function.comp_def] at e
  rw [fderiv_const_mul ((ht α).differentiable (by norm_num) y), smul_apply, e,
    ContinuousLinearMap.comp_apply, hL, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

end IntermittentField
