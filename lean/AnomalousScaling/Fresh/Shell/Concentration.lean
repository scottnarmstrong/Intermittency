module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Common.SubGaussian.Basic
import AnomalousScaling.Common.SubGaussian.Lemma
import AnomalousScaling.Model.Core.Cubes
import AnomalousScaling.Prelim.Shell.Concentration
import AnomalousScaling.Prelim.Shell.ScaleLaw
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.Floor

/-!
# Concentration of a pairing with one shell

AZ (e.fr.conc), `06-fresh.tex:28–34`: for `χ ∈ L²(ℝᵈ; ℝᵈˣᵈ)` vanishing outside a bounded set,
`‖∫ ⟨χ, j_k⟩‖_{ψ₂} ≤ C 3^{γk} 3^{kd/2} ‖χ‖_{L²}`. The integral is split over the cells
`z + □_k`, `z ∈ 3ᵏℤᵈ`, which are summed by Lemma 5.9(b).
-/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

variable {d : ℕ}

/-- The pairing `∫ ⟨χ, j⟩` of a matrix field with a shell field. -/
@[expose] noncomputable def shellPairing (χ : Fin d → Fin d → Vec d → ℝ) (j : ShellField d) : ℝ :=
  ∫ x, ∑ i, ∑ l, χ i l x * j x i l

private theorem continuous_shell_eval :
    Continuous fun p : ShellField d × Vec d ↦ p.1 p.2 :=
  ContinuousEval.continuous_eval.comp
    ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)

theorem integrable_shellPairing {χ : Fin d → Fin d → Vec d → ℝ}
    (hχ : ∀ i l, MemLp (χ i l) 2 volume) {S : Set (Vec d)} (hS : Bornology.IsBounded S)
    (h0 : ∀ i l, ∀ x ∉ S, χ i l x = 0) (j : ShellField d) (i l : Fin d) :
    Integrable fun x ↦ χ i l x * j x i l := by
  have hK := hS.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (closure S)) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hc : Continuous fun x ↦ j x i l :=
    (continuous_apply l).comp ((continuous_apply i).comp j.1.1.continuous)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have h : IntegrableOn (fun x ↦ χ i l x * j x i l) (closure S) :=
    (((hχ i l).restrict _).integrable one_le_two).mul_bdd hc.aestronglyMeasurable
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet hB)
  exact h.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
    rw [h0 i l x fun hs ↦ hx (subset_closure hs), zero_mul]

theorem measurable_shellPairing {χ : Fin d → Fin d → Vec d → ℝ}
    (hχ : ∀ i l, MemLp (χ i l) 2 volume) :
    Measurable (shellPairing χ) := by
  let χ' (i l : Fin d) := (hχ i l).aestronglyMeasurable.mk (χ i l)
  have he : shellPairing χ = fun j : ShellField d ↦ ∫ x, ∑ i, ∑ l, χ' i l x * j x i l := by
    funext j
    refine integral_congr_ae ?_
    have h : ∀ᵐ x : Vec d, ∀ i l, χ i l x = χ' i l x :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun l ↦ (hχ i l).aestronglyMeasurable.ae_eq_mk
    filter_upwards [h] with x hx
    simp only [hx]
  rw [he]
  have hm : Measurable fun p : ShellField d × Vec d ↦ ∑ i, ∑ l, χ' i l p.2 * p.1 p.2 i l := by
    refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun l _ ↦ ?_
    exact ((hχ i l).aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
      measurable_snd).mul
        (((continuous_apply l).comp ((continuous_apply i).comp continuous_shell_eval)).measurable)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The value of the zero shell on the unit cube has a uniform `ψ₂` bound (J2). -/
private theorem psi2Norm_unitCubeValueNorm_le (M : ABKModel d) :
    psi2Norm (fun ω : ℤ → ShellField d ↦ ShellField.unitCubeValueNorm (ω 0)) M.P.toMeasure ≤ 2 := by
  have hm : Measurable fun ω : ℤ → ShellField d ↦ ShellField.j2Observable d (ω 0) :=
    (ShellField.j2Observable_measurable d).comp ShellField.measurable_zeroShellMap
  refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans
    (psi2Norm_le_two_of_gaussian_tail hm.aestronglyMeasurable fun t ht ↦ ?_)
  · rw [Real.norm_of_nonneg (ShellField.unitCubeValueNorm_nonneg _),
      Real.norm_of_nonneg (ShellField.j2Observable_nonneg _ _), ShellField.j2Observable]
    exact (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _)
      (ShellField.unitCubeDerivNorm_nonneg _))).trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (ShellField.unitCubeSecondDerivNorm_nonneg _)))
  · simp only [Real.norm_of_nonneg (ShellField.j2Observable_nonneg _ _)]
    exact M.J2.gaussian_tail t ht

/-- A random variable measurable in the shell which bounds `|j_k|` on the cell `3ᵏ(z + □₀)`. -/
private theorem exists_shellCellSup (M : ABKModel d) (k : ℤ) (z : Vec d) :
    ∃ V : (ℤ → ShellField d) → ℝ,
      psi2Norm V M.P.toMeasure ≤ 2 ∧ (∀ ω, 0 ≤ V ω) ∧
      ∀ ω, ∀ x ∈ closure (cube ((3 : ℝ) ^ k • z) k),
        matrixOperatorNorm (ω k x) ≤ (3 : ℝ) ^ (M.gamma * (k : ℝ)) * V ω := by
  let a := (3 : ℝ) ^ (M.gamma * (k : ℝ))
  let r := (3 : ℝ) ^ k
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hr : 0 < r := zpow_pos (by norm_num) _
  let N (ω : ℤ → ShellField d) := ShellField.rescale a⁻¹ r (ω k)
  let T (ω : ℤ → ShellField d) := ShellField.translate z (N ω)
  have hN : Measurable N := (ShellField.continuous_rescale _ _).measurable.comp
    (ShellField.measurable_shellCoordinate k)
  have hT : Measurable T := (ShellField.measurable_translate z).comp hN
  have h0 : Measurable fun ω : ℤ → ShellField d ↦ ω 0 := ShellField.measurable_zeroShellMap
  have hlaw : Measure.map T M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure := by
    change Measure.map (ShellField.translate z ∘ N) M.P.toMeasure = _
    rw [← Measure.map_map (ShellField.measurable_translate z) hN,
      AnomalousScaling.Prelim.Shell.map_normalizedShell_eq_zero M k]
    exact M.J1.stationary z
  refine ⟨fun ω ↦ ShellField.unitCubeValueNorm (T ω), ?_,
    fun ω ↦ ShellField.unitCubeValueNorm_nonneg _, fun ω ↦ ?_⟩
  · change psi2Norm (ShellField.unitCubeValueNorm ∘ T) M.P.toMeasure ≤ 2
    rw [AnomalousScaling.Prelim.Shell.psi2Norm_comp_eq_of_map_eq hT h0 hlaw
      ShellField.unitCubeValueNorm_measurable]
    exact psi2Norm_unitCubeValueNorm_le M
  · have hc : Continuous fun x ↦ matrixOperatorNorm (ω k x) :=
      ShellField.continuous_matrixOperatorNorm.comp (ω k).1.1.continuous
    refine le_on_closure (fun x hx ↦ ?_) hc.continuousOn continuousOn_const
    have hy : r⁻¹ • x - z ∈ openCubeSet (originCube d 0) := by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hx
      rw [mem_openCubeSet_originCube_iff]
      intro i
      have h := hx i
      simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h
      change -(1 / 2 : ℝ) * r < -(r * z i) + x i ∧ -(r * z i) + x i < 1 / 2 * r at h
      have he : (r⁻¹ • x - z) i = (-(r * z i) + x i) / r := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [he, zpow_zero, mul_one, mul_one, lt_div_iff₀ hr, div_lt_iff₀ hr]
      exact h
    have h := ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm (T ω) ⟨_, hy⟩
    have he : T ω (r⁻¹ • x - z) = a⁻¹ • ω k x := by
      change a⁻¹ • ω k (r • (r⁻¹ • x - z + z)) = _
      rw [sub_add_cancel, smul_inv_smul₀ hr.ne']
    change matrixOperatorNorm (T ω (r⁻¹ • x - z)) ≤ _ at h
    rw [he, Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_smul_real,
      abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha] at h
    exact h

/-- Measurability of the contribution of a set `Q ⊆ V` with respect to the restriction of the
shell to `V`. -/
private theorem measurable_shellCellPairing (k : ℤ) {V Q : Set (Vec d)} (hV : IsOpen V)
    (hQ : MeasurableSet Q) (hQV : Q ⊆ V) {χ : Fin d → Fin d → Vec d → ℝ}
    (hχ : ∀ i l, Measurable (χ i l)) :
    Measurable[MeasurableSpace.comap (fun (ω : ℤ → ShellField d) (x : V) ↦ ω k x) inferInstance]
      fun ω ↦ ∫ x in Q, ∑ i, ∑ l, χ i l x * ω k x i l := by
  classical
  let m := MeasurableSpace.comap (fun (ω : ℤ → ShellField d) (x : V) ↦ ω k x) inferInstance
  have hR : Measurable[m] fun (ω : ℤ → ShellField d) (x : V) ↦ ω k x :=
    Measurable.of_comap_le (show _ ≤ _ from le_rfl)
  let g (i l : Fin d) (p : (ℤ → ShellField d) × Vec d) : ℝ :=
    if h : p.2 ∈ V then p.1 k p.2 i l else 0
  have hg (i l : Fin d) : Measurable[m.prod inferInstance] (g i l) := by
    have hent : Continuous fun A : Mat d ↦ A i l := (continuous_apply l).comp (continuous_apply i)
    have hv (x : V) : Measurable[m] fun ω : ℤ → ShellField d ↦ ω k x i l :=
      hent.measurable.comp ((measurable_pi_apply x).comp hR)
    have hF : Measurable[Prod.instMeasurableSpace (m₁ := inferInstance) (m₂ := m)]
        (Function.uncurry fun (x : V) (ω : ℤ → ShellField d) ↦ ω k x i l) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω ↦ hent.comp ((ω k).1.1.continuous.comp continuous_subtype_val)) hv
    let := m
    have hs : MeasurableSet {p : (ℤ → ShellField d) × Vec d | p.2 ∈ V} :=
      measurable_snd hV.measurableSet
    refine Measurable.dite (s := {p : (ℤ → ShellField d) × Vec d | p.2 ∈ V})
      (f := fun p ↦ p.1.1 k p.1.2 i l) (g := fun _ ↦ 0) ?_ measurable_const hs
    exact hF.comp ((measurable_subtype_coe.snd.subtype_mk
      (h := fun p : {p : (ℤ → ShellField d) × Vec d | p.2 ∈ V} ↦ p.2)).prodMk
        measurable_subtype_coe.fst)
  have hI : Measurable[m] fun ω : ℤ → ShellField d ↦
      ∫ x in Q, ∑ i, ∑ l, χ i l x * g i l (ω, x) := by
    let := m
    have hh : Measurable fun p : (ℤ → ShellField d) × Vec d ↦
        ∑ i, ∑ l, χ i l p.2 * g i l p :=
      Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
        ((hχ i l).comp measurable_snd).mul (hg i l)
    exact (hh.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable
  have he : (fun ω : ℤ → ShellField d ↦ ∫ x in Q, ∑ i, ∑ l, χ i l x * ω k x i l) =
      fun ω ↦ ∫ x in Q, ∑ i, ∑ l, χ i l x * g i l (ω, x) := by
    funext ω
    refine setIntegral_congr_fun hQ fun x hx ↦ ?_
    simp only [g, dite_eq_left (hQV hx)]
  rw [he]
  exact hI

/-- AZ (e.fr.conc), `06-fresh.tex:28–34`. -/
theorem exists_psi2Norm_shellPairing_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (χ : Fin d → Fin d → Vec d → ℝ), (∀ i l, MemLp (χ i l) 2 volume) →
      ∀ S : Set (Vec d), Bornology.IsBounded S → (∀ i l, ∀ x ∉ S, χ i l x = 0) →
      psi2Norm (fun ω : ℤ → ShellField d ↦ shellPairing χ (ω k)) M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * d / 2) *
          √(∑ i, ∑ l, ∫ x, χ i l x ^ 2)) := by
  classical
  obtain ⟨C, hC, hsum⟩ := AnomalousScaling.Prelim.Shell.exists_psi2Norm_latticeShellSum d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨2 * C * d, by positivity, ?_⟩
  intro M γ cstar hM k χ hχ S hS h0
  have hγ := hM.1
  set a := (3 : ℝ) ^ (γ * (k : ℝ)) with haγ
  let r := (3 : ℝ) ^ k
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hr : 0 < r := zpow_pos (by norm_num) _
  -- measurable representatives of `χ` vanishing outside `closure S`
  let χ' (i l : Fin d) := (closure S).indicator ((hχ i l).aestronglyMeasurable.mk (χ i l))
  have hχm (i l : Fin d) : Measurable (χ' i l) :=
    (hχ i l).aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator
      isClosed_closure.measurableSet
  have hae (i l : Fin d) : χ i l =ᵐ[volume] χ' i l := by
    filter_upwards [(hχ i l).aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases h : x ∈ closure S
    · rw [show χ' i l x = _ from Set.indicator_of_mem h _, hx]
    · rw [show χ' i l x = 0 from Set.indicator_of_notMem h _,
        h0 i l x fun hs ↦ h (subset_closure hs)]
  have hχ' (i l : Fin d) : MemLp (χ' i l) 2 volume := (hχ i l).ae_eq (hae i l)
  have hz' (i l : Fin d) (x : Vec d) (hx : x ∉ closure S) : χ' i l x = 0 :=
    Set.indicator_of_notMem hx _
  -- the cells
  let n (x : Vec d) : Fin d → ℤ := fun i ↦ ⌊x i / r + 1 / 2⌋
  let cell (z : Fin d → ℤ) := n ⁻¹' {z}
  let c (z : Fin d → ℤ) : Vec d := r • fun i ↦ (z i : ℝ)
  have hn : Measurable n := Measurable.of_eval fun i ↦ by
    have h : Measurable fun x : Vec d ↦ x i / r + 1 / 2 := by fun_prop
    exact h.floor
  have hcell (z : Fin d → ℤ) : MeasurableSet (cell z) := hn (measurableSet_singleton z)
  have hcoord (z : Fin d → ℤ) (x : Vec d) (hx : x ∈ cell z) (i : Fin d) :
      -(r / 2) ≤ x i - r * z i ∧ x i - r * z i < r / 2 := by
    have h : ⌊x i / r + 1 / 2⌋ = z i := congrFun hx i
    rw [Int.floor_eq_iff] at h
    have he : x i = r * (x i / r) := (mul_div_cancel₀ _ hr.ne').symm
    have h1 := mul_le_mul_of_nonneg_left h.1 hr.le
    have h2 := mul_lt_mul_of_pos_left h.2 hr
    constructor <;> linarith only [h1, h2, he]
  have hmemc (z : Fin d → ℤ) (x : Vec d) (l : ℤ) :
      x ∈ cube (c z) l ↔ ∀ i, |x i - r * z i| < (1 / 2) * (3 : ℝ) ^ l := by
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
    refine forall_congr' fun i ↦ ?_
    rw [abs_lt, vadd_eq_add, Pi.add_apply, Pi.neg_apply, neg_add_eq_sub, neg_mul]
    rfl
  have hbig (z : Fin d → ℤ) : cell z ⊆ cube (c z) (k + 1) := fun x hx ↦ by
    refine (hmemc z x _).2 fun i ↦ ?_
    have h := hcoord z x hx i
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), abs_lt]
    change -(1 / 2 * (r * 3)) < _ ∧ _ < 1 / 2 * (r * 3)
    constructor <;> linarith only [h.1, h.2, hr]
  have hclos (z : Fin d → ℤ) : cell z ⊆ closure (cube (c z) k) := fun x hx ↦ by
    have hbox : cube (c z) k = Set.univ.pi fun i ↦ Set.Ioo (r * z i - r / 2) (r * z i + r / 2) := by
      ext y
      rw [hmemc, Set.mem_univ_pi]
      refine forall_congr' fun i ↦ ?_
      rw [abs_lt, Set.mem_Ioo]
      change -(1 / 2 * r) < _ ∧ _ < 1 / 2 * r ↔ _
      constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
    rw [hbox, closure_pi_set, Set.mem_univ_pi]
    intro i
    rw [closure_Ioo (by linarith only [hr])]
    have h := hcoord z x hx i
    constructor <;> linarith only [h.1, h.2]
  have hfin : (n '' closure S).Finite := by
    obtain ⟨R, hR⟩ := hS.isCompact_closure.isBounded.exists_norm_le
    refine (Set.Finite.pi fun _ : Fin d ↦
      Set.finite_Icc ⌊-R / r + 1 / 2⌋ ⌊R / r + 1 / 2⌋).subset ?_
    rintro _ ⟨x, hx, rfl⟩ i -
    have h := abs_le.1 ((norm_le_pi_norm x i).trans (hR x hx))
    constructor
    · exact Int.floor_mono (add_le_add (div_le_div_of_nonneg_right h.1 hr.le) le_rfl)
    · exact Int.floor_mono (add_le_add (div_le_div_of_nonneg_right h.2 hr.le) le_rfl)
  let s := hfin.toFinset
  have hdisj : (s : Set (Fin d → ℤ)).PairwiseDisjoint cell := fun z _ z' _ h ↦
    Set.disjoint_left.2 fun x hx hx' ↦ h (hx.symm.trans hx')
  have hsplit (f : Vec d → ℝ) (hf : Integrable f) (hf0 : ∀ x ∉ closure S, f x = 0) :
      ∫ x, f x = ∑ z ∈ s, ∫ x in cell z, f x := by
    rw [← integral_biUnion_finset s (fun z _ ↦ hcell z) hdisj fun z _ ↦ hf.integrableOn,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    refine fun x hx ↦ hf0 x fun hxS ↦ hx ?_
    exact Set.mem_biUnion (hfin.mem_toFinset.2 ⟨x, hxS, rfl⟩) rfl
  -- the size of `χ`
  let h (x : Vec d) := √(∑ i, ∑ l, χ' i l x ^ 2)
  have hsq : Integrable fun x ↦ ∑ i, ∑ l, χ' i l x ^ 2 :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦ (hχ' i l).integrable_sq
  have hn2 (x : Vec d) : 0 ≤ ∑ i, ∑ l, χ' i l x ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  have hhm : Measurable h := (Finset.measurable_fun_sum _ fun i _ ↦
    Finset.measurable_fun_sum _ fun l _ ↦ (hχm i l).pow_const 2).sqrt
  have hhL : MemLp h 2 volume := by
    refine (memLp_two_iff_integrable_sq hhm.aestronglyMeasurable).2 ?_
    simpa only [h, Real.sq_sqrt (hn2 _)] using hsq
  let A (z : Fin d → ℤ) := ∫ x in cell z, ∑ i, ∑ l, χ' i l x ^ 2
  have hA (z : Fin d → ℤ) : 0 ≤ A z := integral_nonneg hn2
  have hAsum : ∑ z ∈ s, A z = ∑ i, ∑ l, ∫ x, χ i l x ^ 2 := by
    rw [← hsplit _ hsq fun x hx ↦ by simp [hz' _ _ x hx], integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun l _ ↦ (hχ' i l).integrable_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (hχ' i l).integrable_sq]
    refine Finset.sum_congr rfl fun l _ ↦ integral_congr_ae ?_
    filter_upwards [hae i l] with x hx
    rw [hx]
  have hvol (z : Fin d → ℤ) : volume (cell z) = ENNReal.ofReal (r ^ d) := by
    have he : cell z = Set.univ.pi fun i ↦ Set.Ico (r * z i - r / 2) (r * z i + r / 2) := by
      ext x
      rw [Set.mem_univ_pi]
      constructor
      · intro hx i
        have h := hcoord z x hx i
        constructor <;> linarith only [h.1, h.2]
      · intro hx
        refine funext fun i ↦ Int.floor_eq_iff.2 ?_
        have h := hx i
        have he : x i = r * (x i / r) := (mul_div_cancel₀ _ hr.ne').symm
        constructor
        · refine le_of_mul_le_mul_left ?_ hr
          linarith only [h.1, he]
        · refine lt_of_mul_lt_mul_left ?_ hr.le
          linarith only [h.2, he]
    rw [he, Real.volume_pi_Ico]
    simp only [show ∀ t : ℝ, t + r / 2 - (t - r / 2) = r from fun t ↦ by ring, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hr.le]
  have hCS (z : Fin d → ℤ) : ∫ x in cell z, h x ≤ √(r ^ d) * √(A z) := by
    have : IsFiniteMeasure (volume.restrict (cell z)) :=
      isFiniteMeasure_restrict.2 (hvol z ▸ ENNReal.ofReal_ne_top)
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (cell z))
      Real.HolderConjugate.two_two (f := fun _ ↦ (1 : ℝ)) (g := h)
      (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ Real.sqrt_nonneg _) (memLp_const 1)
      (by rw [ENNReal.ofReal_ofNat]; exact hhL.restrict _)
    have h1 : ∫ x in cell z, h x ^ (2 : ℝ) = A z :=
      integral_congr_ae (.of_forall fun x ↦ by
        simp only [h, Real.rpow_two, Real.sq_sqrt (hn2 x)])
    have h2 : ∫ _ in cell z, (1 : ℝ) ^ (2 : ℝ) = r ^ d := by
      simp [measureReal_def, hvol z, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
    simp only [one_mul] at hH
    rwa [h1, h2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  -- the cell observables
  let Z (z : Fin d → ℤ) (ω : ℤ → ShellField d) := ∫ x in cell z, ∑ i, ∑ l, χ' i l x * ω k x i l
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀ (t : ℝ) : ‖t • e₀‖ = ‖t‖ := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  have hmZ (z : Fin d → ℤ) :
      Measurable[MeasurableSpace.comap (fun (ω : ℤ → ShellField d) (x : cube (c z) (k + 1)) ↦
        ω k x) inferInstance] (Z z) :=
    measurable_shellCellPairing k (cube_isDomain _ _).1 (hcell z) (hbig z) hχm
  let N := ShellField.negateSequence (d := d)
  have hN : MeasurePreserving N M.P.toMeasure M.P.toMeasure :=
    ⟨ShellField.measurable_negateSequence, congrArg ProbabilityMeasure.toMeasure M.J3.negation⟩
  have hZm (z : Fin d → ℤ) : Measurable (Z z) :=
    (hmZ z).mono (Measurable.comap_le (Measurable.of_eval fun x ↦
      (ShellField.continuous_eval x.val).measurable.comp (measurable_pi_apply k))) le_rfl
  have hcent (z : Fin d → ℤ) : ∫ ω, Z z ω • e₀ ∂M.P.toMeasure = 0 := by
    have hodd (ω : ℤ → ShellField d) : Z z (N ω) = -Z z ω := by
      simp only [Z, ← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [N, ShellField.negateSequence_apply, ShellField.negate_apply, Matrix.neg_apply,
        mul_neg, Finset.sum_neg_distrib]
    have h1 : ∫ ω, Z z (N ω) ∂M.P.toMeasure = ∫ ω, Z z ω ∂M.P.toMeasure := by
      have hmap := integral_map (μ := M.P.toMeasure) hN.measurable.aemeasurable
        (f := Z z) (hZm z).aestronglyMeasurable
      rw [hN.map_eq] at hmap
      exact hmap.symm
    simp only [hodd, integral_neg] at h1
    rw [integral_smul_const, show ∫ ω, Z z ω ∂M.P.toMeasure = 0 by linarith only [h1], zero_smul]
  have hpsi (z : Fin d → ℤ) : psi2Norm (fun ω ↦ Z z ω • e₀) M.P.toMeasure ≤
      ENNReal.ofReal (2 * (d * a * √(r ^ d) * √(A z))) := by
    obtain ⟨V, hV, hV0, hVb⟩ := exists_shellCellSup M k fun i ↦ (z i : ℝ)
    rw [hγ, ← haγ] at hVb
    let B := d * a * √(r ^ d) * √(A z)
    have hB : 0 ≤ B := by positivity
    have hbound (ω : ℤ → ShellField d) : ‖Z z ω • e₀‖ ≤ ‖B * V ω‖ := by
      rw [he₀, Real.norm_of_nonneg (mul_nonneg hB (hV0 ω))]
      have hpt : ∀ᵐ x ∂volume.restrict (cell z),
          ‖∑ i, ∑ l, χ' i l x * ω k x i l‖ ≤ d * (a * V ω) * h x := by
        refine ae_restrict_of_forall_mem (hcell z) fun x hx ↦ ?_
        have hj (i l : Fin d) : |ω k x i l| ≤ a * V ω :=
          (abs_entry_le_matrixOperatorNorm _ i l).trans (hVb ω x (hclos z hx))
        have h1 : |∑ i, ∑ l, χ' i l x * ω k x i l| ≤ (∑ i, ∑ l, |χ' i l x|) * (a * V ω) := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hj i l) (abs_nonneg _)
        have h2 : ∑ i, ∑ l, |χ' i l x| ≤ d * h x := by
          have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d × Fin d)))
            (f := fun p ↦ |χ' p.1 p.2 x|)
          simp only [sq_abs, Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, ← sq, Nat.cast_pow] at h3
          refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun i _ ↦
            Finset.sum_nonneg fun l _ ↦ abs_nonneg _)
            (mul_nonneg hd.le (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
          rw [mul_pow, Real.sq_sqrt (hn2 x)]
          exact h3
        rw [Real.norm_eq_abs]
        refine h1.trans ((mul_le_mul_of_nonneg_right h2
          (mul_nonneg ha.le (hV0 ω))).trans_eq (by ring))
      have : IsFiniteMeasure (volume.restrict (cell z)) :=
        isFiniteMeasure_restrict.2 (hvol z ▸ ENNReal.ofReal_ne_top)
      refine (norm_integral_le_of_norm_le
        (((hhL.restrict (cell z)).integrable one_le_two).const_mul _) hpt).trans ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hCS z)
        (mul_nonneg hd.le (mul_nonneg ha.le (hV0 ω)))).trans_eq ?_
      simp only [B]
      ring
    refine (psi2Norm_mono_ae (.of_forall hbound)).trans ?_
    have hs := psi2Norm_const_smul (μ := M.P.toMeasure) (c := B) (X := V)
    simp only [smul_eq_mul] at hs
    rw [hs, abs_of_nonneg hB]
    refine (mul_le_mul_right hV _).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hB, mul_comm]
  have hmain := hsum M γ cstar hM k s (fun z ω ↦ Z z ω • e₀)
    (fun z ↦ 2 * (d * a * √(r ^ d) * √(A z)))
    (fun z _ ↦ (hmZ z).smul_const e₀) (fun z _ ↦ hcent z)
    (fun z _ ↦ ⟨by positivity, hpsi z⟩)
  have htot (ω : ℤ → ShellField d) : shellPairing χ (ω k) = ∑ z ∈ s, Z z ω := by
    have h1 : shellPairing χ (ω k) = ∫ x, ∑ i, ∑ l, χ' i l x * ω k x i l := by
      refine integral_congr_ae ?_
      have h : ∀ᵐ x : Vec d, ∀ i l, χ i l x = χ' i l x :=
        ae_all_iff.2 fun i ↦ ae_all_iff.2 fun l ↦ hae i l
      filter_upwards [h] with x hx
      simp only [hx]
    rw [h1]
    refine hsplit _ (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_shellPairing hχ' hS.closure hz' (ω k) i l) fun x hx ↦ ?_
    simp [hz' _ _ x hx]
  have hnorm : psi2Norm (fun ω : ℤ → ShellField d ↦ shellPairing χ (ω k)) M.P.toMeasure =
      psi2Norm (fun ω ↦ ∑ z ∈ s, Z z ω • e₀) M.P.toMeasure :=
    psi2Norm_congr_norm_ae (.of_forall fun ω ↦ by rw [← Finset.sum_smul, he₀, htot])
  rw [hnorm]
  refine hmain.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hrd : √(r ^ d) = (3 : ℝ) ^ ((k : ℝ) * d / 2) := by
    have h : r ^ d = (3 : ℝ) ^ ((k : ℝ) * d) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_intCast, Real.rpow_natCast]
    rw [h, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), mul_one_div]
  have hs2 : ∑ z ∈ s, (2 * (d * a * √(r ^ d) * √(A z))) ^ 2 =
      (2 * (d * a * √(r ^ d))) ^ 2 * ∑ i, ∑ l, ∫ x, χ i l x ^ 2 := by
    rw [← hAsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [← mul_assoc, mul_pow, Real.sq_sqrt (hA z)]
  rw [hs2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hrd]
  ring

end AnomalousScaling.Fresh
