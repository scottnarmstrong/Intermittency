module

public import IntermittentField.Second.Green.Weak

/-! # The reflections at a face of `D`

`sections/10-second.tex:69`. A point `y ∈ ∂D` is fixed by a reflection across a face, which reverses the
orientation. Hence the antisymmetrised test function `φ^♯` vanishes on `∂D` (`sgref_face_sum`), and so does a
continuous representative of the odd extension (`sgref_face_zero`).
-/

public section

open MeasureTheory SpontaneousStochasticity Homogenization Filter Set Metric
open scoped Topology

namespace IntermittentField

variable {d : ℕ}

/-- The face of `D` through `y ∈ ∂D`: the cell `k₀` next to it in the coordinate `j`. -/
private theorem sgref_face {y : Vec d} (hy : y ∈ closure (openCube (0 : Vec d) 1))
    (hyD : y ∉ openCube (0 : Vec d) 1) :
    ∃ (j : Fin d) (k₀ : Fin 3) (c : ℝ), k₀ ≠ 1 ∧ |c| = 1 ∧ c * y j = 1 / 2 ∧
      (∀ t : ℝ, sgref_sh k₀ + sgref_sg k₀ * t = c - t) ∧
      ∀ k : Fin 3, k ≠ 1 → k ≠ k₀ → 3 / 2 ≤ |sgref_sh k + sgref_sg k * y j| := by
  rw [sgweak_closure] at hy
  obtain ⟨j, hj⟩ : ∃ j, ¬ |y j| < 1 / 2 := not_forall.1 fun h => hyD (mem_univ_pi.2 fun i => by
    simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo]; exact abs_lt.1 (h i))
  have hyj : |y j| = 1 / 2 := le_antisymm (abs_le.2 (mem_univ_pi.1 hy j)) (not_lt.1 hj)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hyj with h | h
  · refine ⟨j, 2, 1, by decide, abs_one, by rw [h, one_mul],
      fun t => by norm_num [sgref_sh, sgref_sg]; ring, fun k hk1 hk2 => ?_⟩
    have e : k = 0 := by omega
    norm_num [e, sgref_sh, sgref_sg, h]
  · refine ⟨j, 0, -1, by decide, by norm_num, by rw [h]; ring,
      fun t => by norm_num [sgref_sh, sgref_sg]; ring, fun k hk1 hk2 => ?_⟩
    have e : k = 2 := by omega
    norm_num [e, sgref_sh, sgref_sg, h]

/-- The antisymmetrisation of a function supported in `(-3/2, 3/2)^d` vanishes on `∂D`: the cells cancel
in pairs across the face. -/
theorem sgref_face_sum {φ : Vec d → ℝ} (hs : tsupport φ ⊆ openCube (0 : Vec d) 3)
    {y : Vec d} (hy : y ∈ closure (openCube (0 : Vec d) 1)) (hyD : y ∉ openCube (0 : Vec d) 1) :
    ∑ α : Fin d → Fin 3, sgref_sign α * φ (sgref_map α y) = 0 := by
  obtain ⟨j, k₀, c, hk₀, hc, hcy, hmap, hfar⟩ := sgref_face hy hyD
  have hfix : sgref_sh k₀ + sgref_sg k₀ * y j = y j := by
    rw [hmap]
    rcases (abs_eq zero_le_one).1 hc with rfl | rfl <;> linarith
  have h1 : sgref_sh 1 + sgref_sg 1 * y j = y j := by simp [sgref_sh, sgref_sg]
  have hsg : sgref_sg k₀ = -sgref_sg 1 := by simp [sgref_sg, hk₀]
  set τ : (Fin d → Fin 3) → (Fin d → Fin 3) :=
    fun α => Function.update α j (Equiv.swap 1 k₀ (α j)) with hτ
  have hz : ∀ α : Fin d → Fin 3, α j ≠ 1 → α j ≠ k₀ → φ (sgref_map α y) = 0 := by
    intro α ha hb
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h3 := mem_univ_pi.1 (hs h) j
    simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo] at h3
    exact absurd (abs_lt.2 h3) (not_lt.2 (hfar _ ha hb))
  have hpair : ∀ α : Fin d → Fin 3, α j = 1 ∨ α j = k₀ →
      sgref_map (τ α) y = sgref_map α y ∧ sgref_sign (τ α) = -sgref_sign α := by
    intro α hα
    have hsw : sgref_sh (Equiv.swap 1 k₀ (α j)) + sgref_sg (Equiv.swap 1 k₀ (α j)) * y j =
          sgref_sh (α j) + sgref_sg (α j) * y j ∧
        sgref_sg (Equiv.swap 1 k₀ (α j)) = -sgref_sg (α j) := by
      rcases hα with h | h
      · rw [h, Equiv.swap_apply_left, hfix, h1]; exact ⟨rfl, hsg⟩
      · rw [h, Equiv.swap_apply_right, hfix, h1, hsg, neg_neg]; exact ⟨rfl, rfl⟩
    constructor
    · funext i
      by_cases h : i = j
      · subst h; simp only [sgref_map, hτ, Function.update_self]; exact hsw.1
      · simp only [sgref_map, hτ, Function.update_of_ne h]
    · simp only [sgref_sign]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun i => sgref_sg (α i)) (Finset.mem_univ j), ← neg_mul]
      congr 1
      · simp only [hτ, Function.update_self]; exact hsw.2
      · exact Finset.prod_congr rfl fun i hi => by
          simp only [hτ, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  refine Finset.sum_involution (fun α _ => τ α) (fun α _ => ?_) (fun α _ hne h => ?_)
    (fun _ _ => Finset.mem_univ _) (fun α _ => ?_)
  · by_cases hα : α j = 1 ∨ α j = k₀
    · rw [(hpair α hα).1, (hpair α hα).2]; ring
    · rw [not_or] at hα
      have e : τ α = α := by
        simp only [hτ, Equiv.swap_apply_of_ne_of_ne hα.1 hα.2, Function.update_eq_self]
      rw [e, hz α hα.1 hα.2]; ring
  · by_cases hα : α j = 1 ∨ α j = k₀
    · have h' := (hpair α hα).2
      rw [h] at h'
      have h2 := sgref_abs_sign α
      rw [show sgref_sign α = 0 by linarith, abs_zero] at h2
      exact zero_ne_one h2
    · rw [not_or] at hα
      exact hne (by rw [hz α hα.1 hα.2, mul_zero])
  · simp only [hτ, Function.update_self, Equiv.swap_apply_self, Function.update_idem,
      Function.update_eq_self]

/-- A function continuous on the unit ball which is a.e. the odd extension of `u` vanishes on `∂D`. -/
theorem sgref_face_zero {h u : Vec d → ℝ} (hc : ContinuousOn h (ball (0 : Vec d) 1))
    (hae : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball (0 : Vec d) 1 → h x = sgref_ext sgref_sign u x)
    {y : Vec d} (hy : y ∈ closure (openCube (0 : Vec d) 1)) (hyD : y ∉ openCube (0 : Vec d) 1) :
    h y = 0 := by
  obtain ⟨j, k₀, c, hk₀, habs, hcy, hmap, -⟩ := sgref_face hy hyD
  rw [sgweak_closure] at hy
  set α : Fin d → Fin 3 := Function.update (fun _ => 1) j k₀ with hα
  have hαj : ∀ x : Vec d, sgref_map α x j = c - x j := fun x => by
    simp only [sgref_map, hα, Function.update_self, hmap]
  have hαi : ∀ x : Vec d, ∀ i, i ≠ j → sgref_map α x i = x i := fun x i hi => by
    simp [sgref_map, hα, Function.update_of_ne hi, sgref_sh, sgref_sg]
  have hsign : sgref_sign α = -1 := by
    rw [sgref_sign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      Finset.prod_eq_one fun i hi => by
        simp [hα, Function.update_of_ne (Finset.ne_of_mem_erase hi), sgref_sg]]
    simp [hα, sgref_sg, hk₀]
  have hfix : sgref_map α y = y := by
    funext i
    by_cases hi : i = j
    · subst hi
      rw [hαj]
      rcases (abs_eq zero_le_one).1 habs with rfl | rfl <;> linarith
    · exact hαi y i hi
  have hDm : MeasurableSet (openCube (0 : Vec d) 1) := sgref_measurableSet _ _
  have hDo : IsOpen (openCube (0 : Vec d) 1) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hmemD : ∀ x : Vec d, x ∈ openCube (0 : Vec d) 1 ↔ ∀ i, |x i| < 1 / 2 := fun x => by
    simp only [openCube, mem_univ_pi, mem_Ioo, Pi.zero_apply, zero_sub, zero_add, abs_lt]
  have hD1 : openCube (0 : Vec d) 1 ⊆ ball (0 : Vec d) 1 := fun x hx => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun i => ((hmemD x).1 hx i).trans (by norm_num)
  set N : Set (Vec d) := openCube (0 : Vec d) 1 ∩ {x | 0 < c * x j} with hN
  have hNo : IsOpen N :=
    hDo.inter (isOpen_lt continuous_const (continuous_const.mul (continuous_apply j)))
  have hτN : ∀ x ∈ N, sgref_map α x ∈ ball (0 : Vec d) 1 := fun x hx => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro i
    have hxi := (hmemD x).1 hx.1 i
    rw [Real.norm_eq_abs]
    by_cases hi : i = j
    · subst hi
      have h0 : 0 < c * x i := hx.2
      rw [hαj, abs_lt]
      rw [abs_lt] at hxi
      rcases (abs_eq zero_le_one).1 habs with rfl | rfl <;> constructor <;> linarith [hxi.1, hxi.2]
    · rw [hαi x i hi]; exact hxi.trans (by norm_num)
  have hyb : y ∈ ball (0 : Vec d) 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun i => lt_of_le_of_lt (abs_le.2 (mem_univ_pi.1 hy i)) (by norm_num)
  have hτc : Continuous (sgref_map α) := continuous_pi fun i => by unfold sgref_map; fun_prop
  have hae' : (fun x => h (sgref_map α x)) =ᵐ[volume.restrict N] fun x => -h x := by
    have hq := (sgref_measurePreserving α).quasiMeasurePreserving.ae hae
    filter_upwards [ae_restrict_of_ae hq, ae_restrict_of_ae hae, ae_restrict_mem hNo.measurableSet]
      with x hx hx' hxN
    have h0 : sgref_ext sgref_sign u x = u x := by
      have := sgref_ext_apply sgref_sign u (fun _ => 1) hxN.1
      rwa [sgref_map_one, id, sgref_sign_one, one_mul] at this
    rw [hx (hτN x hxN), hx' (hD1 hxN.1), sgref_ext_apply _ _ α hxN.1, hsign, neg_one_mul, h0]
  have heq : EqOn (fun x => h (sgref_map α x)) (fun x => -h x) N :=
    Measure.eqOn_open_of_ae_eq hae' hNo (hc.comp hτc.continuousOn fun x hx => hτN x hx)
      (hc.neg.mono (inter_subset_left.trans hD1))
  have hyN : y ∈ closure N := by
    have ht : Tendsto (fun t : ℝ => (1 - t) • y) (𝓝[>] 0) (𝓝 y) := by
      have hc' : Continuous fun t : ℝ => (1 - t) • y := by fun_prop
      have := hc'.tendsto 0
      rw [sub_zero, one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    refine ⟨(hmemD _).2 fun i => ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith [ht.2])]
      have h5 : |y i| ≤ 1 / 2 := abs_le.2 (mem_univ_pi.1 hy i)
      nlinarith [ht.1, ht.2, abs_nonneg (y i)]
    · simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, hcy]; linarith [ht.2]
  have heq' : EqOn (fun x => h (sgref_map α x)) (fun x => -h x) (insert y N) := by
    refine heq.of_subset_closure (hc.comp hτc.continuousOn ?_) (hc.neg.mono ?_) (subset_insert _ _)
      (insert_subset hyN subset_closure)
    · rintro x (rfl | hx)
      · rw [hfix]; exact hyb
      · exact hτN x hx
    · exact insert_subset hyb (inter_subset_left.trans hD1)
  have := heq' (mem_insert y N)
  simp only [hfix] at this
  linarith

end IntermittentField
