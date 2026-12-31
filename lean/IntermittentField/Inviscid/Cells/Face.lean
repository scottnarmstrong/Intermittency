module

public import IntermittentField.Inviscid.Cells.Weak
public import IntermittentField.Inviscid.Cells.Cross

/-!
# The face identity for `H¹₀` functions with a continuous representative

For `u ∈ H¹₀(U)` having a continuous representative `w` on `ℝ^d` (zero off `U`) and a box `Q = ∏ (a_j, b_j) ⊆ U`,
`(b_i - a_i) ∫_Q ∂_i u = ∫_Q (w(x_i = b_i) - w(x_i = a_i)) dx`: the divergence theorem for the cell `Q` that the
cell matrices `𝔹_Q` of the paper (`07:116–125`, `(e.inv.faces)`) are built on. By `ivcells_weak` and the cut-offs
of `Cross.lean` (`ivcells_face_cross`), then Fubini on the box.
-/

public section

open MeasureTheory Homogenization Filter Topology Set

namespace IntermittentField

theorem ivcells_face {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (u : H10Function U) {w : Vec d → ℝ} (hw : Continuous w) (hw0 : ∀ x ∉ U, w x = 0)
    (hwu : w =ᵐ[volume.restrict U] u.toFun) {a b : Vec d} (hab : ∀ j, a j < b j)
    (hQ : Set.pi univ (fun j ↦ Ioo (a j) (b j)) ⊆ U) (i : Fin d) :
    (b i - a i) * ∫ x in Set.pi univ (fun j ↦ Ioo (a j) (b j)), u.grad x i =
      ∫ x in Set.pi univ (fun j ↦ Ioo (a j) (b j)),
        (w (Function.update x i (b i)) - w (Function.update x i (a i))) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
  set Q : Set (Vec (n + 1)) := Set.pi univ (fun j ↦ Ioo (a j) (b j)) with hQdef
  set Q' : Set (Fin n → ℝ) := Set.pi univ (fun j : Fin n ↦ Ioo (a (i.succAbove j)) (b (i.succAbove j)))
    with hQ'def
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun j ↦ measurableSet_Ioo
  have hQ'm : MeasurableSet Q' := MeasurableSet.univ_pi fun j ↦ measurableSet_Ioo
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let g : Vec (n + 1) → ℝ := U.indicator fun x ↦ u.grad x i
  have hgi : Integrable g := by
    have : IntegrableOn (fun x ↦ u.grad x i) U := (u.gradMemL2 i).integrable (by norm_num)
    exact (integrable_indicator_iff hU.measurableSet).2 this
  have hwc : HasCompactSupport w :=
    HasCompactSupport.intro hb.isCompact_closure fun x hx ↦ hw0 x fun h ↦ hx (subset_closure h)
  have hweak : ∀ (δ : ℝ) (Φ : (Fin n → ℝ) → ℝ), 0 < δ → ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
      ∫ x, g x * ivcells_test i (a i) (b i) δ Φ x =
        -∫ x, w x * fderiv ℝ (ivcells_test i (a i) (b i) δ Φ) x (Pi.single i 1) := by
    intro δ Φ hδ hΦ _
    have h := ivcells_weak hU hb u i (ivcells_contDiff_test i (a i) (b i) δ hΦ)
    have e1 : (fun x ↦ g x * ivcells_test i (a i) (b i) δ Φ x) =
        U.indicator fun x ↦ u.grad x i * ivcells_test i (a i) (b i) δ Φ x := by
      funext x
      by_cases hx : x ∈ U <;> simp [g, hx]
    have e2 : ∫ x in U, w x * fderiv ℝ (ivcells_test i (a i) (b i) δ Φ) x (Pi.single i 1) =
        ∫ x, w x * fderiv ℝ (ivcells_test i (a i) (b i) δ Φ) x (Pi.single i 1) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hw0 x hx, zero_mul]
    have e3 : ∫ x in U, u.toFun x * fderiv ℝ (ivcells_test i (a i) (b i) δ Φ) x (Pi.single i 1) =
        ∫ x in U, w x * fderiv ℝ (ivcells_test i (a i) (b i) δ Φ) x (Pi.single i 1) :=
      integral_congr_ae (hwu.mono fun x hx ↦ by simp only [hx])
    rw [e1, integral_indicator hU.measurableSet, h, ← e2, ← e3]
    rfl
  have hcross := ivcells_face_cross i hgi hw hwc (hab i) hweak
  have hg1 := ivcells_integrable_split i hgi
  have hmono : (volume.restrict (Ioo (a i) (b i))).prod (volume.restrict Q') ≤
      (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  set D : (Fin n → ℝ) → ℝ := fun y ↦
    w (Fin.insertNth i (b i) y) - w (Fin.insertNth i (a i) y) with hD
  have hL : ∫ x in Q, u.grad x i = ∫ y in Q', D y := by
    rw [setIntegral_congr_fun hQm (fun x hx ↦ show u.grad x i = g x by simp [g, hQ hx]),
      ivcells_setIntegral_box i a b hgi.integrableOn]
    rw [integral_integral_swap (f := fun (t : ℝ) (y : Fin n → ℝ) ↦ g (Fin.insertNth i t y))
      (hg1.mono_measure hmono)]
    exact setIntegral_congr_ae hQ'm (hcross.mono fun y hy _ ↦ hy)
  have hFc : Continuous fun x : Vec (n + 1) ↦ w (Function.update x i (b i)) - w (Function.update x i (a i)) :=
    (hw.comp (continuous_id.update i continuous_const)).sub (hw.comp (continuous_id.update i continuous_const))
  have hFi : IntegrableOn (fun x : Vec (n + 1) ↦
      w (Function.update x i (b i)) - w (Function.update x i (a i))) Q :=
    (hFc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set (hQ.trans subset_closure)
  rw [hL, ivcells_setIntegral_box i a b hFi]
  simp only [Fin.update_insertNth]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (hab i).le, smul_eq_mul]

end IntermittentField
