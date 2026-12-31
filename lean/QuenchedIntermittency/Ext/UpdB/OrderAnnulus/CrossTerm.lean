module

public import IntermittentField.Exponents.Replacement.Setup
import IntermittentField.Exponents.Replacement.Multi
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.Cutoff
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# The cross term across the annulus

Step 7.3 of the proof of Theorem 3.19 (`sections/12-order.tex:420`): `u` and `v` solve the equations of `a`
and `a'` in `D`, with the same boundary values, and `t` solves the equation of `a` in the local cube
`U₀ = x + □_{i+2}`. The energy of `u - t` in the changed cube is bounded by the energy of `t - v` on the
annulus.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem qordAnnulus_energy_integrable {S : Set (Vec d)} (f : H1Function S) (ν : ℝ) :
    Integrable (fun p ↦ ν * vecNormSq (f.grad p)) (volume.restrict S) :=
  (exrepl_integrable_dot f.grad_memVectorL2 f.grad_memVectorL2).const_mul ν

private theorem qordAnnulus_setIntegral_flux {S : Set (Vec d)} (hS : MeasurableSet S) {x : Vec d} {i : ℤ}
    (hAS : exreplAnnulus x i ⊆ S) (F : Vec d → Vec d) (s : Vec d → ℝ) :
    ∫ p in S, vecDot (exreplGrad (exreplCutoff x i) p) (F p) * s p =
      ∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p) (F p) * s p :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hAS fun p hp ↦ by
    rw [exreplGrad_cutoff_eq_zero x i hp.2, vecDot_zero_left, zero_mul]

/-- The bilinear estimate bounds the difference of the two fluxes on the annulus. -/
private theorem qordAnnulus_flux_difference {x : Vec d} {i : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (exreplAnnulus x i) a) {ν A : ℝ}
    (hBL : ∀ f g : H1Function (exreplAnnulus x i),
      IsDivFormWeakSolutionOn a (exreplAnnulus x i) f 0 →
      IsDivFormWeakSolutionOn a (exreplAnnulus x i) g 0 →
      ∃ c : ℝ, |∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
          (matVecMul (a p) (f.grad p)) * (g p - c)| ≤
        A * (√(∫ p in exreplAnnulus x i, ν * vecNormSq (f.grad p)) *
          √(∫ p in exreplAnnulus x i, ν * vecNormSq (g.grad p))))
    {f₁ e : H1Function (exreplAnnulus x i)} (hf : IsDivFormWeakSolutionOn a (exreplAnnulus x i) f₁ 0)
    (he : IsDivFormWeakSolutionOn a (exreplAnnulus x i) e 0)
    (hs : IsDivFormWeakSolutionOn a (exreplAnnulus x i) (f₁ + e) 0) :
    ∃ c₁ c₂ : ℝ,
      (∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
          (matVecMul (a p) ((f₁ + e).grad p)) * ((f₁ + e) p - c₂)) -
        ∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
          (matVecMul (a p) (f₁.grad p)) * (f₁ p - c₁) ≤
      A * (√(∫ p in exreplAnnulus x i, ν * vecNormSq ((f₁ + e).grad p)) *
          √(∫ p in exreplAnnulus x i, ν * vecNormSq (e.grad p))) +
        A * (√(∫ p in exreplAnnulus x i, ν * vecNormSq (e.grad p)) *
          √(∫ p in exreplAnnulus x i, ν * vecNormSq (f₁.grad p))) := by
  have hfin : IsFiniteMeasure (volume.restrict (exreplAnnulus x i)) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (compare_cube_domain x (i + 2)).2.2.1
      (measure_mono (exreplAnnulus_subset x i)))
  obtain ⟨c, hc⟩ := hBL (f₁ + e) e hs he
  obtain ⟨c₁, hc₁⟩ := hBL e f₁ he hf
  refine ⟨c₁, c₁ + c, ?_⟩
  have hI (f g : H1Function (exreplAnnulus x i)) (c : ℝ) := qordAnnulus_integrable_flux
    (exreplCutoff_contDiff x i) (exreplCutoff_hasCompactSupport x i) ha f g c
  have heq : (∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
          (matVecMul (a p) ((f₁ + e).grad p)) * ((f₁ + e) p - (c₁ + c))) -
        ∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
          (matVecMul (a p) (f₁.grad p)) * (f₁ p - c₁) =
      (∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
          (matVecMul (a p) ((f₁ + e).grad p)) * (e p - c)) +
        ∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
          (matVecMul (a p) (e.grad p)) * (f₁ p - c₁) := by
    rw [← integral_sub (hI _ _ _) (hI _ _ _), ← integral_add (hI _ _ _) (hI _ _ _)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [H1Function.add_grad, H1Function.add_toFun, matVecMul_add, vecDot_add_right]
    ring
  rw [heq]
  exact add_le_add ((le_abs_self _).trans hc) ((le_abs_self _).trans hc₁)

/-- **Step 7.3.** The energy of `u - t` in the changed cube is at most `9 A²` times the energy of `t - v` on
the annulus, where `A` is the constant of the bilinear estimate for `a`. -/
theorem qordAnnulus_cross_energy {D : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D) {x : Vec d} {i : ℤ}
    (hQ : cube x (i + 2) ⊆ D) {a a' : CoeffField d} (ha : IsUniformlyElliptic D a) {ν : ℝ} (hν : 0 ≤ ν)
    (hsym : ∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d))
    (hag : ∀ᵐ p ∂volume.restrict D, p ∉ cube x i → a p = a' p) {u v : H1Function D}
    (hu : IsDivFormWeakSolutionOn a D u 0) (hv : IsDivFormWeakSolutionOn a' D v 0)
    (hw : ∃ w : H10Function D, w.toH1Function = u - v) {t : H1Function (cube x (i + 2))}
    (ht : IsDivFormWeakSolutionOn a (cube x (i + 2)) t 0) {A : ℝ} (hA : 1 ≤ A)
    (hBL : ∀ f g : H1Function (exreplAnnulus x i),
      IsDivFormWeakSolutionOn a (exreplAnnulus x i) f 0 →
      IsDivFormWeakSolutionOn a (exreplAnnulus x i) g 0 →
      ∃ c : ℝ, |∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
          (matVecMul (a p) (f.grad p)) * (g p - c)| ≤
        A * (√(∫ p in exreplAnnulus x i, ν * vecNormSq (f.grad p)) *
          √(∫ p in exreplAnnulus x i, ν * vecNormSq (g.grad p)))) :
    ∫ p in cube x i, ν * vecNormSq (u.grad p - t.grad p) ≤
      9 * (A ^ 2 * ∫ p in exreplAnnulus x i, ν * vecNormSq (t.grad p - v.grad p)) := by
  let U := cube x (i + 2)
  let R := exreplAnnulus x i
  let η := exreplCutoff x i
  have hU : IsOpenBoundedConvexDomain U := (compare_cube_domain x (i + 2)).1
  have hRo : IsOpen R := isOpen_exreplAnnulus x i
  have hRU : R ⊆ U := exreplAnnulus_subset x i
  have hRD : R ⊆ D := hRU.trans hQ
  have hQU : cube x i ⊆ U := compare_cube_mono x (by omega)
  have haU := compare_isUniformlyElliptic_mono ha hQ
  have haR := compare_isUniformlyElliptic_mono ha hRD
  have hη := exreplCutoff_contDiff x i
  have hηc := exreplCutoff_hasCompactSupport x i
  have hηU : tsupport η ⊆ U := tsupport_exreplCutoff_subset x i
  have h01 := exreplCutoff_mem_Icc x i
  let f : H1Function U := u.restrict hU.isOpen hQ - t
  have hf : IsDivFormWeakSolutionOn a U f 0 :=
    exrepl_solution_sub haU (isDivFormWeakSolutionOn_restrict hU.isOpen hQ hu) ht
  -- the three solutions on the annulus
  let f₁ : H1Function R := f.restrict hRo hRU
  let e : H1Function R := t.restrict hRo hRU - v.restrict hRo hRD
  have hagR : ∀ᵐ p ∂volume.restrict R, a p = a' p := by
    filter_upwards [ae_restrict_mem hRo.measurableSet, ae_restrict_of_ae_restrict_of_subset hRD hag]
      with p hp hpa
    refine hpa fun hpQ ↦ ?_
    rw [mem_cube_iff_norm_sub_lt] at hpQ
    linarith only [hp.1, hpQ, zpow_pos (three_pos : (0 : ℝ) < 3) i]
  have hvR : IsDivFormWeakSolutionOn a R (v.restrict hRo hRD) 0 :=
    exrepl_solution_congr hagR (isDivFormWeakSolutionOn_restrict hRo hRD hv)
  have hf₁ : IsDivFormWeakSolutionOn a R f₁ 0 := isDivFormWeakSolutionOn_restrict hRo hRU hf
  have he : IsDivFormWeakSolutionOn a R e 0 :=
    exrepl_solution_sub haR (isDivFormWeakSolutionOn_restrict hRo hRU ht) hvR
  have hfgrad (p : Vec d) : f.grad p = u.grad p - t.grad p :=
    congrFun (H1Function.sub_grad (u.restrict hU.isOpen hQ) t) p
  have hegrad (p : Vec d) : e.grad p = t.grad p - v.grad p :=
    congrFun (H1Function.sub_grad (t.restrict hRo hRU) (v.restrict hRo hRD)) p
  have hsum : f₁ + e = (u - v).restrict hRo hRD := by
    refine H1Function.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
    · have h₁ : f₁.toFun p = u.toFun p - t.toFun p :=
        congrFun (H1Function.sub_toFun (u.restrict hU.isOpen hQ) t) p
      have h₂ : e.toFun p = t.toFun p - v.toFun p :=
        congrFun (H1Function.sub_toFun (t.restrict hRo hRU) (v.restrict hRo hRD)) p
      have h₃ : ((u - v).restrict hRo hRD).toFun p = u.toFun p - v.toFun p :=
        congrFun (H1Function.sub_toFun u v) p
      rw [H1Function.add_toFun, h₃, ← sub_add_sub_cancel _ (t.toFun p), ← h₁, ← h₂]
    · have h₃ : ((u - v).restrict hRo hRD).grad p = u.grad p - v.grad p :=
        congrFun (H1Function.sub_grad u v) p
      rw [H1Function.add_grad, h₃, ← sub_add_sub_cancel _ (t.grad p), ← hfgrad, ← hegrad]
      rfl
  have hs : IsDivFormWeakSolutionOn a R (f₁ + e) 0 := by
    have h := exrepl_solution_sub haR (isDivFormWeakSolutionOn_restrict hRo hRD hu) hvR
    rw [hsum]
    exact h
  obtain ⟨c₁, c₂, hflux⟩ := qordAnnulus_flux_difference haR hBL hf₁ he hs
  -- the two tests
  obtain ⟨hI₂, hE₂⟩ := qordAnnulus_test_outside hD Metric.isOpen_ball hη hηc (hηU.trans hQ)
    (fun p hp ↦ exreplCutoff_eq_one x i hp) ha hsym
    (hag.mono fun p hp hpO ↦ hp fun hpQ ↦ hpO (cube_subset_ball x i hpQ)) hu hv hw c₂
  obtain ⟨hI₁, hE₁⟩ := qordAnnulus_test_inside hU hη hηc hηU haU
    (ae_restrict_of_ae_restrict_of_subset hQ hsym) hf c₁
  rw [qordAnnulus_setIntegral_flux hD.isOpen.measurableSet hRD] at hE₂
  rw [qordAnnulus_setIntegral_flux hU.isOpen.measurableSet hRU] at hE₁
  rw [hsum] at hflux
  let L₂ := fun p ↦ (1 - η p) * (ν * vecNormSq ((u - v).grad p))
  let L₁ := fun p ↦ η p * (ν * vecNormSq (f.grad p))
  have hL₂ (p : Vec d) : 0 ≤ L₂ p :=
    mul_nonneg (sub_nonneg.2 (h01 p).2) (mul_nonneg hν (vecNormSq_nonneg _))
  have hL₁ (p : Vec d) : 0 ≤ L₁ p := mul_nonneg (h01 p).1 (mul_nonneg hν (vecNormSq_nonneg _))
  have hR₂ : IntegrableOn L₂ R := hI₂.mono_measure (Measure.restrict_mono hRD le_rfl)
  have hR₁ : IntegrableOn L₁ R := hI₁.mono_measure (Measure.restrict_mono hRU le_rfl)
  have hsub : (∫ p in R, (L₂ p + L₁ p)) ≤ (∫ p in D, L₂ p) + ∫ p in U, L₁ p := by
    rw [integral_add hR₂ hR₁]
    exact add_le_add (setIntegral_mono_set hI₂ (.of_forall hL₂) (.of_forall hRD))
      (setIntegral_mono_set hI₁ (.of_forall hL₁) (.of_forall hRU))
  have hV := qordAnnulus_energy_integrable e ν
  have hmaj : IntegrableOn (fun p ↦ 2 * (L₂ p + L₁ p) + 2 * (ν * vecNormSq (e.grad p))) R :=
    ((hR₂.add hR₁).const_mul 2).add (hV.const_mul 2)
  have hmajI : ∫ p in R, (2 * (L₂ p + L₁ p) + 2 * (ν * vecNormSq (e.grad p))) =
      2 * (∫ p in R, (L₂ p + L₁ p)) + 2 * ∫ p in R, ν * vecNormSq (e.grad p) :=
    (integral_add ((hR₂.add hR₁).const_mul 2) (hV.const_mul 2)).trans
      (congrArg₂ (· + ·) (integral_const_mul 2 _) (integral_const_mul 2 _))
  have hpt (p : Vec d) := exrepl_energy_bound hν (h01 p).1 (h01 p).2 (f.grad p) (-(e.grad p))
  have hneg (z : Vec d) : vecNormSq (-z) = vecNormSq z := by simp [vecNormSq, vecDot]
  have hgrad (p : Vec d) : f.grad p - -(e.grad p) = (u - v).grad p := by
    rw [sub_neg_eq_add]
    exact congrFun (congrArg H1Function.grad hsum) p
  simp only [hneg, hgrad] at hpt
  have hEf : (∫ p in R, ν * vecNormSq (f₁.grad p)) ≤
      2 * (∫ p in R, (L₂ p + L₁ p)) + 2 * ∫ p in R, ν * vecNormSq (e.grad p) := by
    rw [← hmajI]
    exact integral_mono (qordAnnulus_energy_integrable f₁ ν) hmaj fun p ↦ (hpt p).1
  have hEw : (∫ p in R, ν * vecNormSq ((u - v).grad p)) ≤
      2 * (∫ p in R, (L₂ p + L₁ p)) + 2 * ∫ p in R, ν * vecNormSq (e.grad p) := by
    rw [← hmajI]
    exact integral_mono (qordAnnulus_energy_integrable ((u - v).restrict hRo hRD) ν) hmaj
      fun p ↦ (hpt p).2
  have hmain := exrepl_multi_algebra (ι := Unit) (A := fun _ ↦ A)
    (Eu := fun _ ↦ ∫ p in R, ν * vecNormSq ((u - v).grad p))
    (V := fun _ ↦ ∫ p in R, ν * vecNormSq (e.grad p))
    (Ew := fun _ ↦ ∫ p in R, ν * vecNormSq (f₁.grad p)) (Ia := fun _ ↦ ∫ p in R, (L₂ p + L₁ p))
    (I := (∫ p in D, L₂ p) + ∫ p in U, L₁ p) (fun _ ↦ hA)
    (fun _ ↦ integral_nonneg fun p ↦ mul_nonneg hν (vecNormSq_nonneg _))
    (fun _ ↦ integral_nonneg fun p ↦ add_nonneg (hL₂ p) (hL₁ p)) (fun _ ↦ hEw) (fun _ ↦ hEf)
    (by simpa only [Finset.univ_unique, Finset.sum_singleton] using hsub)
    (by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [show (∫ p in D, L₂ p) = _ from hE₂, show (∫ p in U, L₁ p) = _ from hE₁, ← sub_eq_add_neg]
      exact hflux)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hmain
  have hQL : ∫ p in cube x i, ν * vecNormSq (f.grad p) = ∫ p in cube x i, L₁ p :=
    setIntegral_congr_fun (compare_cube_domain x i).1.isOpen.measurableSet fun p hp ↦ by
      change _ = exreplCutoff x i p * _
      rw [exreplCutoff_eq_one x i (cube_subset_ball x i hp), one_mul]
  simp only [← hfgrad, ← hegrad]
  calc
    _ = ∫ p in cube x i, L₁ p := hQL
    _ ≤ ∫ p in U, L₁ p := setIntegral_mono_set hI₁ (.of_forall hL₁) (.of_forall hQU)
    _ ≤ (∫ p in D, L₂ p) + ∫ p in U, L₁ p := le_add_of_nonneg_left (integral_nonneg hL₂)
    _ ≤ _ := hmain

end QuenchedIntermittency
