module

public import AZCondensed.Defs.Interface.FreshTensorAt
public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Slopes.Matrix.AffineWeight
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
import AZCondensed.Slopes.Conditional.Representation
import AZCondensed.Prelim.Cubes.Geometry

/-! # The finite shell expansion of the linear slope -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

/-- The contribution of a single shell to the linear slope, in the two ranges
of the proof of Proposition 8.2. -/
@[expose] noncomputable def linearSlopeShell (M : ABKModel d) (m L c : ℤ)
    (z z' : Vec d) (r : ℤ) (j : ShellField d) : Mat d :=
  if r ≤ L then
    (sigmaBar M c)⁻¹ • affineFitAverage z' c (oneShellTensor 0 m j - oneShellTensor z L j)
  else
    (sigmaBar M c)⁻¹ • affineFitAverage z' c (oneShellTensor 0 m j) -
    (sigmaBar M L)⁻¹ • volumeAverageMat (cube z (L - 2)) (oneShellTensor 0 m j)

theorem oneShellTensor_entry_integrableOn (z : Vec d) (m : ℤ) (j : ShellField d)
    (i l : Fin d) : IntegrableOn (fun x ↦ oneShellTensor z m j x i l) (cube z m) := by
  let : IsFiniteMeasure (volume.restrict (cube z m)) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z m).2.1.measure_lt_top.ne
  unfold oneShellTensor
  dsimp only
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
    (Lp.memLp (hilbertVectorL2ToVectorL2 _))).integrable one_le_two

omit [NeZero d] in
theorem integrableOn_affineFitWeight_mul {z : Vec d} {c : ℤ} {i : Fin d}
    {f : Vec d → ℝ} (hf : IntegrableOn f (cube z c)) :
    IntegrableOn (fun x ↦ affineFitWeight z c i x * f x) (cube z c) := by
  have hw : Continuous (affineFitWeight z c i) := by unfold affineFitWeight; fun_prop
  refine Integrable.bdd_mul hf hw.aestronglyMeasurable (c := 3 / 2) ?_
  filter_upwards [ae_restrict_mem (Model.cube_isDomain z c).1.measurableSet] with x hx
  obtain ⟨hl, hu⟩ := (affineFitWeight_normalized z c i).1 x hx
  simpa only [Real.norm_of_nonneg hl] using hu

private theorem average_shell_sum (M : ABKModel d) (z : Vec d) (m a : ℤ)
    (ω : ℤ → ShellField d) (i l : Fin d) {U : Set (Vec d)} (hU : U ⊆ cube z m)
    (w : Vec d → ℝ)
    (hi : ∀ r : ℤ, IntegrableOn (fun x ↦ w x * oneShellTensor z m (ω r) x i l) U)
    (he : freshTensor M z m (m - a).toNat ω =ᵐ[volume.restrict (cube z m)]
      (fun x ↦ (sigmaBar M a)⁻¹ • ∑ r ∈ Finset.Ioc a m, oneShellTensor z m (ω r) x)) :
    IntegrableOn (fun x ↦ w x * freshTensor M z m (m - a).toNat ω x i l) U ∧
    volumeAverage U (fun x ↦ w x * freshTensor M z m (m - a).toNat ω x i l) =
      (sigmaBar M a)⁻¹ * ∑ r ∈ Finset.Ioc a m,
        volumeAverage U (fun x ↦ w x * oneShellTensor z m (ω r) x i l) := by
  have hd : (fun x ↦ w x * freshTensor M z m (m - a).toNat ω x i l) =ᵐ[volume.restrict U]
      fun x ↦ (sigmaBar M a)⁻¹ * ∑ r ∈ Finset.Ioc a m,
        w x * oneShellTensor z m (ω r) x i l := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU he] with x hx
    rw [hx, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]
  refine ⟨((integrable_finsetSum _ (fun r _ ↦ hi r)).const_mul _).congr hd.symm, ?_⟩
  unfold volumeAverage
  rw [integral_congr_ae hd, integral_const_mul, integral_finsetSum _ (fun r _ ↦ hi r),
    ← Finset.mul_sum, mul_left_comm]

/-- The weighted-gradient formula gives the sum of the explicit shell
contributions once the fresh fields are expanded. -/
theorem twoLevelSigmaLin_eq_sum_linearSlopeShell_of_inputs
    (fresh_tensor_eq_sum_one_shell_tensor :
      ∀ (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d),
      (freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
        (fun x ↦ (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) ∧
      Continuous (freshTensorAt M z m g ω) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x) ∧
      (∀ x : cube z m, freshTensorAt M z m g ω x =
        (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensorAt z m (ω k) x))
    (M : ABKModel d) {m L c : ℤ} (hc : c ≤ L) (hL : L ≤ m) (z z' : Vec d)
    (hW : cube z L ⊆ cube (0 : Vec d) m) (hV : cube z' c ⊆ cube z L)
    (ω : ℤ → ShellField d) :
    twoLevelSigmaLin M m L c z z' ω =
      ∑ r ∈ Finset.Ioc c m, linearSlopeShell M m L c z z' r (ω r) := by
  have hU : cube z (L - 2) ⊆ cube (0 : Vec d) m :=
    ((Prelim.cube_subset_cube_iff (by omega : L - 2 ≤ L) z z).2 (by
      simp only [sub_self, norm_zero, mul_zero]
      exact sub_nonneg.mpr (zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) (show L - 2 ≤ L by omega)))).trans hW
  have hex (b : Vec d) {j a : ℤ} (ha : a ≤ j) :
      freshTensor M b j (j - a).toNat ω =ᵐ[volume.restrict (cube b j)]
        (fun x ↦ (sigmaBar M a)⁻¹ • ∑ r ∈ Finset.Ioc a j, oneShellTensor b j (ω r) x) := by
    have e : j - ((j - a).toNat : ℤ) = a := by omega
    simpa only [e] using (fresh_tensor_eq_sum_one_shell_tensor M b j (j - a).toNat ω).1
  rw [twoLevelSigmaLin_eq_affineFitAverage M m L c z z' hW hV,
    ← Finset.Ioc_union_Ioc_eq_Ioc hc hL, Finset.sum_union (by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_Ioc]
      omega)]
  ext i l
  let V := cube z' c
  let U := cube z (L - 2)
  let w := affineFitWeight z' c i
  let G (r : ℤ) (x : Vec d) := oneShellTensor 0 m (ω r) x i l
  let H (r : ℤ) (x : Vec d) := oneShellTensor z L (ω r) x i l
  let B := volumeAverage U (fun x ↦ freshTensor M 0 m (m - L).toNat ω x i l)
  have hg (r : ℤ) : IntegrableOn (fun x ↦ w x * G r x) V :=
    integrableOn_affineFitWeight_mul ((oneShellTensor_entry_integrableOn 0 m (ω r) i l).mono_set (hV.trans hW))
  have hh (r : ℤ) : IntegrableOn (fun x ↦ w x * H r x) V :=
    integrableOn_affineFitWeight_mul ((oneShellTensor_entry_integrableOn z L (ω r) i l).mono_set hV)
  obtain ⟨hF, hF'⟩ := average_shell_sum M 0 m c ω i l (hV.trans hW) w hg (hex 0 (hc.trans hL))
  obtain ⟨hE, hE'⟩ := average_shell_sum M z L c ω i l hV w hh (hex z hc)
  have hB : B = (sigmaBar M L)⁻¹ * ∑ r ∈ Finset.Ioc L m, volumeAverage U (G r) := by
    simpa only [one_mul] using (average_shell_sum M 0 m L ω i l hU (fun _ ↦ 1)
      (fun r ↦ by simpa only [one_mul] using
        (oneShellTensor_entry_integrableOn 0 m (ω r) i l).mono_set hU) (hex 0 hL)).2
  have hsep {f g : Vec d → ℝ} (hf : IntegrableOn f V) (hg' : IntegrableOn g V) :
      volumeAverage V (fun x ↦ f x - g x) = volumeAverage V f - volumeAverage V g := by
    simp only [volumeAverage, integral_sub hf hg', mul_sub]
  have hw := (affineFitWeight_normalized z' c i).2
  have havg : volumeAverage V (fun x ↦ w x * B) = B := by
    rw [volumeAverage, integral_mul_const, ← mul_assoc, ← volumeAverage, hw.2, one_mul]
  let F (x : Vec d) := w x * freshTensor M 0 m (m - c).toNat ω x i l
  let E (x : Vec d) := w x * freshTensor M z L (L - c).toNat ω x i l
  have hs : volumeAverage V (fun x ↦ F x - E x - w x * B) =
      volumeAverage V F - volumeAverage V E - B := by
    calc
      _ = volumeAverage V (fun x ↦ F x - E x) - volumeAverage V (fun x ↦ w x * B) :=
        hsep (f := fun x ↦ F x - E x) (g := fun x ↦ w x * B) (hF.sub hE) (hw.1.mul_const B)
      _ = _ := by rw [hsep (f := F) (g := E) hF hE, havg]
  change volumeAverage V (fun x ↦ w x *
      (freshTensor M 0 m (m - c).toNat ω x i l - freshTensor M z L (L - c).toNat ω x i l - B)) = _
  simp only [mul_sub]
  rw [show (fun x ↦ w x * freshTensor M 0 m (m - c).toNat ω x i l -
    w x * freshTensor M z L (L - c).toNat ω x i l - w x * B) =
      (fun x ↦ F x - E x - w x * B) from rfl, hs]
  change volumeAverage (cube z' c) _ - volumeAverage (cube z' c) _ - B = _
  rw [hF', hE', hB,
    ← Finset.Ioc_union_Ioc_eq_Ioc hc hL, Finset.sum_union (by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_Ioc]
      omega)]
  simp only [Matrix.add_apply, Matrix.sum_apply]
  have hlow :
      ∑ r ∈ Finset.Ioc c L, linearSlopeShell M m L c z z' r (ω r) i l =
        (sigmaBar M c)⁻¹ * ((∑ r ∈ Finset.Ioc c L, volumeAverage V (fun x ↦ w x * G r x)) -
          ∑ r ∈ Finset.Ioc c L, volumeAverage V (fun x ↦ w x * H r x)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [linearSlopeShell, ite_eq_left (Finset.mem_Ioc.1 hr).2]
    change (sigmaBar M c)⁻¹ * volumeAverage V (fun x ↦ w x * (G r x - H r x)) = _
    simp only [mul_sub]
    rw [hsep (hg r) (hh r), mul_sub]
  have hupp :
      ∑ r ∈ Finset.Ioc L m, linearSlopeShell M m L c z z' r (ω r) i l =
        (sigmaBar M c)⁻¹ * (∑ r ∈ Finset.Ioc L m, volumeAverage V (fun x ↦ w x * G r x)) -
        (sigmaBar M L)⁻¹ * ∑ r ∈ Finset.Ioc L m, volumeAverage U (G r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [linearSlopeShell, ite_eq_right (not_le_of_gt (Finset.mem_Ioc.1 hr).1)]
    rfl
  rw [hlow, hupp]
  ring

end AZCondensed.Slopes
