module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Defs.Error
import IntermittentField.Exponents.Replacement.Multi
import IntermittentField.Frozen.localComparison_harmonic
import IntermittentField.Frozen.localComparison_caccioppoli
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.Error
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.LocalBilinear
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.FaceTools
import AnomalousScaling.Prelim.Compare.Pairing

/-!
# Replacing the field in the local cube

Step 7.1 of the proof of Theorem 3.19 (`sections/12-order.tex:416`): the solution `v` for `a'` is replaced in
`U₀ = x + □_{i+2}` by the solution `t` for `a` with the same boundary values. Both are close to the harmonic
function with these boundary values, so `t - v` is of the size of the errors.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict
  normalizedL2On_sub_average_le_sub_const)

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The Dirichlet problem for `a` with the boundary values of `v`. -/
private theorem qordAnnulus_exists_replacement [NeZero d] {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) (v : H1Function (cube x l)) :
    ∃ (t : H1Function (cube x l)) (z : H10Function (cube x l)),
      IsDivFormWeakSolutionOn a (cube x l) t 0 ∧ z.toH1Function = t - v := by
  obtain ⟨hU, hne, -⟩ := compare_cube_domain x l
  obtain ⟨z, hz⟩ := compare_exists_dirichlet hU hne ha (exrepl_memLp_flux ha v)
  refine ⟨v + z.toH1Function, z, fun φ ↦ ?_, H1Function.ext ?_ ?_⟩
  · have hint (f : H1Function (cube x l)) := exrepl_integrable_dot (exrepl_memLp_flux ha f)
      φ.toH1Function.grad_memVectorL2
    simp only [H1Function.add_grad, matVecMul_add, vecDot_add_left, Pi.zero_apply, vecDot_zero_left,
      integral_zero, neg_zero]
    rw [integral_add (hint v) (hint z.toH1Function), hz φ, add_neg_cancel]
  · rw [H1Function.sub_toFun, H1Function.add_toFun]
    exact funext fun p ↦ (add_sub_cancel_left (v.toFun p) _).symm
  · rw [H1Function.sub_grad, H1Function.add_grad]
    exact funext fun p ↦ (add_sub_cancel_left (v.grad p) _).symm

/-- The replacement has at most a multiple of the energy of the original solution. -/
private theorem qordAnnulus_replacement_energy [NeZero d] {x : Vec d} {i : ℤ} {a a' : CoeffField d}
    (ha : IsUniformlyElliptic (cube x (i + 2)) a) {ν : ℝ} (hν : 0 ≤ ν)
    (hsym : ∀ᵐ p ∂volume.restrict (cube x (i + 2)), symmPart (a p) = ν • (1 : Mat d))
    (hag : ∀ᵐ p ∂volume.restrict (cube x (i + 2)), p ∉ cube x i → a p = a' p)
    {t v : H1Function (cube x (i + 2))} (ht : IsDivFormWeakSolutionOn a (cube x (i + 2)) t 0)
    (hv : IsDivFormWeakSolutionOn a' (cube x (i + 2)) v 0)
    (hz : ∃ z : H10Function (cube x (i + 2)), z.toH1Function = t - v) {A : ℝ} (hA : 1 ≤ A)
    (hBL : ∀ f g : H1Function (exreplAnnulus x i),
      IsDivFormWeakSolutionOn a (exreplAnnulus x i) f 0 →
      IsDivFormWeakSolutionOn a (exreplAnnulus x i) g 0 →
      ∃ c : ℝ, |∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
          (matVecMul (a p) (f.grad p)) * (g p - c)| ≤
        A * (√(∫ p in exreplAnnulus x i, ν * vecNormSq (f.grad p)) *
          √(∫ p in exreplAnnulus x i, ν * vecNormSq (g.grad p)))) :
    ∫ p in cube x (i + 2), ν * vecNormSq (t.grad p) ≤
      (18 * A ^ 2 + 2) * ∫ p in cube x (i + 2), ν * vecNormSq (v.grad p) := by
  have h := exrepl_energy_weighted_multi (compare_cube_domain x (i + 2)).1 (ι := Unit) (x := fun _ ↦ x)
    (i := i) (fun _ ↦ subset_rfl) (fun α β hne ↦ absurd (Subsingleton.elim α β) hne) ha hν hsym
    (hag.mono fun p hp h ↦ hp (h ())) ht hv hz (H := fun _ ↦ 0)
    (fun _ ↦ by rw [neg_zero]; exact Matrix.transpose_zero) (A := fun _ ↦ A) (fun _ ↦ hA)
    (fun _ ↦ by simpa only [sub_zero] using hBL)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  obtain ⟨hL, hle⟩ := h
  have hE (f : H1Function (cube x (i + 2))) :
      Integrable (fun p ↦ ν * vecNormSq (f.grad p)) (volume.restrict (cube x (i + 2))) :=
    (exrepl_integrable_dot f.grad_memVectorL2 f.grad_memVectorL2).const_mul ν
  have hmono := integral_mono (hE t) ((hL.const_mul 2).add ((hE v).const_mul 2)) fun p ↦ by
    have hp := (exrepl_energy_bound hν (exreplCutoff_mem_Icc x i p).1 (exreplCutoff_mem_Icc x i p).2
      (t.grad p) (v.grad p)).1
    simpa only [Pi.add_apply, H1Function.sub_grad] using hp
  have hsplit := (integral_add (hL.const_mul 2) ((hE v).const_mul 2)).trans
    (congrArg₂ (· + ·) (integral_const_mul 2 _) (integral_const_mul 2 _))
  have hann : ∫ p in exreplAnnulus x i, ν * vecNormSq (v.grad p) ≤
      ∫ p in cube x (i + 2), ν * vecNormSq (v.grad p) :=
    setIntegral_mono_set (hE v) (.of_forall fun p ↦ mul_nonneg hν (vecNormSq_nonneg _))
      (.of_forall (exreplAnnulus_subset x i))
  have hann' := mul_le_mul_of_nonneg_left hann (sq_nonneg A)
  have htot := hmono.trans_eq hsplit
  linarith only [htot, hle, hann']

/-- The oscillation of a difference is bounded through a third function. -/
private theorem qordAnnulus_osc_le_of_common {x : Vec d} {l : ℤ} (t v h : H1Function (cube x l)) :
    cubeOscillation (cube x l) l (fun p ↦ t.toFun p - v.toFun p) ≤
      (3 : ℝ) ^ (-l) * normalizedL2On (cube x l) (fun p ↦ t.toFun p - h.toFun p) +
        (3 : ℝ) ^ (-l) * normalizedL2On (cube x l) (fun p ↦ v.toFun p - h.toFun p) := by
  have htop := (compare_cube_domain x l).2.2.1
  have : IsFiniteMeasure (volume.restrict (cube x l)) := isFiniteMeasure_restrict.2 htop
  have hpos : 0 < volume (cube x l) := pos_iff_ne_zero.2 fun hz ↦ by
    have hvol := (compare_cube_domain x l).2.2.2
    rw [hz, ENNReal.toReal_zero] at hvol
    exact absurd hvol (by positivity : (0 : ℝ) < ((3 : ℝ) ^ l) ^ d).ne
  have hmem : MemLp (fun p ↦ t.toFun p - v.toFun p) 2 (volume.restrict (cube x l)) := t.memL2.sub v.memL2
  have hosc := normalizedL2On_sub_average_le_sub_const hpos htop (hmem.integrable one_le_two)
    hmem.integrable_sq 0
  simp only [sub_zero] at hosc
  have hadd := normalizedL2On_add_le (W := cube x l) (t.memL2.sub h.memL2) (h.memL2.sub v.memL2)
  simp only [Pi.sub_apply, sub_add_sub_cancel] at hadd
  have hcomm := normalizedL2On_sub_comm (cube x l) h.toFun v.toFun
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (hosc.trans (hadd.trans (add_le_add_right ?_ _)))
    (zpow_nonneg zero_le_three _)
  exact hcomm.le

/-- **Step 7.1.** If the errors of `a` and `a'` on `x + □_{i+4}` are at most `δ₁`, a solution `v` for `a'`
there has a replacement `t` for `a` in `x + □_{i+2}` within `C δ₁ M(v)` of it. -/
theorem qordAnnulus_local_replacement (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (x : Vec d) (i : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a a' : CoeffField d, IsUniformlyElliptic (cube x (i + 4)) a →
      IsUniformlyElliptic (cube x (i + 4)) a' →
      (∀ᵐ p ∂volume.restrict (cube x (i + 4)), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube x (i + 4)), symmPart (a' p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube x (i + 4)), p ∉ cube x i → a p = a' p) →
      ∀ δ₁ : ℝ, δ₁ ≤ ε → homogErrorS (1 / 128) 1 x (i + 4) a σ ≤ δ₁ →
      homogErrorS (1 / 128) 1 x (i + 4) a' σ ≤ δ₁ →
      ∀ v : H1Function (cube x (i + 4)), IsDivFormWeakSolutionOn a' (cube x (i + 4)) v 0 →
      ∃ t : H1Function (cube x (i + 2)), IsDivFormWeakSolutionOn a (cube x (i + 2)) t 0 ∧
        cubeOscillation (cube x (i + 2)) (i + 2) (fun p ↦ t.toFun p - v.toFun p) ≤
          C * δ₁ * cubeOscillation (cube x (i + 4)) (i + 4) v.toFun := by
  obtain ⟨K, hK, HK⟩ := qordAnnulus_local_error d
  obtain ⟨A, ε, hA, hε, HA⟩ := qordAnnulus_bilinear d hd
  obtain ⟨Cc, HCc⟩ := localComparison_caccioppoli d hd
  obtain ⟨Ch, HCh⟩ := localComparison_harmonic d hd
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let B := √(18 * A ^ 2 + 2)
  refine ⟨(|Ch| + 1) * K * ((B + 1) * (4 * (|Cc| + 1))), min ε 1, by positivity,
    lt_min hε one_pos, ?_⟩
  intro x i ν σ hν hσ a a' ha ha' hsym hsym' hag δ₁ hδ₁ herr herr' v hv
  let U := cube x (i + 2)
  have hUo : IsOpen U := (compare_cube_domain x (i + 2)).1.isOpen
  have hUU : U ⊆ cube x (i + 4) := compare_cube_mono x (by omega)
  have haU := compare_isUniformlyElliptic_mono ha hUU
  have haU' := compare_isUniformlyElliptic_mono ha' hUU
  have hsymU := ae_restrict_of_ae_restrict_of_subset hUU hsym
  have hsymU' := ae_restrict_of_ae_restrict_of_subset hUU hsym'
  have hδ0 : 0 ≤ δ₁ := (homogErrorS_nonneg (by norm_num) ..).trans herr
  let v₀ : H1Function U := v.restrict hUo hUU
  have hv₀ : IsDivFormWeakSolutionOn a' U v₀ 0 := isDivFormWeakSolutionOn_restrict hUo hUU hv
  obtain ⟨t, z, ht, hz⟩ := qordAnnulus_exists_replacement haU v₀
  obtain ⟨h, hh, w, hw, -⟩ := compare_exists_harmonic one_pos v₀
  simp only [one_smul] at hh
  refine ⟨t, ht, ?_⟩
  let M := cubeOscillation (cube x (i + 4)) (i + 4) v.toFun
  let X (f : H1Function U) := (√σ)⁻¹ * (√ν * √(volumeAverage U fun p ↦ vecNormSq (f.grad p)))
  have hX0 (f : H1Function U) : 0 ≤ X f := by positivity
  have hM : 0 ≤ M := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  -- the energies of `v` and `t`
  have hXv : X v₀ ≤ 4 * (|Cc| + 1) * M := by
    have hc := HCc x (i + 4) a' ha' ν hν hsym' σ hσ v hv
    rw [show i + 4 - 2 = i + 2 by ring] at hc
    have he : homogErrorS (1 / 8) 1 x (i + 4) a' σ ≤ 1 :=
      (homogErrorS_antitone (by norm_num) (by norm_num) 1 x (i + 4) a' σ).trans
        (herr'.trans (hδ₁.trans (min_le_right _ _)))
    have he0 : 0 ≤ homogErrorS (1 / 8) 1 x (i + 4) a' σ := homogErrorS_nonneg (by norm_num) ..
    have hsq : (1 + homogErrorS (1 / 8) 1 x (i + 4) a' σ) ^ 2 ≤ 4 := by
      nlinarith only [he, he0]
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [mul_comm 4]
    exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hsq (sq_nonneg _)
      (by positivity)
  have hXt : X t ≤ B * X v₀ := by
    have hE := qordAnnulus_replacement_energy haU hν.le hsymU
      (ae_restrict_of_ae_restrict_of_subset hUU hag) ht hv₀ ⟨z, hz⟩ hA
      (HA x i ν σ hν hσ a ha hsym (herr.trans (hδ₁.trans (min_le_left _ _))))
    rw [integral_const_mul, integral_const_mul, mul_left_comm] at hE
    have hE' := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hE hν)
      (inv_nonneg.2 (ENNReal.toReal_nonneg : 0 ≤ (volume U).toReal))
    rw [mul_left_comm] at hE'
    have hs := Real.sqrt_le_sqrt hE'
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 18 * A ^ 2 + 2)] at hs
    have hfin := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (√σ)⁻¹ * √ν)
    calc X t = (√σ)⁻¹ * √ν * √((volume U).toReal⁻¹ * ∫ p in U, vecNormSq (t.grad p)) :=
          (mul_assoc _ _ _).symm
      _ ≤ _ := hfin
      _ = B * X v₀ := by
        change _ = B * ((√σ)⁻¹ * (√ν * √((volume U).toReal⁻¹ * ∫ p in U, vecNormSq (v₀.grad p))))
        ring
  -- both are close to the harmonic function
  have hclose (b : CoeffField d) (hb : IsUniformlyElliptic (cube x (i + 4)) b)
      (hbs : ∀ᵐ p ∂volume.restrict U, symmPart (b p) = ν • (1 : Mat d))
      (hbe : homogErrorS (1 / 128) 1 x (i + 4) b σ ≤ δ₁) (f : H1Function U)
      (hf : IsDivFormWeakSolutionOn b U f 0)
      (hbd : ∃ w₀ : H10Function U, w₀.toH1Function.toFun =ᵐ[volume.restrict U]
        fun p ↦ h.toFun p - f.toFun p) :
      (3 : ℝ) ^ (-(i + 2)) * normalizedL2On U (fun p ↦ f.toFun p - h.toFun p) ≤
        (|Ch| + 1) * K * δ₁ * X f := by
    have hc := HCh x (i + 2) b (compare_isUniformlyElliptic_mono hb hUU) ν hν hbs σ hσ f hf h hh hbd x
      (compare_cube_mono x (by omega))
    refine ((le_add_of_nonneg_right (Book.Ch02.vecNorm_nonneg _)).trans hc).trans
      (mul_le_mul_of_nonneg_right ?_ (hX0 f))
    have he := (HK x x i (i + 2) (by omega) (by omega) (by rw [sub_self, norm_zero]; positivity) b hb σ hσ
      (1 / 16) (by norm_num)).trans (mul_le_mul_of_nonneg_left hbe hK0.le)
    rw [mul_assoc]
    exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) he
      (homogErrorS_nonneg (by norm_num) ..) (by positivity)
  have hbt : ∃ w₀ : H10Function U, w₀.toH1Function.toFun =ᵐ[volume.restrict U]
      fun p ↦ h.toFun p - t.toFun p := by
    obtain ⟨y, hy⟩ := memH10_sub w.memH10 z.memH10
    refine ⟨y, .of_forall fun p ↦ ?_⟩
    have hzp : z.toH1Function.toFun p = t.toFun p - v₀.toFun p := by rw [hz, H1Function.sub_toFun]
    rw [hy]
    beta_reduce
    rw [hw, hzp]
    ring
  have hbv : ∃ w₀ : H10Function U, w₀.toH1Function.toFun =ᵐ[volume.restrict U]
      fun p ↦ h.toFun p - v₀.toFun p :=
    ⟨w, .of_forall fun p ↦ (sub_eq_of_eq_add' (hw p)).symm⟩
  have h₁ := hclose a ha hsymU herr t ht hbt
  have h₂ := hclose a' ha' hsymU' herr' v₀ hv₀ hbv
  have hXsum : X t + X v₀ ≤ (B + 1) * (4 * (|Cc| + 1)) * M := by
    calc X t + X v₀ ≤ (B + 1) * X v₀ := by linarith only [hXt]
      _ ≤ (B + 1) * (4 * (|Cc| + 1) * M) := mul_le_mul_of_nonneg_left hXv (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (|Ch| + 1) * K * δ₁ * X t + (|Ch| + 1) * K * δ₁ * X v₀ :=
      (qordAnnulus_osc_le_of_common t v₀ h).trans (add_le_add h₁ h₂)
    _ = (|Ch| + 1) * K * δ₁ * (X t + X v₀) := by ring
    _ ≤ (|Ch| + 1) * K * δ₁ * ((B + 1) * (4 * (|Cc| + 1)) * M) :=
      mul_le_mul_of_nonneg_left hXsum (by positivity)
    _ = _ := by ring

end QuenchedIntermittency
