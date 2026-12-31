module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Defs.Error
import IntermittentField.Exponents.Replacement.Bilinear.Cube
import IntermittentField.Exponents.Joining.Chain.Det
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.AnnularEnergy
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.CrossTerm
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.Error
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.LocalBilinear
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.LocalReplacement
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.A2.ReadoutScaling
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.Faces

/-!
# Decoupling across an annulus

Step 7 of the proof of Theorem 3.19 (`sections/12-order.tex:409-426`, `e.ord7.annulus`): changing the field inside a
cube `Q = x + □_i` changes the oscillation of the solution about a unit affine function by at most a multiple of the
homogenization errors on `x + □_{i+4}`. The constants depend on `d` only.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem qordAnnulus_osc_nonneg (Q : Set (Vec d)) (l : ℤ) (f : Vec d → ℝ) :
    0 ≤ cubeOscillation Q l f :=
  mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)

/-- Conversion of the energy bound on the changed cube into an oscillation bound. -/
private theorem qordAnnulus_scale_algebra {I V W E M C σ B s : ℝ} (hV : 0 < V) (hσ : 0 < σ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hE : E = V⁻¹ * I) (hI : I ≤ B * σ * W * M ^ 2) (hW : W = s * V)
    (hB : 0 ≤ B) (hs : 0 ≤ s) :
    C * (√σ)⁻¹ * √E ≤ C * √(B * s) * M := by
  have hE' : E ≤ (B * s) * σ * M ^ 2 := by
    rw [hE, inv_mul_le_iff₀ hV]
    refine hI.trans_eq ?_
    rw [hW]
    ring
  have h := Real.sqrt_le_sqrt hE'
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hM] at h
  have hσ' := Real.sqrt_pos.2 hσ
  calc C * (√σ)⁻¹ * √E ≤ C * (√σ)⁻¹ * (√(B * s) * √σ * M) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- Step 7.4: the oscillation of `u - t` in the changed cube, from Steps 7.2 and 7.3. -/
private theorem qordAnnulus_inner_osc (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (D : Set (Vec d)), IsOpenBoundedConvexDomain D → ∀ (x : Vec d) (i : ℤ),
      cube x (i + 4) ⊆ D → ∀ ν σ : ℝ, 0 < ν → 0 < σ → ∀ a a' : CoeffField d, IsUniformlyElliptic D a →
      (∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict D, p ∉ cube x i → a p = a' p) →
      homogErrorS (1 / 128) 1 x (i + 4) a σ ≤ ε →
      ∀ u v : H1Function D, IsDivFormWeakSolutionOn a D u 0 → IsDivFormWeakSolutionOn a' D v 0 →
      (∃ w : H10Function D, w.toH1Function = u - v) →
      ∀ t : H1Function (cube x (i + 2)), IsDivFormWeakSolutionOn a (cube x (i + 2)) t 0 →
      cubeOscillation (cube x i) i (fun p ↦ u.toFun p - t.toFun p) ≤
        C * cubeOscillation (cube x (i + 2)) (i + 2) (fun p ↦ t.toFun p - v.toFun p) := by
  obtain ⟨K, hK, HK⟩ := qordAnnulus_local_error d
  obtain ⟨A, ε, hA, hε, HA⟩ := qordAnnulus_bilinear d hd
  obtain ⟨Ce, ε', hCe, hε', HCe⟩ := qordAnnulus_difference_energy d
  obtain ⟨Co, hCo, HCo⟩ := exrepl_bil_osc d
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨Co * 2 * √(9 * A ^ 2 * Ce * 9 ^ d) + 1, min ε (min ε' K⁻¹), by positivity,
    lt_min hε (lt_min hε' (inv_pos.2 hK0)), ?_⟩
  intro D hD x i hUD ν σ hν hσ a a' ha hsym hag herr u v hu hv hw t ht
  let U := cube x (i + 2)
  have hUo : IsOpen U := (compare_cube_domain x (i + 2)).1.isOpen
  have hUU : U ⊆ cube x (i + 4) := compare_cube_mono x (by omega)
  have hUD' : U ⊆ D := hUU.trans hUD
  have hQU : cube x i ⊆ U := compare_cube_mono x (by omega)
  have haS := compare_isUniformlyElliptic_mono ha hUD
  have haU := compare_isUniformlyElliptic_mono ha hUD'
  let e : H1Function U := t - v.restrict hUo hUD'
  let f : H1Function U := u.restrict hUo hUD' - t
  have hef : e.toFun = fun p ↦ t.toFun p - v.toFun p := H1Function.sub_toFun t (v.restrict hUo hUD')
  have heg : e.grad = fun p ↦ t.grad p - v.grad p := H1Function.sub_grad t (v.restrict hUo hUD')
  have hff : f.toFun = fun p ↦ u.toFun p - t.toFun p := H1Function.sub_toFun (u.restrict hUo hUD') t
  have hfg : f.grad = fun p ↦ u.grad p - t.grad p := H1Function.sub_grad (u.restrict hUo hUD') t
  have hf : IsDivFormWeakSolutionOn a U f 0 :=
    exrepl_solution_sub haU (isDivFormWeakSolutionOn_restrict hUo hUD' hu) ht
  have hcross := qordAnnulus_cross_energy hD hUD' ha hν.le hsym hag hu hv hw ht hA
    (HA x i ν σ hν hσ a haS (ae_restrict_of_ae_restrict_of_subset hUD hsym)
      (herr.trans (min_le_left _ _)))
  have hann := (HCe x i ν σ hν hσ a a' haS (ae_restrict_of_ae_restrict_of_subset hUD' hsym)
    (ae_restrict_of_ae_restrict_of_subset hUD' hag)
    (herr.trans ((min_le_right _ _).trans (min_le_left _ _))) t (v.restrict hUo hUD') ht
    (isDivFormWeakSolutionOn_restrict hUo hUD' hv)).2
  change ∫ p in exreplAnnulus x i, ν * vecNormSq (e.grad p) ≤
    Ce * σ * ((3 : ℝ) ^ (i + 2)) ^ d * cubeOscillation U (i + 2) e.toFun ^ 2 at hann
  rw [heg, hef] at hann
  set M := cubeOscillation U (i + 2) (fun p ↦ t.toFun p - v.toFun p) with hMdef
  have hM : 0 ≤ M := qordAnnulus_osc_nonneg _ _ _
  have hZ : 1 + homogErrorS (1 / 32) 1 x i a σ ≤ 2 := by
    have h := (HK x x i i (by omega) (by omega) (by rw [sub_self, norm_zero]; positivity) a haS σ hσ
      (1 / 32) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (herr.trans ((min_le_right _ _).trans (min_le_right _ _))) hK0.le)
    rw [mul_inv_cancel₀ hK0.ne'] at h
    linarith only [h]
  have hosc := HCo hUo x i (by rw [compare_rotCube_one]; exact hQU) a haU ν hν
    (ae_restrict_of_ae_restrict_of_subset hUD' hsym) σ 2 hσ hZ f hf
  rw [compare_rotCube_one, hff, hfg] at hosc
  have hV : 0 < ((3 : ℝ) ^ i) ^ d := by positivity
  have hEI : ν * volumeAverage (cube x i) (fun p ↦ vecNormSq (u.grad p - t.grad p)) =
      (((3 : ℝ) ^ i) ^ d)⁻¹ * ∫ p in cube x i, ν * vecNormSq (u.grad p - t.grad p) := by
    rw [← exjchain_avg (TwoLevel.chain_volume_cube x i) hV, inv_mul_cancel_left₀ hV.ne']
  have hI : ∫ p in cube x i, ν * vecNormSq (u.grad p - t.grad p) ≤
      9 * A ^ 2 * Ce * σ * ((3 : ℝ) ^ (i + 2)) ^ d * M ^ 2 := by
    refine hcross.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hann (sq_nonneg A)) (by norm_num)).trans_eq ?_)
    ring
  have hW : ((3 : ℝ) ^ (i + 2)) ^ d = 9 ^ d * ((3 : ℝ) ^ i) ^ d := by
    rw [zpow_add₀ three_ne_zero, mul_pow, mul_comm]
    norm_num
  have halg := qordAnnulus_scale_algebra hV hσ (by positivity : 0 ≤ Co * 2) hM hEI hI hW
    (by positivity) (by positivity)
  have h3 : 0 < (3 : ℝ) ^ i := zpow_pos three_pos _
  calc cubeOscillation (cube x i) i (fun p ↦ u.toFun p - t.toFun p)
      ≤ (3 : ℝ) ^ (-i) * (Co * (3 : ℝ) ^ i * 2 * (√σ)⁻¹ *
          √(ν * volumeAverage (cube x i) fun p ↦ vecNormSq (u.grad p - t.grad p))) :=
        mul_le_mul_of_nonneg_left hosc (zpow_nonneg zero_le_three _)
    _ = Co * 2 * (√σ)⁻¹ * √(ν * volumeAverage (cube x i) fun p ↦ vecNormSq (u.grad p - t.grad p)) := by
        rw [zpow_neg]
        field_simp
    _ ≤ Co * 2 * √(9 * A ^ 2 * Ce * 9 ^ d) * M := halg
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM

/-- The oscillation in a small concentric cube, with the exponent of `e.ord7.annulus`. -/
private theorem qordAnnulus_osc_descend {x : Vec d} {i j m : ℤ} (hjm : j ≤ m) (hm : m ≤ i + 4)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x m))) :
    cubeOscillation (cube x j) j f ≤ (3 : ℝ) ^ (4 * (1 + (d : ℝ) / 2)) *
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j)) * cubeOscillation (cube x m) m f := by
  have h := LocalStability.collar_cubeOscillation_le (compare_cube_mono x hjm) hf
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (qordAnnulus_osc_nonneg _ _ _))
  rw [← Real.rpow_add three_pos]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hm' : (m : ℝ) ≤ i + 4 := by exact_mod_cast hm
  have hd0 : (0 : ℝ) ≤ 1 + (d : ℝ) / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hm' hd0
  linarith only [this]

/-- The oscillation of `u - ℓ` splits through `t` and `v`. -/
private theorem qordAnnulus_osc_split (x : Vec d) (j : ℤ) {u t v ℓ : Vec d → ℝ}
    (h₁ : MemLp (fun p ↦ u p - t p) 2 (volume.restrict (cube x j)))
    (h₂ : MemLp (fun p ↦ t p - v p) 2 (volume.restrict (cube x j)))
    (h₃ : MemLp (fun p ↦ v p - ℓ p) 2 (volume.restrict (cube x j))) :
    cubeOscillation (cube x j) j (fun p ↦ u p - ℓ p) ≤
      cubeOscillation (cube x j) j (fun p ↦ u p - t p) +
        (cubeOscillation (cube x j) j (fun p ↦ t p - v p) +
          cubeOscillation (cube x j) j (fun p ↦ v p - ℓ p)) := by
  have hadd {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x j)))
      (hg : MemLp g 2 (volume.restrict (cube x j))) :
      cubeOscillation (cube x j) j (fun p ↦ f p + g p) ≤
        cubeOscillation (cube x j) j f + cubeOscillation (cube x j) j g := by
    have h := FirstOrder.osa_cubeOscillation_sub_le x j hf (hg.const_mul (-1))
    have hs := TwoLevel.twoLevel_cubeOscillation_smul (-1) (cube x j) j g
    rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_eq_ofReal_iff
      (qordAnnulus_osc_nonneg _ _ _) (qordAnnulus_osc_nonneg _ _ _)] at hs
    rw [hs] at h
    simpa only [neg_one_mul, sub_neg_eq_add] using h
  have h := hadd h₁ (h₂.add h₃)
  simp only [Pi.add_apply, sub_add_sub_cancel] at h
  have h' := hadd h₂ h₃
  simp only [sub_add_sub_cancel] at h'
  refine h.trans (add_le_add_right ?_ _)
  exact (le_of_eq (congrArg _ (funext fun p ↦ sub_add_sub_cancel _ _ _))).trans h'

/-- **Decoupling across an annulus** (Step 7, `e.ord7.annulus`), `d ≥ 2`. The fields `a` and `a'` have symmetric
part `ν Id` and agree off `x + □_i`; the solutions `u` and `u'` in `z + □_l` have the same boundary values. If the
errors of both fields on `x + □_{i+4}` are at most `δ₁` and `u'` is within `δ₀` of a unit affine function there,
then `u` is close to the same affine function in the concentric cubes `x + □_j`, `j ≤ i`. -/
theorem qordAnnulusDecouple (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ (z x : Vec d) (l i j : ℤ), j ≤ i →
      cube x (i + 4) ⊆ cube z l → ∀ ν σ : ℝ, 0 < ν → 0 < σ → ∀ a a' : CoeffField d,
      IsUniformlyElliptic (cube z l) a → IsUniformlyElliptic (cube z l) a' →
      (∀ᵐ p ∂volume.restrict (cube z l), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube z l), symmPart (a' p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube z l), p ∉ cube x i → a p = a' p) →
      ∀ u u' : H1Function (cube z l), IsDivFormWeakSolutionOn a (cube z l) u 0 →
      IsDivFormWeakSolutionOn a' (cube z l) u' 0 →
      (∃ w : H10Function (cube z l), w.toH1Function = u - u') →
      ∀ e : Vec d, Book.Ch02.vecNorm e = 1 → ∀ δ₀ δ₁ : ℝ, δ₀ ≤ 1 / 4 → δ₁ ≤ δ →
      homogErrorS (1 / 128) 1 x (i + 4) a σ ≤ δ₁ → homogErrorS (1 / 128) 1 x (i + 4) a' σ ≤ δ₁ →
      cubeOscillation (cube x (i + 4)) (i + 4) (fun p ↦ u'.toFun p - vecDot e p) ≤ δ₀ →
      cubeOscillation (cube x j) j (fun p ↦ u.toFun p - vecDot e p) ≤
        C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j)) * (δ₀ + δ₁) := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, H₁⟩ := qordAnnulus_local_replacement d hd
  obtain ⟨C₂, ε₂, hC₂, hε₂, H₂⟩ := qordAnnulus_inner_osc d hd
  let P : ℝ := (3 : ℝ) ^ (4 * (1 + (d : ℝ) / 2))
  have hP : 1 ≤ P := Real.one_le_rpow (by norm_num) (by positivity)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  refine ⟨P * ((C₂ + 1) * (2 * C₁) + 1), min (1 / 4) (min ε₁ ε₂),
    one_le_mul_of_one_le_of_one_le hP (le_add_of_nonneg_left (by positivity)),
    lt_min (by norm_num) (lt_min hε₁ hε₂), min_le_left _ _, ?_⟩
  intro z x l i j hji hUD ν σ hν hσ a a' ha ha' hsym hsym' hag u u' hu hu' hw e he δ₀ δ₁ hδ₀ hδ₁ herr herr'
    hosc
  have hD := (compare_cube_domain z l).1
  have hUo : IsOpen (cube x (i + 4)) := (compare_cube_domain x (i + 4)).1.isOpen
  have hUU : cube x (i + 2) ⊆ cube x (i + 4) := compare_cube_mono x (by omega)
  have hδ0 : 0 ≤ δ₁ := (homogErrorS_nonneg (by norm_num) ..).trans herr
  have hδ0' : 0 ≤ δ₀ := (qordAnnulus_osc_nonneg _ _ _).trans hosc
  obtain ⟨t, ht, hto⟩ := H₁ x i ν σ hν hσ a a' (compare_isUniformlyElliptic_mono ha hUD)
    (compare_isUniformlyElliptic_mono ha' hUD) (ae_restrict_of_ae_restrict_of_subset hUD hsym)
    (ae_restrict_of_ae_restrict_of_subset hUD hsym') (ae_restrict_of_ae_restrict_of_subset hUD hag) δ₁
    (hδ₁.trans ((min_le_right _ _).trans (min_le_left _ _))) herr herr' (u'.restrict hUo hUD)
    (isDivFormWeakSolutionOn_restrict hUo hUD hu')
  change cubeOscillation (cube x (i + 2)) (i + 2) (fun p ↦ t.toFun p - u'.toFun p) ≤
    C₁ * δ₁ * cubeOscillation (cube x (i + 4)) (i + 4) u'.toFun at hto
  have hin := H₂ _ hD x i hUD ν σ hν hσ a a' ha hsym hag
    (herr.trans (hδ₁.trans ((min_le_right _ _).trans (min_le_right _ _)))) u u' hu hu' hw t ht
  -- square integrability of the three differences
  have : IsFiniteMeasure (volumeMeasureOn (cube z l)) :=
    hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hℓ : MemLp (fun p ↦ vecDot e p) 2 (volume.restrict (cube z l)) := by
    refine (H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain e).memL2.ae_eq ?_
    exact .of_forall fun p ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ p
  have hm₃ : MemLp (fun p ↦ u'.toFun p - vecDot e p) 2 (volume.restrict (cube x (i + 4))) :=
    (u'.memL2.sub hℓ).mono_measure (Measure.restrict_mono hUD le_rfl)
  have hm₂ : MemLp (fun p ↦ t.toFun p - u'.toFun p) 2 (volume.restrict (cube x (i + 2))) :=
    t.memL2.sub (u'.memL2.mono_measure (Measure.restrict_mono (hUU.trans hUD) le_rfl))
  have hm₁ : MemLp (fun p ↦ u.toFun p - t.toFun p) 2 (volume.restrict (cube x i)) :=
    ((u.memL2.mono_measure (Measure.restrict_mono (hUU.trans hUD) le_rfl)).sub t.memL2).mono_measure
      (Measure.restrict_mono (compare_cube_mono x (by omega)) le_rfl)
  have hmono {m : ℤ} (hjm : j ≤ m) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x m))) :
      MemLp f 2 (volume.restrict (cube x j)) :=
    hf.mono_measure (Measure.restrict_mono (compare_cube_mono x hjm) le_rfl)
  -- the size of `u'`
  have hu'M : cubeOscillation (cube x (i + 4)) (i + 4) u'.toFun ≤ 2 := by
    have h := TwoLevel.two_window_oscillation_add_datum (TwoLevel.isBox_cube x (i + 4)) hm₃ e he
    simp only [sub_add_cancel] at h
    exact h.trans (by linarith only [hosc, hδ₀])
  have hT : cubeOscillation (cube x (i + 2)) (i + 2) (fun p ↦ t.toFun p - u'.toFun p) ≤ 2 * C₁ * δ₁ :=
    (hto.trans (mul_le_mul_of_nonneg_left hu'M (by positivity))).trans_eq (by ring)
  have hsplit := qordAnnulus_osc_split x j (hmono hji hm₁) (hmono (hji.trans (by omega)) hm₂)
    (hmono (hji.trans (by omega)) hm₃)
  have hd₁ := qordAnnulus_osc_descend (i := i) hji (by omega) hm₁
  have hd₂ := qordAnnulus_osc_descend (i := i) (hji.trans (by omega)) (by omega) hm₂
  have hd₃ := qordAnnulus_osc_descend (i := i) (hji.trans (by omega)) le_rfl hm₃
  let E : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j))
  have hPE : 0 ≤ P * E := by positivity
  calc
    _ ≤ P * E * (C₂ * (2 * C₁ * δ₁)) + (P * E * (2 * C₁ * δ₁) + P * E * δ₀) :=
      hsplit.trans (add_le_add
        (hd₁.trans (mul_le_mul_of_nonneg_left (hin.trans (mul_le_mul_of_nonneg_left hT hC₂.le)) hPE))
        (add_le_add (hd₂.trans (mul_le_mul_of_nonneg_left hT hPE))
          (hd₃.trans (mul_le_mul_of_nonneg_left hosc hPE))))
    _ = P * E * ((C₂ + 1) * (2 * C₁) * δ₁ + δ₀) := by ring
    _ ≤ P * E * (((C₂ + 1) * (2 * C₁) + 1) * (δ₀ + δ₁)) := by
      refine mul_le_mul_of_nonneg_left ?_ hPE
      have h : 0 ≤ (C₂ + 1) * (2 * C₁) * δ₀ := by positivity
      linarith only [h, hδ0]
    _ = _ := by ring

end QuenchedIntermittency
