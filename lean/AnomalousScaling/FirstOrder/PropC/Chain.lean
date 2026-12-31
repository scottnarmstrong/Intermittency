module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.PropAB.Chain
import AnomalousScaling.FirstOrder.PropAB.Energy
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Mathlib.Data.Int.Interval

/-!
# Forced problems of one shell: the forced chain

AZ Lemma `l.fo.propagation`(c) (`sections/13-first-order.tex:127–130`, proof
`13:166–177`). Apply the sharp chain with zero comparison function and with the
shell forcing in the negative seminorm. Stop the chain two scales below the
top so that the interior energy estimate applies to every summand.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped BigOperators ENNReal

namespace AnomalousScaling.FirstOrder

/-- **`l.fo.propagation`(c)**. Small total error along a concentric chain bounds its
oscillations and affine slopes, and its energies up to two scales below the top.
The energy maximum is zero when the corresponding interval is empty. -/
theorem fo_propagation_forced_chain (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧
      ∀ (xV : Vec d) (mV k : ℤ), k ≤ mV → ∀ (x : Vec d) (t₀ t₁ : ℤ) (ht : t₀ ≤ t₁),
      cube x t₁ ⊆ cube xV mV → ∀ η : CoeffField d, IsUniformlyElliptic (cube xV mV) η →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ y ∂volume.restrict (cube xV mV), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ (v : H1Function (cube x t₁)) (g : Vec d → Vec d) (θ : ℝ),
      IsDivFormWeakSolutionOn η (cube x t₁) v g →
      (∀ t ∈ Finset.Icc t₀ t₁, HasFoAmplitude σ s θ x t k g) →
      (∑ t ∈ Finset.Icc t₀ t₁, foError (s / 8) σ x t η) ≤ εbar →
      (∀ t ∈ Finset.Icc t₀ t₁, k ≤ t →
        ∀ z ∈ cellIndex d k t, foError (s / 8) σ (x + latticePt k z) k η ≤ 1) →
      let I := Finset.Icc t₀ t₁
      let hI : I.Nonempty := ⟨t₁, Finset.mem_Icc.2 ⟨ht, le_rfl⟩⟩
      I.attach.sup' (Finset.attach_nonempty_iff.2 hI) (fun t ↦ cubeOscillation (cube x t) t v.toFun +
          vecNorm (affineSlope (cube x t) (AnomalousScaling.TwoLevel.isBox_cube x t).affineDomain
            ((v.memL2.mono_measure (Measure.restrict_mono
              (compare_cube_mono x (Finset.mem_Icc.1 t.property).2) le_rfl)).toLp
                v.toFun))) +
        I.sup' hI (fun t ↦ if t ≤ t₁ - 2 then foEnergy σ ν (cube x t) v.grad else 0) ≤
          C * (cubeOscillation (cube x t₁) t₁ v.toFun +
            θ * (1 + (t₁ : ℝ) - t₀ + (3 : ℝ) ^ (s * max ((t₁ : ℝ) - k) 0) *
              ∑ t ∈ I, foError (s / 8) σ x t η)) := by
  obtain ⟨A, hA, HA⟩ := fo_propagation_chain d hd hs hs8
  obtain ⟨B, hB, HB⟩ := fo_energy d hs hs8
  let D : ℝ := (3 : ℝ) ^ (2 + (d : ℝ))
  have hD : 0 < D := Real.rpow_pos_of_pos three_pos _
  let K : ℝ := A * (D + 2 * B + 4)
  have hK : 0 < K := by dsimp [K]; positivity
  let εbar : ℝ := min 1 (1 / (2 * K))
  have hbar : 0 < εbar := lt_min one_pos (by positivity)
  have hbar1 : εbar ≤ 1 := min_le_left ..
  refine ⟨2 * K + B * (2 * K + 1), εbar, by positivity, hbar, hbar1, ?_⟩
  intro xV mV k _ x t₀ t₁ ht hV η hη ν hν hsymm σ hσ v g θ hv hamp hsmall hcells
  dsimp only
  classical
  let I := Finset.Icc t₀ t₁
  have ht₁ : t₁ ∈ I := Finset.mem_Icc.2 ⟨ht, le_rfl⟩
  let hI : I.Nonempty := ⟨t₁, ht₁⟩
  let U := cube x
  let e := fun t ↦ foError (s / 8) σ x t η
  let E := fun t ↦ foEnergy σ ν (U t) v.grad
  let O := fun t ↦ cubeOscillation (U t) t v.toFun
  have hmem : ∀ {t : ℤ}, t ≤ t₁ → MemLp v.toFun 2 (volume.restrict (U t)) := fun htop ↦
    v.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono x htop) le_rfl)
  let P : {t // t ∈ I} → ℝ := fun t ↦ O t + vecNorm
    (affineSlope (U t) (AnomalousScaling.TwoLevel.isBox_cube x t).affineDomain
      ((hmem (Finset.mem_Icc.1 t.property).2).toLp v.toFun))
  let M := I.attach.sup' (Finset.attach_nonempty_iff.2 hI) P
  let S := ∑ t ∈ I, e t
  let W := fun (t : ℤ) ↦ (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0)
  let N := (t₁ : ℝ) - t₀
  let R := O t₁ + θ * (1 + N + W t₁ * S)
  change M + I.sup' hI (fun t ↦ if t ≤ t₁ - 2 then E t else 0) ≤
    (2 * K + B * (2 * K + 1)) * (O t₁ + θ * (1 + (t₁ : ℝ) - t₀ + W t₁ * S))
  have he (t : ℤ) : 0 ≤ e t := foError_nonneg (div_pos hs (by norm_num)) ..
  have hS : 0 ≤ S := Finset.sum_nonneg fun t _ ↦ he t
  have heS : ∀ {t : ℤ}, t ∈ I → e t ≤ S :=
    fun hm ↦ Finset.single_le_sum (fun j _ ↦ he j) hm
  have he1 : ∀ {t : ℤ}, t ∈ I → e t ≤ 1 :=
    fun hm ↦ (heS hm).trans (hsmall.trans hbar1)
  have hO (t : ℤ) : 0 ≤ O t :=
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hOM : ∀ {t : ℤ}, t ∈ I → O t ≤ M := by
    intro t hm
    have h : O t ≤ P ⟨t, hm⟩ := le_add_of_nonneg_right (vecNorm_nonneg _)
    exact h.trans (Finset.le_sup' P (Finset.mem_attach I ⟨t, hm⟩))
  have hM : 0 ≤ M := (hO t₁).trans (hOM ht₁)
  have hW1 (t : ℤ) : 1 ≤ W t := Real.one_le_rpow (by norm_num)
    (mul_nonneg hs.le (le_max_right _ _))
  have hWmono : ∀ {t : ℤ}, t ≤ t₁ → W t ≤ W t₁ := fun h ↦
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_right (by exact_mod_cast h) _) le_rfl) hs.le)
  have hforcing (t : ℤ) (hm : t ∈ I) : 0 ≤ θ ∧ foNegForcing σ x t g ≤ 2 * θ ∧
      foForcing σ s x t g ≤ W t₁ * θ := by
    obtain ⟨hg, -, ha, -⟩ := hamp t hm
    have hg0 : 0 ≤ σ⁻¹ * normalizedL2On (U t) (fun y ↦ vecNorm (g y)) :=
      mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg _ _)
    have hf0 : 0 ≤ foForcing σ s x t g := foForcing_nonneg hσ.le ..
    rw [Real.rpow_neg zero_le_three] at ha
    have hW : 0 < W t := zero_lt_one.trans_le (hW1 t)
    have hgw := (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hW.le) hf0)).trans ha
    have hθ := hg0.trans hgw
    have hf := (inv_mul_le_iff₀ hW).1 ((le_add_of_nonneg_left hg0).trans ha)
    refine ⟨hθ, ?_, hf.trans (mul_le_mul_of_nonneg_right (hWmono (Finset.mem_Icc.1 hm).2) hθ)⟩
    exact (foNegForcing_le hσ x t hg).trans (by simpa only [mul_assoc] using (
      mul_le_mul_of_nonneg_left hgw zero_le_two))
  have hθ : 0 ≤ θ := (hforcing t₁ ht₁).1
  have hN : 0 ≤ N := sub_nonneg.2 (by exact_mod_cast ht)
  have hW0 : 0 ≤ W t₁ := zero_le_one.trans (hW1 t₁)
  have hR : 0 ≤ R := add_nonneg (hO _) (mul_nonneg hθ (by positivity))
  have henergy (t : ℤ) (hm : t ∈ I) :
      E (t - 2) ≤ B * (O t + θ * (1 + W t₁ * e t)) := by
    have hsub := compare_cube_mono x (Finset.mem_Icc.1 hm).2
    have hsubV := hsub.trans hV
    have hh := HB x t k η (compare_isUniformlyElliptic_mono hη hsubV) ν hν
      (ae_restrict_of_ae_restrict_of_subset hsubV hsymm) σ hσ g θ (hamp t hm)
      (v.restrict (compare_cube_domain x t).1.isOpen hsub)
      (isDivFormWeakSolutionOn_restrict (compare_cube_domain x t).1.isOpen hsub hv)
      (he1 hm) (hcells t hm)
    refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_right (hWmono (Finset.mem_Icc.1 hm).2) (he t)) 1) hθ) _) hB.le)
  have hpoint (i : ℤ) (hi : i ∈ I) : P ⟨i, hi⟩ ≤ K * (R + S * M) := by
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.1 hi
    let j := max i (t₁ - 2)
    have hij : i ≤ j := le_max_left ..
    have hj₁ : j ≤ t₁ := max_le hi₁ (by lia)
    have hnear : t₁ - 2 ≤ j := le_max_right ..
    have htop : O j ≤ D * O t₁ := by
      have hh := AnomalousScaling.TwoLevel.cubeOscillation_le_of_subset_box (AnomalousScaling.TwoLevel.isBox_cube x t₁)
        (AnomalousScaling.TwoLevel.isBox_cube x j) (compare_cube_mono x hj₁) v.memL2
      rw [AnomalousScaling.TwoLevel.three_zpow_mul_sqrt_volume_cube] at hh
      refine hh.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
        (by norm_num) ?_) (hO t₁))
      have hj' : (t₁ : ℝ) - j ≤ 2 := by exact_mod_cast (show t₁ - j ≤ (2 : ℤ) by lia)
      have hd' : 0 ≤ (1 + (d : ℝ) / 2) := by positivity
      have hh := mul_le_mul_of_nonneg_left hj' hd'
      linarith only [hh]
    have hIoc : ∀ {t : ℤ}, t ∈ Finset.Ioc i j → t ∈ I := fun htm ↦
      Finset.mem_Icc.2 ⟨hi₀.trans (Finset.mem_Ioc.1 htm).1.le, (Finset.mem_Ioc.1 htm).2.trans hj₁⟩
    let Y := fun t ↦ e t * E t + e t * (1 + e t) * foForcing σ s x t g + foNegForcing σ x t g
    let u := v.restrict (compare_cube_domain x j).1.isOpen (compare_cube_mono x hj₁)
    have hgb (t : ℤ) (hm : t ∈ Finset.Ioc i j) :
        MemVectorL2 (U t) g ∧ fracSeminorm s (U t) g ≠ ∞ ∧ MemVectorL2 (U t) g :=
      ⟨(hamp t (hIoc hm)).1, (hamp t (hIoc hm)).2.1, (hamp t (hIoc hm)).1⟩
    have hsol (t : ℤ) (_ : t ∈ Finset.Ioc i j) (hle : t ≤ j) :
        IsDivFormWeakSolutionOn η (U t)
            (u.restrict (compare_cube_domain x t).1.isOpen (compare_cube_mono x hle)) g ∧
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (U t)
            ((0 : H1Function (U j)).restrict (compare_cube_domain x t).1.isOpen
              (compare_cube_mono x hle)) (g - g) := by
      refine ⟨isDivFormWeakSolutionOn_restrict _ _ (isDivFormWeakSolutionOn_restrict _ _ hv), ?_⟩
      intro φ
      change (∫ y in U t, vecDot (matVecMul (σ • (1 : Mat d)) ((0 : H1Function (U j)).grad y))
        (φ.toH1Function.grad y)) = -∫ y in U t, vecDot ((g - g) y) (φ.toH1Function.grad y)
      simp only [H1Function.zero_grad, Pi.zero_apply, matVecMul_zero, sub_self, vecDot_zero_left,
        integral_zero, neg_zero]
    have hchain := HA x i j hij η (compare_isUniformlyElliptic_mono hη
      ((compare_cube_mono x hj₁).trans hV)) ν hν
      (ae_restrict_of_ae_restrict_of_subset ((compare_cube_mono x hj₁).trans hV) hsymm) σ hσ
      u 0 (fun _ ↦ g) (fun _ ↦ g) hgb hsol (s / 8) (Or.inl rfl)
    simp only [u, H1Function.zero_toFun, Pi.zero_apply, sub_zero] at hchain
    have hsharp : P ⟨i, hi⟩ ≤ A * (O j + ∑ t ∈ Finset.Ioc i j, Y t) :=
      hchain (hmem hi₁)
    have hterm (t : ℤ) (hm : t ∈ Finset.Ioc i j) :
        Y t ≤ e t * (B * M + (2 * B + 2) * (θ * W t₁)) + 2 * θ := by
      have htj := Finset.mem_Ioc.1 hm
      have hj2 : j = t₁ - 2 := max_eq_right (by dsimp [j] at htj; omega)
      have ht2 : t + 2 ∈ I := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hEt := henergy (t + 2) ht2
      rw [add_sub_cancel_right] at hEt
      have hθW : θ ≤ θ * W t₁ := le_mul_of_one_le_right hθ (hW1 t₁)
      have hEbound : E t ≤ B * (M + 2 * (θ * W t₁)) := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (he1 ht2) hW0) hθ
        rw [mul_one] at h
        refine hEt.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
        linarith only [h, hθW, hOM ht2]
      obtain ⟨-, hq, hf⟩ := hforcing t (hIoc hm)
      have hfbound := mul_le_mul (show 1 + e t ≤ 2 by linarith only [he1 (hIoc hm)])
        hf (foForcing_nonneg hσ.le ..) (by norm_num : (0 : ℝ) ≤ 2)
      have h := add_le_add (mul_le_mul_of_nonneg_left hEbound (he t))
        (mul_le_mul_of_nonneg_left hfbound (he t))
      dsimp only [Y]
      linarith only [h, hq]
    have hsum : ∑ t ∈ Finset.Ioc i j, Y t ≤
        S * (B * M + (2 * B + 2) * (θ * W t₁)) + N * (2 * θ) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Ioc i j).card : ℝ) ≤ N := by
        have h := Int.card_Ioc_of_le i j hij
        have h' : ((Finset.Ioc i j).card : ℝ) = (j : ℝ) - i := by exact_mod_cast h
        rw [h']
        exact sub_le_sub (by exact_mod_cast hj₁) (by exact_mod_cast hi₀)
      exact add_le_add (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (fun _ ↦ hIoc) fun t _ _ ↦ he t) (by positivity))
        (mul_le_mul_of_nonneg_right hcard (by positivity))
    refine hsharp.trans ((mul_le_mul_of_nonneg_left (add_le_add htop hsum) hA.le).trans ?_)
    dsimp [K, R]
    have h₃ := mul_nonneg hθ (mul_nonneg hW0 hS)
    have h₄ := mul_nonneg hN hθ
    rw [mul_assoc A]
    apply mul_le_mul_of_nonneg_left _ hA.le
    have hcoeff : 0 ≤ D + 2 * B + 2 := by positivity
    have hcoeff' : 0 ≤ D + B + 4 := by positivity
    have hcoeff'' : 0 ≤ D + 2 * B + 4 := by positivity
    have htop0 := mul_nonneg (show 0 ≤ 2 * B + 4 by positivity) (hO t₁)
    have hmass := mul_nonneg hcoeff' (mul_nonneg hS hM)
    have herror := mul_nonneg (show 0 ≤ D + 2 by positivity) h₃
    have hlength := mul_nonneg hcoeff h₄
    have hamp0 := mul_nonneg hcoeff'' hθ
    linear_combination htop0 + hmass + herror + hlength + hamp0
  have hMle : M ≤ K * (R + S * M) :=
    (Finset.sup'_le_iff _ _).2 fun t _ ↦ hpoint t t.property
  have hKS : K * S ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (hsmall.trans (min_le_right _ _)) hK.le).trans_eq ?_
    field_simp [hK.ne']
  have hMbound : M ≤ 2 * K * R := by
    have h := mul_le_mul_of_nonneg_right hKS hM
    linarith only [h, hMle]
  have hEbound : I.sup' hI (fun t ↦ if t ≤ t₁ - 2 then E t else 0) ≤
      B * (2 * K + 1) * R := by
    refine (Finset.sup'_le_iff _ _).2 fun t hm ↦ ?_
    split_ifs with h
    · have ht2 : t + 2 ∈ I := Finset.mem_Icc.2
        ⟨by have := (Finset.mem_Icc.1 hm).1; lia, by lia⟩
      have he2 := henergy (t + 2) ht2
      rw [add_sub_cancel_right] at he2
      refine he2.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB.le
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (heS ht2) hW0) hθ
      have hforce : θ * (1 + W t₁ * e (t + 2)) ≤ R := by
        dsimp only [R]
        linarith only [hh, hO t₁, mul_nonneg hθ hN]
      linarith only [hMbound, hOM ht2, hforce]
    · positivity
  rw [show 1 + (t₁ : ℝ) - t₀ = 1 + N by dsimp [N]; ring, add_mul]
  exact add_le_add hMbound hEbound

end AnomalousScaling.FirstOrder
