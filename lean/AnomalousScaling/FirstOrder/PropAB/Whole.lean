module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.FirstOrder.PropAB.Cells
import AnomalousScaling.FirstOrder.Shell.Solution
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.CompareNorms
import AnomalousScaling.Prelim.HomogDet2.ZeroTrace
import AnomalousScaling.Prelim.HomogJ.Duality
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Forced problems of one shell: the whole cube

AZ Lemma `l.fo.propagation`(b) (`sections/13-first-order.tex:125`, proof `13:154-164`): the
solution in `H¹₀(V)` of a problem forced at the scale of one shell has energy and size bounded by
the amplitude of the forcing.

The pairing on a cube `Q ∈ 𝒬_k(V)` is bounded by ABK26 (C.12) with the full fractional norm of
the forcing, which contains the term of its mean.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg)
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- **`l.fo.propagation`(b)** (`13:125`): let `v ∈ H¹₀(V)` solve `-∇·η∇v = ∇·g`, where `g` has
amplitude `θ` at the shell `k` on `V`, and `ε(Q;η) ≤ 1` for `Q ∈ 𝒬_k(V)`. Then
`𝖾(V;v) ≤ C θ` and `3^{-m_V} ‖v‖_{L̲²(V)} ≤ C θ (1 + 3^{s(m_V-k)} ε(V;η))`. -/
theorem fo_propagation_whole (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xV : Vec d) (mV k : ℤ), k ≤ mV → ∀ η : CoeffField d,
      IsUniformlyElliptic (cube xV mV) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube xV mV), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ (g : Vec d → Vec d) (θ : ℝ), HasFoAmplitude σ s θ xV mV k g →
      ∀ v : H10Function (cube xV mV),
        IsDivFormWeakSolutionOn η (cube xV mV) v.toH1Function g →
        (∀ z ∈ cellIndex d k mV, foError (s / 8) σ (xV + latticePt k z) k η ≤ 1) →
        foEnergy σ ν (cube xV mV) v.toH1Function.grad ≤ C * θ ∧
          (3 : ℝ) ^ (-mV) * normalizedL2On (cube xV mV) v.toH1Function.toFun ≤
            C * θ * (1 + (3 : ℝ) ^ (s * ((mV : ℝ) - k)) * foError (s / 8) σ xV mV η) := by
  obtain ⟨Cs, hCs, Hs⟩ := fo_shell_solution d hs hs4
  obtain ⟨Cp, hCp, Hp⟩ := exists_abs_average_dot_le_besovNegSeminorm d
  obtain ⟨C8, hC8, H8⟩ := exists_l2_le_besovNegSeminorm_rotCube d
  set K : ℝ := Cp * (4 * Cs) with hK
  have hK0 : 0 < K := by positivity
  set L : ℝ := (3 : ℝ) ^ d with hL
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  set E : ℝ := (K + 1) * L with hE
  have hE0 : 0 < E := by positivity
  set B : ℝ := Real.sqrt (32 * Cs ^ 2 * (E ^ 2 + L)) with hB
  set G : ℝ := Real.sqrt (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹ with hG
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hD0 : 0 ≤ C8 * (G * B) := mul_nonneg hC8.le (mul_nonneg hG0 hB0)
  refine ⟨E + C8 * (G * B), add_pos_of_pos_of_nonneg hE0 hD0, ?_⟩
  intro xV mV k hk η hη ν hν hsymm σ hσ g θ hamp
  obtain ⟨hg, hgfin, hone, hmeanFo⟩ := hamp
  set V := cube xV mV with hV
  intro v hv hε
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain xV mV).2.2.1
  set F : Vec d → Vec d := v.toH1Function.grad with hF
  have hFL : MemVectorL2 V F := v.toH1Function.grad_memVectorL2
  have hθ : 0 ≤ θ := le_trans (add_nonneg
    (mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg _ _))
    (mul_nonneg (Real.rpow_nonneg zero_le_three _) (foForcing_nonneg hσ.le ..))) hone
  set Z := (finite_cellIndex_of_le (d := d) hk).toFinset with hZ
  set n : ℝ := ((cellIndex d k mV).ncard : ℝ) with hn
  have hmemZ : ∀ z, z ∈ Z ↔ z ∈ cellIndex d k mV := fun z ↦ Set.Finite.mem_toFinset _
  have hZn : (Z.card : ℝ) = n := by
    rw [hn, Set.ncard_eq_toFinset_card _ (finite_cellIndex_of_le (d := d) hk)]
  have hn0 : 0 < n := by
    have h0 : (0 : Fin d → ℤ) ∈ cellIndex d k mV := by
      change ((3 : ℝ) ^ k • fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) ∈
        openCubeSet (originCube d mV)
      refine mem_openCubeSet_originCube_iff.2 fun i ↦ ?_
      have h3 : (0 : ℝ) < (3 : ℝ) ^ mV := zpow_pos three_pos _
      simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_zero]
      exact ⟨by linarith only [h3], by linarith only [h3]⟩
    rw [hn]
    exact_mod_cast (Set.ncard_pos (finite_cellIndex_of_le (d := d) hk)).2 ⟨0, h0⟩
  set Q : (Fin d → ℤ) → Set (Vec d) := fun z ↦ cube (xV + latticePt k z) k with hQ
  have hsub : ∀ z ∈ cellIndex d k mV, Q z ⊆ V := fun z hz ↦ by
    obtain ⟨h3, he⟩ := three_smul_mem_foCentres hk hz
    have h := foCentres_cube_subset h3 xV
    rwa [he] at h
  have hFQ : ∀ z ∈ cellIndex d k mV, MemVectorL2 (Q z) F := fun z hz ↦
    hFL.mono_measure (Measure.restrict_mono (hsub z hz) le_rfl)
  -- the means over `𝒬_k(V)`
  have havg : ∀ f : Vec d → ℝ, IntegrableOn f V →
      volumeAverage V f = n⁻¹ * ∑ z ∈ Z, volumeAverage (Q z) f := fun f hf ↦ by
    rw [foProp_average_cells hk hf,
      finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex_of_le (d := d) hk), inv_mul_eq_div]
  set c : (Fin d → ℤ) → ℝ := fun z ↦ foCellSize σ s (xV + latticePt k z) k g with hc
  have hc0 : ∀ z, 0 ≤ c z := fun z ↦ mul_nonneg (inv_nonneg.2 hσ.le)
    (add_nonneg (normalizedL2On_nonneg _ _)
      (mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg))
  have hcmean : n⁻¹ * ∑ z ∈ Z, c z ^ 2 ≤ L * θ ^ 2 := by
    set a : (Fin d → ℤ) → ℝ := fun w ↦ foCellSize σ s (xV + latticePt (k - 1) w) k g ^ 2 with ha
    have hfin := finite_foCentres (d := d) hk
    have hN0 : (0 : ℝ) < (foCentres d k mV).ncard := by
      obtain ⟨w, hw, -⟩ := exists_foCentres_superset (d := d) (x := 0) hk (S := ∅)
        (Set.empty_subset _) (fun p hp ↦ hp.elim)
      exact_mod_cast (Set.ncard_pos hfin).2 ⟨w, hw⟩
    have hsum : ∑ w ∈ hfin.toFinset, a w ≤ θ ^ 2 * (foCentres d k mV).ncard := by
      have h := (Real.sqrt_le_left hθ).1 (hmeanFo hk)
      rwa [finsum_mem_eq_finite_toFinset_sum _ hfin, div_le_iff₀ hN0] at h
    have hcard : ((foCentres d k mV).ncard : ℝ) ≤ L * n := by
      rw [hL, hn]
      exact_mod_cast ncard_foCentres_le (d := d) hk
    have hle : ∑ z ∈ Z, c z ^ 2 ≤ ∑ w ∈ hfin.toFinset, a w := by
      have hinj : Set.InjOn (fun z : Fin d → ℤ ↦ (3 : ℤ) • z) Z := fun y _ z _ h ↦
        smul_right_injective _ (three_ne_zero' ℤ) h
      have himg : Z.image (fun z ↦ (3 : ℤ) • z) ⊆ hfin.toFinset := fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
        exact hfin.mem_toFinset.2 (three_smul_mem_foCentres hk ((hmemZ z).1 hz)).1
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg himg
        fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      simp only [ha, hc, (three_smul_mem_foCentres hk ((hmemZ z).1 hz)).2]
    rw [inv_mul_le_iff₀ hn0]
    refine (hle.trans hsum).trans ((mul_le_mul_of_nonneg_left hcard (sq_nonneg θ)).trans_eq ?_)
    ring
  -- the energies of the cubes
  set e := foEnergy σ ν V F with he
  set eQ : (Fin d → ℤ) → ℝ := fun z ↦ foEnergy σ ν (Q z) F with heQ
  have he0 : 0 ≤ e := foEnergy_nonneg ..
  have heQ0 : ∀ z, 0 ≤ eQ z := fun z ↦ foEnergy_nonneg ..
  have hsq : ∀ W : Set (Vec d), σ * foEnergy σ ν W F ^ 2 =
      ν * volumeAverage W (fun y ↦ vecNormSq (F y)) := fun W ↦ by
    have h0 : 0 ≤ volumeAverage W fun y ↦ vecNormSq (F y) :=
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
    simp only [foEnergy, normalizedL2On, vecNorm_sq_eq_vecNormSq]
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hν.le,
      Real.sq_sqrt h0, mul_inv_cancel_left₀ hσ.ne']
  have hFsq : IntegrableOn (fun y ↦ vecNormSq (F y)) V :=
    integrableOn_vecDot_of_memVectorL2 hFL hFL
  have hemean : n⁻¹ * ∑ z ∈ Z, eQ z ^ 2 = e ^ 2 := by
    refine mul_left_cancel₀ hσ.ne' ?_
    rw [he, hsq, havg _ hFsq, mul_left_comm, Finset.mul_sum]
    simp only [heQ, hsq]
    rw [← Finset.mul_sum]
    ring
  -- the cubes of `𝒬_k(V)`
  set β : (Fin d → ℤ) → ℝ := fun z ↦ 4 * Cs * (eQ z + c z) with hβ
  have hβ0 : ∀ z, 0 ≤ β z := fun z ↦
    mul_nonneg (mul_nonneg (by norm_num) hCs.le) (add_nonneg (heQ0 z) (hc0 z))
  have h3k : (0 : ℝ) < (3 : ℝ) ^ (s * k) := Real.rpow_pos_of_pos three_pos _
  have h3k' : (0 : ℝ) < (3 : ℝ) ^ (-(s * k)) := Real.rpow_pos_of_pos three_pos _
  have h3kk : (3 : ℝ) ^ (s * k) * (3 : ℝ) ^ (-(s * k)) = 1 := by
    rw [← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero]
  have hcell : ∀ z ∈ cellIndex d k mV,
      MemVectorL2 (Q z) g ∧ fracSeminorm s (Q z) g ≠ ∞ ∧
        besovNegSeminorm s 1 (xV + latticePt k z) k F ≤
          ENNReal.ofReal ((3 : ℝ) ^ (s * k) * β z) := by
    intro z hz
    have hQV := hsub z hz
    have hgQ : MemVectorL2 (Q z) g := hg.mono_measure (Measure.restrict_mono hQV le_rfl)
    have hgQfin : fracSeminorm s (Q z) g ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.div_ne_top (volume_cube_lt_top _ _).ne (volume_cube_pos _ _).ne')) hgfin)
        (foFracSeminorm_subset_le hQV (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne _ _)
    refine ⟨hgQ, hgQfin, ?_⟩
    have hopen := (compare_cube_domain (xV + latticePt k z) k).1.isOpen
    have h := Hs (xV + latticePt k z) k η (compare_isUniformlyElliptic_mono hη hQV) ν hν
      (ae_restrict_of_ae_restrict_of_subset hQV hsymm) σ hσ g hgQ hgQfin
      (v.toH1Function.restrict hopen hQV) (isDivFormWeakSolutionOn_restrict hopen hQV hv)
    have h' := le_add_self.trans h
    set ε := foError (s / 8) σ (xV + latticePt k z) k η with hεz
    have hε1 : ε ≤ 1 := hε z hz
    have hε0 : 0 ≤ ε := foError_nonneg (div_pos hs (by norm_num)) ..
    have hf : foForcing σ s (xV + latticePt k z) k g ≤ c z := by
      simp only [hc, foCellSize, foForcing]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (normalizedL2On_nonneg _ _))
        (inv_nonneg.2 hσ.le)
    have hf0 : 0 ≤ foForcing σ s (xV + latticePt k z) k g := foForcing_nonneg hσ.le ..
    have hbound : Cs * (1 + ε) * eQ z +
        Cs * (1 + ε) ^ 2 * foForcing σ s (xV + latticePt k z) k g ≤ β z := by
      have h1 : Cs * (1 + ε) * eQ z ≤ Cs * 4 * eQ z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hε1]) hCs.le)
          (heQ0 z)
      have h2 : Cs * (1 + ε) ^ 2 * foForcing σ s (xV + latticePt k z) k g ≤ Cs * 4 * c z := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hCs.le) hf hf0
          (mul_nonneg hCs.le (by norm_num))
        nlinarith only [hε0, hε1]
      exact (add_le_add h1 h2).trans_eq (by rw [hβ]; ring)
    have h'' := h'.trans (ENNReal.ofReal_le_ofReal hbound)
    have h4 := mul_le_mul' (le_refl (ENNReal.ofReal ((3 : ℝ) ^ (s * k)))) h''
    rwa [← mul_assoc, ← ENNReal.ofReal_mul h3k.le, ← ENNReal.ofReal_mul h3k.le, h3kk,
      ENNReal.ofReal_one, one_mul] at h4
  have hpair : ∀ z ∈ cellIndex d k mV,
      |volumeAverage (Q z) fun y ↦ vecDot (F y) (g y)| ≤ σ * (Cp * (c z * β z)) := by
    intro z hz
    obtain ⟨hgQ, hgQfin, hneg⟩ := hcell z hz
    have hrot : rotCube (1 : Mat d) (xV + latticePt k z) k = Q z := compare_rotCube_one _ _
    have h := Hp 1 (one_mem _) (xV + latticePt k z) k s hs (by linarith only [hs4]) F g
      (by rw [hrot]; exact hFQ z hz) (by rw [hrot]; exact hgQ) (by rw [hrot]; exact hgQfin)
    rw [hrot] at h
    have hfull : fracFullNorm s k (Q z) g = (3 : ℝ) ^ (-(s * k)) * (σ * c z) := by
      have e1 : σ * c z = normalizedL2On (Q z) (fun y ↦ vecNorm (g y)) +
          (3 : ℝ) ^ (s * k) * (fracSeminorm s (Q z) g).toReal := by
        simp only [hc, foCellSize, hQ, mul_inv_cancel_left₀ hσ.ne']
      rw [e1, fracFullNorm, mul_add, ← mul_assoc, mul_comm ((3 : ℝ) ^ (-(s * k))) ((3 : ℝ) ^ _),
        h3kk, one_mul]
      simp only [normalizedL2On, vecNorm_sq_eq_vecNormSq]
    have h0 : 0 ≤ Cp * fracFullNorm s k (Q z) g :=
      mul_nonneg hCp.le (fracFullNorm_nonneg _ _ _ _)
    have h' := h.trans (mul_le_mul' le_rfl hneg)
    rw [← ENNReal.ofReal_mul h0, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg h0 (mul_nonneg h3k.le (hβ0 z)))] at h'
    refine h'.trans_eq ?_
    rw [hfull]
    linear_combination (σ * Cp * c z * β z) * h3kk
  -- testing the equation with `v`
  have htest : σ * e ^ 2 = -volumeAverage V fun y ↦ vecDot (F y) (g y) := by
    have h := hv v
    have h1 : ∫ y in V, vecDot (matVecMul (η y) (F y)) (F y) =
        ν * ∫ y in V, vecNormSq (F y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hsymm.mono fun y hy ↦ ?_)
      have hm : matVecMul (ν • (1 : Mat d)) (F y) = ν • F y :=
        (Matrix.smul_mulVec ν 1 (F y)).trans (by rw [Matrix.one_mulVec])
      change vecDot (matVecMul (η y) (F y)) (F y) = ν * vecNormSq (F y)
      rw [vecDot_comm, ← vecDot_matVecMul_symmPart, hy, hm]
      exact dotProduct_smul ν (F y) (F y)
    have h2 : ∫ y in V, vecDot (g y) (F y) = ∫ y in V, vecDot (F y) (g y) :=
      integral_congr_ae (.of_forall fun y ↦ vecDot_comm _ _)
    rw [h1, h2] at h
    rw [he, hsq, volumeAverage, volumeAverage, mul_left_comm, h, mul_neg]
  have hdot : IntegrableOn (fun y ↦ vecDot (F y) (g y)) V :=
    integrableOn_vecDot_of_memVectorL2 hFL hg
  have hn' : 0 ≤ n⁻¹ := inv_nonneg.2 hn0.le
  have henergy1 : e ^ 2 ≤ n⁻¹ * ∑ z ∈ Z, Cp * (c z * β z) := by
    refine le_of_mul_le_mul_left ?_ hσ
    rw [htest, havg _ hdot, ← mul_neg, ← Finset.sum_neg_distrib, mul_left_comm σ,
      Finset.mul_sum Z _ σ]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz ↦
      (neg_le_abs _).trans (hpair z ((hmemZ z).1 hz))) hn'
  have henergy : e ≤ E * θ := by
    have hyoung : ∀ z, Cp * (c z * β z) ≤ eQ z ^ 2 / 2 + (K ^ 2 / 2 + K) * c z ^ 2 := fun z ↦ by
      have h : Cp * (c z * β z) = K * (c z * eQ z) + K * c z ^ 2 := by
        rw [hβ, hK]
        ring
      rw [h]
      nlinarith only [sq_nonneg (eQ z - K * c z)]
    have h1 : e ^ 2 ≤ e ^ 2 / 2 + (K ^ 2 / 2 + K) * (n⁻¹ * ∑ z ∈ Z, c z ^ 2) := by
      refine henergy1.trans ((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun z _ ↦ hyoung z) hn').trans_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← hemean]
      ring
    have h2 := mul_le_mul_of_nonneg_left hcmean
      (show 0 ≤ K ^ 2 / 2 + K by positivity)
    have h3 : e ^ 2 ≤ (E * θ) ^ 2 := by
      have h4 : (K ^ 2 + 2 * K) * L ≤ E ^ 2 := by
        rw [hE, mul_pow (K + 1)]
        exact mul_le_mul (by nlinarith only) (le_self_pow₀ hL1 two_ne_zero) hL0.le (sq_nonneg _)
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg θ)
      rw [mul_pow]
      linarith only [h1, h2, h5]
    exact (sq_le_sq₀ he0 (mul_nonneg hE0.le hθ)).1 h3
  have hCle : E ≤ E + C8 * (G * B) := le_add_of_nonneg_right hD0
  refine ⟨henergy.trans (mul_le_mul_of_nonneg_right hCle hθ), ?_⟩
  -- the negative seminorm of `∇v` and ABK26 (C.8)
  have hβmean : (∑ᶠ z ∈ cellIndex d k mV, β z ^ 2) / (cellIndex d k mV).ncard ≤
      (B * θ) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex_of_le (d := d) hk), ← hZ, ← hn,
      div_eq_inv_mul]
    have h1 : ∀ z, β z ^ 2 ≤ 32 * Cs ^ 2 * (eQ z ^ 2 + c z ^ 2) := fun z ↦ by
      have h := mul_le_mul_of_nonneg_left (add_sq_le (a := eQ z) (b := c z))
        (show 0 ≤ 16 * Cs ^ 2 by positivity)
      rw [hβ]
      exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ h1 z) hn').trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_left_comm, mul_add n⁻¹, hemean, mul_pow B,
      hB, Real.sq_sqrt (by positivity), mul_assoc (32 * Cs ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := pow_le_pow_left₀ he0 henergy 2
    rw [mul_pow] at h2
    rw [add_mul]
    exact add_le_add h2 hcmean
  have hneg := foProp_besovNegSeminorm_le_of_cells hs hk hFL hFQ hβ0
    (fun z hz ↦ (hcell z hz).2.2) (mul_nonneg hB0 hθ) hβmean
  rw [← hG] at hneg
  have h8 : ∀ U : Set (Vec d), U = rotCube 1 xV mV → ∀ w : H10Function U,
      ENNReal.ofReal ((3 : ℝ) ^ (-mV) * normalizedL2On U w.toH1Function.toFun) ≤
        ENNReal.ofReal (C8 * (3 : ℝ) ^ (-(s * mV))) *
          besovNegSeminorm s 1 xV mV w.toH1Function.grad := by
    rintro U rfl w
    exact H8 1 (one_mem _) xV mV s hs (by linarith only [hs4]) w
  have h := (h8 V (compare_rotCube_one xV mV).symm v).trans (mul_le_mul' le_rfl hneg)
  have h0 : 0 ≤ C8 * (3 : ℝ) ^ (-(s * mV)) := mul_nonneg hC8.le (Real.rpow_nonneg zero_le_three _)
  have h0' : 0 ≤ (3 : ℝ) ^ (s * mV) * (G * (B * θ)) :=
    mul_nonneg (Real.rpow_nonneg zero_le_three _) (mul_nonneg hG0 (mul_nonneg hB0 hθ))
  rw [← ENNReal.ofReal_mul h0, ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 h0')] at h
  have h3m : (3 : ℝ) ^ (s * mV) * (3 : ℝ) ^ (-(s * mV)) = 1 := by
    rw [← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero]
  have hfinal : (3 : ℝ) ^ (-mV) * normalizedL2On V v.toH1Function.toFun ≤
      (E + C8 * (G * B)) * θ := by
    refine h.trans ?_
    have e1 : C8 * (3 : ℝ) ^ (-(s * mV)) * ((3 : ℝ) ^ (s * mV) * (G * (B * θ))) =
        C8 * (G * B) * θ := by
      linear_combination (C8 * G * B * θ) * h3m
    rw [e1]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE0.le) hθ
  refine hfinal.trans (le_mul_of_one_le_right (mul_nonneg (add_nonneg hE0.le hD0) hθ) ?_)
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg zero_le_three _)
    (foError_nonneg (div_pos hs (by norm_num)) ..))

end AnomalousScaling.FirstOrder
