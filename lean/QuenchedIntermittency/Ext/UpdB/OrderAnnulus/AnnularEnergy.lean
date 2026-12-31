module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Exponents.Replacement.Setup
import IntermittentField.Exponents.Replacement.Core
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.Cover
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.Error
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Joining.Chain.Det
import IntermittentField.Exponents.Projections.Coefficients

/-!
# Energy of the local replacement difference on the annulus

Step 7.2 of the proof of Theorem 3.19
(`sections/12-order.tex:418`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On_nonneg)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)

namespace QuenchedIntermittency

private theorem qordAnnulus_integral_le_cover {d : ℕ} {ι : Type*} {A : Set (Vec d)}
    {J : Finset ι} {T : ι → Set (Vec d)} {f : Vec d → ℝ}
    (hA : MeasurableSet A) (hfA : IntegrableOn f A) (hf0 : ∀ p, 0 ≤ f p)
    (hfT : ∀ j ∈ J, IntegrableOn f (T j))
    (hcover : ∀ᵐ p ∂volume.restrict A, ∃ j ∈ J, p ∈ T j) :
    (∫ p in A, f p) ≤ ∑ j ∈ J, ∫ p in T j, f p := by
  let B := ⋃ j : J, T j
  have hsub : A ≤ᵐ[volume] B :=
    ((ae_restrict_iff' hA).mp hcover).mono fun p h hp ↦ by
      obtain ⟨j, hj, hjp⟩ := h hp
      exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hjp⟩
  have hmono : (∫⁻ p in A, ENNReal.ofReal (f p)) ≤ ∫⁻ p in B, ENNReal.ofReal (f p) :=
    lintegral_mono' (Measure.restrict_mono_ae hsub) le_rfl
  have hsum := hmono.trans (lintegral_iUnion_le (fun j : J ↦ T j) fun p ↦ ENNReal.ofReal (f p))
  rw [← ofReal_integral_eq_lintegral_ofReal hfA (ae_of_all _ hf0), tsum_fintype] at hsum
  have hterm (j : J) : (∫⁻ p in T j, ENNReal.ofReal (f p)) = ENNReal.ofReal (∫ p in T j, f p) :=
    (ofReal_integral_eq_lintegral_ofReal (hfT j j.property) (ae_of_all _ hf0)).symm
  simp_rw [hterm] at hsum
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg hf0),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ integral_nonneg hf0)] at hsum
  rwa [Finset.sum_coe_sort J (fun j ↦ ∫ p in T j, f p)] at hsum

/-- Away from the changed cube, interior estimates bound the energy of the
difference by its squared oscillation on the local comparison cube. -/
theorem qordAnnulus_difference_energy (d : ℕ) [NeZero d] :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (x : Vec d) (i : ℤ)
      (ν σ : ℝ), 0 < ν → 0 < σ → ∀ (a a' : CoeffField d),
      IsUniformlyElliptic (cube x (i + 4)) a →
      (∀ᵐ p ∂volume.restrict (cube x (i + 2)), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube x (i + 2)), p ∉ cube x i → a p = a' p) →
      homogErrorS (1 / 128) 1 x (i + 4) a σ ≤ ε →
      ∀ u v : H1Function (cube x (i + 2)),
      IsDivFormWeakSolutionOn a (cube x (i + 2)) u 0 →
      IsDivFormWeakSolutionOn a' (cube x (i + 2)) v 0 →
      IntegrableOn (fun p ↦ ν * vecNormSq ((u - v).grad p)) (exreplAnnulus x i) ∧
        ∫ p in exreplAnnulus x i, ν * vecNormSq ((u - v).grad p) ≤
          C * σ * ((3 : ℝ) ^ (i + 2)) ^ d *
            cubeOscillation (cube x (i + 2)) (i + 2) (u - v).toFun ^ 2 := by
  obtain ⟨K, hK, HK⟩ := qordAnnulus_local_error d
  obtain ⟨D, hD, HD⟩ := exproj_cacc (d := d)
  let N := 3 ^ (d * 5)
  let R : ℝ := (3 : ℝ) ^ (3 * ((d : ℝ) + 2) / 2)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(N : ℝ) * (D * 2 ^ 4 * R ^ 2), K⁻¹, by positivity, inv_pos.mpr hK0, ?_⟩
  intro x i ν σ hν hσ a a' ha hsym hag herr u v hu hv
  obtain ⟨y, J, hy, hcover⟩ := qordAnnulus_patch_cover x i
  let U := cube x (i + 2)
  let A := exreplAnnulus x i
  let w := u - v
  let f (p : Vec d) := ν * vecNormSq (w.grad p)
  let T (j : Fin N) := cube (y j) (i - 3)
  let S (j : Fin N) := rotCube (1 : Mat d) (y j) (i - 1)
  have hUtop : U ⊆ cube x (i + 4) := TwoLevel.chainA_cube_subset x (by omega)
  have hS (j) (hj : j ∈ J) : S j ⊆ U \ closure (cube x i) := by
    simpa only [S, compare_rotCube_one] using (hy j hj).2
  have hSU (j) (hj : j ∈ J) : S j ⊆ U := (hS j hj).trans Set.sdiff_subset
  have hTS (j) : T j ⊆ S j := by
    simpa only [S, compare_rotCube_one] using
      (TwoLevel.chainA_cube_subset (y j) (show i - 3 ≤ i - 1 by omega))
  have hf : IntegrableOn f U := (exrepl_integrable_dot w.grad_memVectorL2 w.grad_memVectorL2).const_mul ν
  have hf0 : ∀ p, 0 ≤ f p := fun p ↦ mul_nonneg hν.le (vecNormSq_nonneg _)
  have hfA : IntegrableOn f A := hf.mono_set (exreplAnnulus_subset x i)
  have hfT (j) (hj : j ∈ J) : IntegrableOn f (T j) := hf.mono_set ((hTS j).trans (hSU j hj))
  have hpatch (j) (hj : j ∈ J) :
      ∫ p in T j, f p ≤ D * 2 ^ 4 * R ^ 2 * σ * ((3 : ℝ) ^ (i + 2)) ^ d *
        cubeOscillation U (i + 2) w.toFun ^ 2 := by
    have hSo : IsOpen (S j) := (rotCube_isDomain (one_mem _) (y j) _).1
    have haS := compare_isUniformlyElliptic_mono ha ((hSU j hj).trans hUtop)
    have hsymS := ae_restrict_of_ae_restrict_of_subset (hSU j hj) hsym
    have hagS : ∀ᵐ p ∂volume.restrict (S j), a p = a' p := by
      filter_upwards [ae_restrict_mem hSo.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (hSU j hj) hag] with p hp hpEq
      exact hpEq fun hpQ ↦ ((hS j hj) hp).2 (subset_closure hpQ)
    have huS := isDivFormWeakSolutionOn_restrict hSo (hSU j hj) hu
    have hvS := exrepl_solution_congr hagS (isDivFormWeakSolutionOn_restrict hSo (hSU j hj) hv)
    let us := u.restrict hSo (hSU j hj)
    let vs := v.restrict hSo (hSU j hj)
    let ws := us - vs
    have hwS : IsDivFormWeakSolutionOn a (S j) ws 0 :=
      exrepl_solution_sub (u := us) (v := vs) haS huS hvS
    have hwfun : ws.toFun = w.toFun := by simp only [ws, w, H1Function.sub_toFun]; rfl
    have hwgrad : ws.grad = w.grad := by simp only [ws, w, H1Function.sub_grad]; rfl
    have hE := (HK x (y j) i (i - 1) (by omega) (by omega) (hy j hj).1 a ha σ hσ
      (1 / 32) (by norm_num)).trans (mul_le_mul_of_nonneg_left herr hK0.le)
    rw [mul_inv_cancel₀ hK0.ne'] at hE
    have hZ : 1 + homogErrorS (1 / 32) 1 (y j) (i - 1) (fun p ↦ a p - 0) σ ≤ 2 := by
      simp only [sub_zero]
      linarith only [hE]
    have hrot (z : Vec d) (r : ℤ) : rotCube (1 : Mat d) z r = cube z r := compare_rotCube_one z r
    have hlocal := HD (y j) (i - 1) a haS ν hν hsymS 0
      (by rw [neg_zero]; exact Matrix.transpose_zero) σ 2 hσ hZ ws hwS (y j)
      (by rw [sub_self, norm_zero]; positivity)
    have hind : i - 1 - 2 = i - 3 := by omega
    rw [hind, hrot (y j) (i - 3), hwfun, hwgrad] at hlocal
    have hsubrot : rotCube (1 : Mat d) (y j) (i - 1) ⊆ rotCube (1 : Mat d) x (i + 2) := by
      rw [hrot x (i + 2)]
      exact hSU j hj
    have hwMem : MemLp w.toFun 2 (volume.restrict (rotCube (1 : Mat d) x (i + 2))) := by
      rw [hrot]
      exact w.memL2
    have hosc := cubeOscillation_le_of_subset (one_mem _) (one_mem _) hsubrot hwMem
    rw [hrot x (i + 2),
      show (((i + 2 : ℤ) : ℝ) - (i - 1 : ℤ)) = 3 by push_cast; ring] at hosc
    change cubeOscillation (S j) (i - 1) w.toFun ≤ R * cubeOscillation U (i + 2) w.toFun at hosc
    have hosc0 : 0 ≤ cubeOscillation (S j) (i - 1) w.toFun :=
      mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
    have hsq := pow_le_pow_left₀ hosc0 hosc 2
    have hvol := TwoLevel.chain_volume_cube (y j) (i - 3)
    have hV : 0 < ((3 : ℝ) ^ (i - 3)) ^ d := by positivity
    have hVle : ((3 : ℝ) ^ (i - 3)) ^ d ≤ ((3 : ℝ) ^ (i + 2)) ^ d :=
      pow_le_pow_left₀ (by positivity) (zpow_le_zpow_right₀ (by norm_num) (by omega)) d
    calc
      ∫ p in T j, f p = ((3 : ℝ) ^ (i - 3)) ^ d *
          (ν * volumeAverage (T j) (fun p ↦ vecNormSq (w.grad p))) :=
        (exjchain_avg hvol hV _).symm
      _ ≤ ((3 : ℝ) ^ (i - 3)) ^ d * (D * 2 ^ 4 * σ * cubeOscillation (S j) (i - 1) w.toFun ^ 2) :=
        mul_le_mul_of_nonneg_left hlocal hV.le
      _ ≤ _ := by
        calc
          _ ≤ ((3 : ℝ) ^ (i + 2)) ^ d * (D * 2 ^ 4 * σ * (R * cubeOscillation U (i + 2) w.toFun) ^ 2) :=
            mul_le_mul hVle (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity) (by positivity)
          _ = _ := by ring
  refine ⟨hfA, ?_⟩
  have hle := qordAnnulus_integral_le_cover (isOpen_exreplAnnulus x i).measurableSet
    hfA hf0 hfT hcover
  refine hle.trans ((Finset.sum_le_sum hpatch).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (J.card : ℝ) ≤ N := by
    exact_mod_cast (show J.card ≤ N by simpa only [Fintype.card_fin] using J.card_le_univ)
  calc
    _ ≤ (N : ℝ) * (D * 2 ^ 4 * R ^ 2 * σ * ((3 : ℝ) ^ (i + 2)) ^ d *
        cubeOscillation U (i + 2) w.toFun ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end QuenchedIntermittency
