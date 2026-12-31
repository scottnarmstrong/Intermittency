module

public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Prelim.HomogModel.Diffusivity
public import Homogenization.Sobolev.WeakDerivatives
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.Assembly
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# Forcing from a localized Hölder bound

The forcing estimate in AZ Lemma `l.pre.regularity` (c),
sections/05-preliminaries.tex:325–329.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
  (norm_le_vecNorm vecNorm_le_sqrt_dim_mul_norm)
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
  (exists_lipschitz_ae_eq_of_hasWeakPartialDeriv_bound)
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

private theorem regC_vecNorm_sub_le {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {z x y : Vec d} {l : ℤ}
    (hx : x ∈ rotCube R z l) (hy : y ∈ rotCube R z l) :
    vecNorm (x - y) ≤ max 1 (Real.sqrt d) * (3 : ℝ) ^ (l : ℝ) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  rw [show matVecMul R x - matVecMul R y = matVecMul R (x - y) from
    (Matrix.mulVec_sub R x y).symm, vecNorm_matVecMul_orthogonal hR, Real.rpow_intCast]
  rw [mem_cube_iff_norm_sub_lt] at hx hy
  have hxy : ‖x - y‖ ≤ (3 : ℝ) ^ l := by
    calc
      ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
        rw [norm_sub_rev y z]
        exact norm_sub_le_norm_sub_add_norm_sub x z y
      _ ≤ _ := by linarith only [hx, hy]
  exact (vecNorm_le_sqrt_dim_mul_norm _).trans (mul_le_mul (le_max_right _ _) hxy
    (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))

private theorem regC_rpow_distance {A r p : ℝ} {l : ℤ} (hA : 1 ≤ A)
    (hr : 0 ≤ r) (hd : r ≤ A * (3 : ℝ) ^ (l : ℝ)) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    r ^ p ≤ A * (3 : ℝ) ^ (p * l) := by
  calc
    _ ≤ (A * (3 : ℝ) ^ (l : ℝ)) ^ p := Real.rpow_le_rpow hr hd hp
    _ = A ^ p * (3 : ℝ) ^ (p * l) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        mul_comm (l : ℝ) p]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hA hp₁).trans_eq (Real.rpow_one A)) (by positivity)

private theorem regC_exists_forcing_rep {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {f : Vec d → Vec d} {G : Vec d → Mat d} {F D : ℝ} (hD : 0 ≤ D)
    (hf : AEStronglyMeasurable f (volume.restrict U))
    (hG : ∀ i j, AEStronglyMeasurable (fun x ↦ G x j i) (volume.restrict U))
    (hfF : ∀ᵐ x ∂volume.restrict U, vecNorm (f x) ≤ F)
    (hGD : ∀ i j, ∀ᵐ x ∂volume.restrict U, |G x j i| ≤ D)
    (hweak : ∀ i j, HasWeakPartialDerivOn U i (fun x ↦ f x j) (fun x ↦ G x j i)) :
    ∃ v : Vec d → Vec d, v =ᵐ[volume.restrict U] f ∧
      (∀ x ∈ U, ‖v x‖ ≤ F) ∧ (∀ x y, ‖v x - v y‖ ≤ (d : ℝ) * D * ‖x - y‖) := by
  have hcomp (j : Fin d) : MemLp (fun x ↦ f x j) ∞ (volume.restrict U) :=
    memLp_top_of_bound ((continuous_apply j).comp_aestronglyMeasurable hf) F
      (hfF.mono fun x hx ↦ (norm_le_pi_norm (f x) j).trans ((norm_le_vecNorm _).trans hx))
  have hmem i j : MemLp (fun x ↦ G x j i) ∞ (volume.restrict U) :=
    memLp_top_of_bound (hG i j) D (by simpa only [Real.norm_eq_abs] using hGD i j)
  choose v hv hve using fun j ↦ exists_lipschitz_ae_eq_of_hasWeakPartialDeriv_bound
    hU hD (hcomp j) (fun i ↦ hmem i j) (fun i ↦ hGD i j) (fun i ↦ hweak i j)
  let w (x : Vec d) : Vec d := fun j ↦ v j x
  have hw : w =ᵐ[volume.restrict U] f :=
    (ae_all_iff.2 hve).mono fun _ hx ↦ funext hx
  have hLip (x y : Vec d) : ‖w x - w y‖ ≤ (d : ℝ) * D * ‖x - y‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
      change ‖v j x - v j y‖ ≤ _
      rw [Real.norm_eq_abs]
      exact hv j x y
  have hc : Continuous w := LipschitzWith.continuous
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg d) hD)]
      exact hLip x y)
  have he := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d)))
    (f := fun x ↦ max ‖w x‖ F) (g := fun _ ↦ F)
    ((hw.and hfF).mono fun x hx ↦ max_eq_right (hx.1.symm ▸ (norm_le_vecNorm _).trans hx.2))
    hU.isOpen ((hc.norm.max continuous_const).continuousOn) continuousOn_const
  exact ⟨w, hw, fun x hx ↦ (le_max_left _ _).trans_eq (he hx), hLip⟩

private theorem regC_product_half {R S : Mat d} {z z' : Vec d} {l l' : ℤ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hsub : rotCube S z' l' ⊆ rotCube R z l)
    {u : Vec d → ℝ} {v : Vec d → Vec d} {a M F D : ℝ}
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hu : ∀ x ∈ rotCube R z l, ∀ y ∈ rotCube R z l,
      |u x - u y| ≤ M * (3 : ℝ) ^ ((l : ℝ) / 8) * vecNorm (x - y) ^ (7 / 8 : ℝ))
    (huM : ∀ x ∈ rotCube R z l, |u x - a| ≤ M * (3 : ℝ) ^ (l : ℝ))
    (hvF : ∀ x ∈ rotCube R z l, ‖v x‖ ≤ F)
    (hvD : ∀ x y, ‖v x - v y‖ ≤ (d : ℝ) * D * ‖x - y‖) :
    let A := max 1 (Real.sqrt (d : ℝ))
    holderHalfSup (rotCube S z' l') (fun x ↦ (u x - a) • v x) ≤ ENNReal.ofReal
      (A ^ 3 * max 1 (d : ℝ) * M * (F * (3 : ℝ) ^ (l : ℝ) +
        D * (3 : ℝ) ^ (2 * (l : ℝ))) * (3 : ℝ) ^ ((3 * (l' : ℝ) - 7 * l) / 8)) := by
  let A := max 1 (Real.sqrt (d : ℝ))
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  let B := max 1 (d : ℝ)
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hthree : (0 : ℝ) < 3 := by norm_num
  apply iSup₂_le
  intro x hx
  apply iSup₂_le
  intro y hy
  change ENNReal.ofReal
    (vecNorm ((u x - a) • v x - (u y - a) • v y) / vecNorm (x - y) ^ (1 / 2 : ℝ)) ≤ _
  rcases eq_or_ne x y with rfl | hxy
  · simp [vecNorm]
  let r := vecNorm (x - y)
  have hr : 0 < r := (norm_pos_iff.2 (sub_ne_zero.2 hxy)).trans_le (norm_le_vecNorm _)
  have ht := regC_rpow_distance hA hr.le (regC_vecNorm_sub_le hR (hsub hx) (hsub hy))
    (p := 1 / 8) (by norm_num) (by norm_num)
  have hs := regC_rpow_distance hA hr.le (regC_vecNorm_sub_le hS hx hy)
    (p := 3 / 8) (by norm_num) (by norm_num)
  have hnorm : ‖(u x - a) • v x - (u y - a) • v y‖ ≤
      M * (3 : ℝ) ^ ((l : ℝ) / 8) * r ^ (7 / 8 : ℝ) * F +
      M * (3 : ℝ) ^ (l : ℝ) * ((d : ℝ) * D * r) := by
    rw [show (u x - a) • v x - (u y - a) • v y =
      (u x - u y) • v x + (u y - a) • (v x - v y) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul (hu x (hsub hx) y (hsub hy)) (hvF x (hsub hx))
      (norm_nonneg _) (by positivity))
      (mul_le_mul (huM y (hsub hy)) ((hvD x y).trans
        (mul_le_mul_of_nonneg_left (norm_le_vecNorm _) (by positivity))) (norm_nonneg _)
        (by positivity))
  have hnorm' : vecNorm ((u x - a) • v x - (u y - a) • v y) ≤
      A * (M * (3 : ℝ) ^ ((l : ℝ) / 8) * r ^ (7 / 8 : ℝ) * F +
        M * (3 : ℝ) ^ (l : ℝ) * ((d : ℝ) * D * r)) :=
    (vecNorm_le_sqrt_dim_mul_norm _).trans
      (mul_le_mul (le_max_right _ _) hnorm (norm_nonneg _) hA₀)
  change _ ≤ ENNReal.ofReal (A ^ 3 * B * M * _ * _)
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).2
  refine hnorm'.trans ?_
  have hsplit : r = r ^ (7 / 8 : ℝ) * r ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hr, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one]
  have hsplit' : r ^ (7 / 8 : ℝ) = r ^ (3 / 8 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hr]
    norm_num
  have ha : F ≤ A * B * F :=
    le_mul_of_one_le_left hF (one_le_mul_of_one_le_of_one_le hA hB)
  have hd : (d : ℝ) ≤ B := le_max_right _ _
  calc
    _ = A * M * (F * (3 : ℝ) ^ ((l : ℝ) / 8) +
        (d : ℝ) * D * (3 : ℝ) ^ (l : ℝ) * r ^ (1 / 8 : ℝ)) * r ^ (7 / 8 : ℝ) := by
      conv_lhs => arg 2; arg 2; arg 2; arg 2; rw [hsplit]
      ring
    _ ≤ A * M * (A * B * (F * (3 : ℝ) ^ ((l : ℝ) / 8) +
        D * (3 : ℝ) ^ (l : ℝ) * (3 : ℝ) ^ ((l : ℝ) / 8))) * r ^ (7 / 8 : ℝ) := by
      gcongr A * M * ?_ * _
      rw [mul_add]
      apply add_le_add
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      · rw [show (1 / 8 : ℝ) * l = (l : ℝ) / 8 by ring] at ht
        calc
          _ ≤ B * D * (3 : ℝ) ^ (l : ℝ) * (A * (3 : ℝ) ^ ((l : ℝ) / 8)) := by gcongr
          _ = _ := by ring
    _ ≤ A * M * (A * B * (F * (3 : ℝ) ^ ((l : ℝ) / 8) +
        D * (3 : ℝ) ^ (l : ℝ) * (3 : ℝ) ^ ((l : ℝ) / 8))) *
        ((A * (3 : ℝ) ^ ((3 / 8 : ℝ) * l')) * r ^ (1 / 2 : ℝ)) := by
      rw [hsplit']
      gcongr
    _ = _ := by
      have h₁ : (3 : ℝ) ^ ((l : ℝ) / 8) * (3 : ℝ) ^ ((3 / 8 : ℝ) * l') =
          (3 : ℝ) ^ (l : ℝ) * (3 : ℝ) ^ ((3 * (l' : ℝ) - 7 * l) / 8) := by
        rw [← Real.rpow_add hthree, ← Real.rpow_add hthree]
        congr 1
        ring
      have h₂ : (3 : ℝ) ^ (l : ℝ) * (3 : ℝ) ^ ((l : ℝ) / 8) *
          (3 : ℝ) ^ ((3 / 8 : ℝ) * l') =
          (3 : ℝ) ^ (2 * l : ℝ) * (3 : ℝ) ^ ((3 * (l' : ℝ) - 7 * l) / 8) := by
        rw [mul_assoc, h₁, ← mul_assoc, ← Real.rpow_add hthree]
        congr 2
        ring
      linear_combination
        A ^ 3 * B * M * F * r ^ (1 / 2 : ℝ) * h₁ +
        A ^ 3 * B * M * D * r ^ (1 / 2 : ℝ) * h₂

/-- Lemma `l.pre.regularity` (c): the centered product gains the exponent
`7/8 - γ` below the top scale. The matrix `G` lists the weak partial derivatives
of `f`; `F` and `D` bound the Euclidean length and the gradient operator norm a.e. -/
theorem exists_regularity_sizeDelta_product (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ C : ℝ, 1 ≤ C ∧
      ∀ (γ : ℝ) (model : ABKModel d), IsShellModel model γ cstar → γ ≤ γ₀ →
      ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (z : Vec d) (l : ℤ),
      let W := rotCube R z l
      ∀ (u : Vec d → ℝ), ContinuousOn u (closure W) →
      ∀ (f : Vec d → Vec d) (G : Vec d → Mat d),
      AEStronglyMeasurable f (volume.restrict W) →
      (∀ i j, AEStronglyMeasurable (fun x ↦ G x j i) (volume.restrict W)) →
      (∀ i j, HasWeakPartialDerivOn W i (fun x ↦ f x j) (fun x ↦ G x j i)) →
      ∀ (M Z F D : ℝ), 0 ≤ M → 0 ≤ Z → 0 ≤ F → 0 ≤ D →
      (∀ x ∈ W, ∀ y ∈ W, |u x - u y| ≤
        M * (3 : ℝ) ^ ((l : ℝ) / 8) * vecNorm (x - y) ^ (7 / 8 : ℝ)) →
      (∀ᵐ x ∂volume.restrict W, |u x - volumeAverage W u| ≤ M * (3 : ℝ) ^ (l : ℝ)) →
      (∀ᵐ x ∂volume.restrict W, vecNorm (f x) ≤ F) →
      (∀ᵐ x ∂volume.restrict W, matrixOperatorNorm (G x) ≤ D) →
      (3 : ℝ) ^ (l : ℝ) * F + (3 : ℝ) ^ (2 * l : ℝ) * D ≤ (3 : ℝ) ^ (γ * l) * Z →
      ∀ (S : Mat d), S ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (z' : Vec d) (l' : ℤ), l' ≤ l → rotCube S z' l' ⊆ W →
      sizeDelta (fun k ↦ Annealed.sigmaBar model k) l' (rotCube S z' l')
        (fun x ↦ (u x - volumeAverage W u) • f x) ≤
        ENNReal.ofReal (C * Real.sqrt γ * Z * M * (3 : ℝ) ^ (-((7 / 8 - γ) * ((l : ℝ) - l')))) := by
  obtain ⟨_, _, hdiff⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, hdiff⟩ := hdiff cstar hcstar
  let A := max 1 (Real.sqrt (d : ℝ))
  let B := max 1 (d : ℝ)
  let K := 3 / 2 * cstar ^ (-(1 / 2 : ℝ))
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨γ₀, hγ₀, max 1 (A ^ 3 * B * K), le_max_left _ _, ?_⟩
  intro γ model hmodel hγ R hR z l W u hu f G hf hG hweak M Z F D hM _hZ hF hD
    huH huM hfF hGD hZ S hS z' l' _hl hsub
  let Q := rotCube S z' l'
  let a := volumeAverage W u
  let σ : ℝ := Annealed.sigmaBar model l'
  have hσ : 0 < σ := (Annealed.sigmaBar model l').2
  have hW := isOpenBoundedConvexDomain_rotCube hR z l
  obtain ⟨v, hvae, hvF, hvD⟩ := regC_exists_forcing_rep hW hD hf hG hfF
    (fun i j ↦ hGD.mono fun x hx ↦ (abs_entry_le_matrixOperatorNorm (G x) j i).trans hx) hweak
  have hu' : ContinuousOn u W := hu.mono subset_closure
  have he := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d)))
    (f := fun x ↦ max |u x - a| (M * (3 : ℝ) ^ (l : ℝ))) (g := fun _ ↦ M * (3 : ℝ) ^ (l : ℝ))
    (huM.mono fun _ hx ↦ max_eq_right hx) hW.isOpen
    (fun x hx ↦ (((hu' x hx).sub continuousWithinAt_const).abs).max continuousWithinAt_const)
    continuousOn_const
  have hbound := regC_product_half hR hS hsub hM hF hD huH
    (fun x hx ↦ (le_max_left _ _).trans_eq (he hx)) hvF hvD
  have hrep : (fun x ↦ (u x - a) • v x) =ᵐ[volume.restrict Q]
      fun x ↦ (u x - a) • f x :=
    (ae_restrict_of_ae_restrict_of_subset hsub hvae).mono fun x hx ↦
      congrArg ((u x - a) • ·) hx
  have hseminorm : holderHalfSeminorm Q (fun x ↦ (u x - a) • f x) ≤ _ :=
    iInf₂_le_of_le _ hrep hbound
  have hinv := ((hdiff γ model hmodel).2 hγ l' l' le_rfl).2.2
  change σ⁻¹ * (3 : ℝ) ^ (γ * l') ≤ K * Real.sqrt γ at hinv
  have hthree : (0 : ℝ) < 3 := by norm_num
  rw [sizeDelta]
  refine (mul_le_mul' le_rfl hseminorm).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (σ⁻¹ * (3 : ℝ) ^ ((l' : ℝ) / 2)) *
        (A ^ 3 * B * M * ((3 : ℝ) ^ (γ * l) * Z) *
          (3 : ℝ) ^ ((3 * (l' : ℝ) - 7 * l) / 8)) := by
        gcongr
        simpa only [mul_comm F, mul_comm D] using hZ
    _ = A ^ 3 * B * (σ⁻¹ * (3 : ℝ) ^ (γ * l')) * Z * M *
        (3 : ℝ) ^ (-((7 / 8 - γ) * ((l : ℝ) - l'))) := by
      have hp : (3 : ℝ) ^ ((l' : ℝ) / 2) * (3 : ℝ) ^ (γ * l) *
          (3 : ℝ) ^ ((3 * (l' : ℝ) - 7 * l) / 8) =
          (3 : ℝ) ^ (γ * l') * (3 : ℝ) ^ (-((7 / 8 - γ) * ((l : ℝ) - l'))) := by
        simp only [← Real.rpow_add hthree]
        congr 1
        ring
      linear_combination (A ^ 3 * B * σ⁻¹ * Z * M) * hp
    _ ≤ A ^ 3 * B * (K * Real.sqrt γ) * Z * M *
        (3 : ℝ) ^ (-((7 / 8 - γ) * ((l : ℝ) - l'))) := by gcongr
    _ ≤ _ := by
      rw [show A ^ 3 * B * (K * Real.sqrt γ) * Z * M =
          (A ^ 3 * B * K) * Real.sqrt γ * Z * M by ring]
      gcongr
      exact le_max_right _ _

end AnomalousScaling.Prelim
