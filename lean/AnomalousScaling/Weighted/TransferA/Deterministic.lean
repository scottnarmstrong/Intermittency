module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Weighted.TransferA.Subdivision
import AnomalousScaling.Weighted.TransferA.BaseCubes
import AnomalousScaling.Weighted.TransferA.FamilyError
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Perturb.SmoothFamily
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Shells.Radius
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Algsuperdiff.Section5.Support.ShellPerturbation
import Algsuperdiff.Section5.Support.VecGauge

/-!
# The canonical error through the error of its family

AZ `sections/08-weighted.tex:411-417`, the part of the proof of `l.wt.transfer`(a) which holds at
every sample point: the identity
`a_{c^◇} - H^◇_w + K - (K)_{G_w} = a_l + K' - (K')_{G_w}` with `K' = K + k_{c^◇} - k_l`; with
`B = σ^{-1} 3^{γl} (𝔯 + Z^◇_w)` and `E_∘ = ℰ_𝒜(a_l, σ)`,
`𝔈^{◇,s}_w(𝔯) ≤ C s^{-1} (1 + E_∘ + B)² (E_∘ + B)`, and `E_∘ ≤ √2 Σ_Q ℰ_s(Q;a_l,σ)` over at most
`C` rotated cubes `Q` of scale `l`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-! ### Perturbations of a window -/

/-- Radii of skew perturbations add. -/
theorem add_mem_perturbations {w : Window d} {γ r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {K L : Vec d → Mat d} (hK : K ∈ w.perturbations γ r) (hL : L ∈ w.perturbations γ r') :
    K + L ∈ w.perturbations γ (r + r') := by
  have hD : ∀ x ∈ w.nbhd (rhoC d + 3), fderiv ℝ (K + L) x = fderiv ℝ K x + fderiv ℝ L x :=
    fun x hx ↦ fderiv_add (hK.1 x hx) (hL.1 x hx)
  refine ⟨fun x hx ↦ (hK.1 x hx).add (hL.1 x hx), fun x hx ↦ ?_, ?_⟩
  · have h1 := hK.2.1 x hx
    have h2 := hL.2.1 x hx
    simp only [matTranspose, Pi.add_apply, Matrix.transpose_add, neg_add] at h1 h2 ⊢
    rw [h1, h2]
  rw [ENNReal.ofReal_add hr hr']
  refine le_trans ?_ (add_le_add hK.2.2 hL.2.2)
  unfold Window.radius
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  refine add_le_add (mul_le_mul_right (iSup₂_le fun x hx ↦ ?_) _)
    (mul_le_mul_right (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_) _)
  · refine le_trans ?_ (add_le_add (le_iSup₂ x hx) (le_iSup₂ x hx))
    rw [hD x hx]
    exact (ENNReal.ofReal_le_ofReal (matrixDerivativeNorm_add_le _ _)).trans
      ENNReal.ofReal_add_le
  · refine le_trans ?_ (add_le_add (le_iSup₂_of_le x hx (le_iSup₂ y hy))
      (le_iSup₂_of_le x hx (le_iSup₂ y hy)))
    rw [hD x hx, hD y hy, add_sub_add_comm]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    rw [← add_div]
    exact div_le_div_of_nonneg_right (matrixDerivativeNorm_add_le _ _) (vecNorm_nonneg _)

/-- A perturbation of radius `r` is a skew field of class `W^{2,∞}(Ω_w)` of size at most
`σ^{-1} 3^{γl} r` at the scale of the window. -/
theorem skewSize_le_of_mem_perturbations {w : Window d} {γ r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ)
    {K : Vec d → Mat d} (hK : K ∈ w.perturbations γ r) :
    IsSkewW2Infty (w.nbhd (rhoC d + 3)) K ∧
      skewSize σ w.scale (w.nbhd (rhoC d + 3)) K ≤
        ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ (γ * (w.scale : ℝ)) * r) := by
  refine ⟨⟨hK.2.1, hK.1, ?_⟩, (rootNear_skewSize_le w γ hσ K).trans ?_⟩
  swap
  · rw [ENNReal.ofReal_mul' hr]
    exact mul_le_mul_right hK.2.2 _
  set U := w.nbhd (rhoC d + 3) with hUdef
  set B := ⨆ x ∈ U, ⨆ y ∈ U,
    ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K x - fderiv ℝ K y) / vecNorm (x - y)) with hB
  have hBt : B ≠ ∞ := fun h ↦ by
    have hrad := hK.2.2
    rw [Window.radius, ← hUdef, ← hB, h,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (zpow_pos three_pos _)).ne', add_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos three_pos _)).ne'] at hrad
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hrad)
  refine ⟨Real.toNNReal ((d : ℝ) * (B.toReal * Real.sqrt d)),
    LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hD : matrixDerivativeNorm (fderiv ℝ K x - fderiv ℝ K y) ≤ B.toReal * vecNorm (x - y) := by
    rcases eq_or_ne x y with rfl | hne
    · rw [sub_self, sub_self, show vecNorm (0 : Vec d) = 0 by simp [vecNorm], mul_zero]
      exact Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_zero_le
    have hv : 0 < vecNorm (x - y) := norm_pos_iff.2 fun h ↦ hne (sub_eq_zero.1
      (WithLp.toLp_injective 2 h))
    exact (div_le_iff₀ hv).1 ((ENNReal.ofReal_le_iff_le_toReal hBt).1
      (le_iSup₂_of_le x hx (le_iSup₂ (f := fun y (_ : y ∈ U) ↦ ENNReal.ofReal
        (matrixDerivativeNorm (fderiv ℝ K x - fderiv ℝ K y) / vecNorm (x - y))) y hy)))
  refine (Algsuperdiff.Section5.Support.norm_le_dim_mul_matrixDerivativeNorm _).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD.trans (mul_le_mul_of_nonneg_left
    (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _) ENNReal.toReal_nonneg))
    (Nat.cast_nonneg d)

/-! ### The field of a canonical error -/

/-- A field which is differentiable on `Ω_V` is integrable on every subset of `G_V`. -/
theorem integrableOn_of_differentiableAt_nbhd [NeZero d] (V : Window d) {M : Vec d → Mat d}
    (hM : ∀ x ∈ V.nbhd (rhoC d + 3), DifferentiableAt ℝ M x) {S : Set (Vec d)}
    (hS : S ⊆ V.bigCube) (i j : Fin d) : IntegrableOn (fun x ↦ M x i j) S volume := by
  have hGb : Bornology.IsBounded V.bigCube := (rotCube_isDomain V.rot.2 V.centre _).2.1
  refine (ContinuousOn.integrableOn_compact hGb.isCompact_closure fun x hx ↦ ?_).mono_set
    (hS.trans subset_closure)
  exact ((continuous_id.matrix_elem i j).continuousAt.comp
    (hM x (V.closure_bigCube_subset hx)).continuousAt).continuousWithinAt

/-- The band `k_{c'} - k_l` is a perturbation of the window of radius `Z`, also when it is
empty. -/
theorem shellBand_mem_perturbations_of_le [NeZero d] (γ : ℝ) (w : Window d) {c : ℤ}
    (hc : w.scale ≤ c) (ω : ℤ → ShellField d) :
    shellBand ω w.scale c ∈ w.perturbations γ (windowShellSum γ c w ω) := by
  rcases hc.eq_or_lt with h | h
  · have h0 : shellBand ω w.scale c = 0 := by
      funext x
      rw [← h]
      exact sub_self _
    have hn : matrixDerivativeNorm (0 : MatrixDerivative d) = 0 :=
      le_antisymm Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_zero_le
        (matrixDerivativeNorm_nonneg _)
    rw [h0]
    exact ⟨fun x _ ↦ differentiableAt_const _, fun x _ ↦ by simp [matTranspose],
      by simp [Window.radius, hn]⟩
  · exact shellBand_mem_windowPerturbations γ w h le_rfl ω

private theorem transfer_average_add [NeZero d] (V : Window d) {K L : Vec d → Mat d}
    (hK : ∀ x ∈ V.nbhd (rhoC d + 3), DifferentiableAt ℝ K x)
    (hL : ∀ x ∈ V.nbhd (rhoC d + 3), DifferentiableAt ℝ L x) :
    volumeAverageMat V.bigCube (K + L) =
      volumeAverageMat V.bigCube K + volumeAverageMat V.bigCube L := by
  ext i j
  change volumeAverage V.bigCube (fun x ↦ K x i j + L x i j) = _
  unfold volumeAverage
  rw [integral_add (integrableOn_of_differentiableAt_nbhd V hK le_rfl i j)
    (integrableOn_of_differentiableAt_nbhd V hL le_rfl i j), mul_add]
  rfl

/-- `a_{c^◇} - H^◇_w + K - (K)_G = a_l + K' - (K')_G` with `K' = K + k_{c^◇} - k_l`, and `K'`
has radius at most `𝔯 + Z^◇_w` (`08:411`). -/
theorem exists_canonicalField_add_eq [NeZero d] (ν γ : ℝ) (w : Window d) {cW : ℤ}
    (hcW : w.scale ≤ cW) (F : Flavor) {r : ℝ} (hr : 0 ≤ r) (ω : ℤ → ShellField d)
    {K : Vec d → Mat d} (hK : K ∈ w.perturbations γ r) :
    ∃ K' ∈ w.perturbations γ (r + windowShellSum γ (F.cutoff w.scale cW) w ω),
      (fun z ↦ canonicalField ν w cW F ω z + (K z - volumeAverageMat w.bigCube K)) =
        fun z ↦ coeffField ν w.scale ω z + (K' z - volumeAverageMat w.bigCube K') := by
  set c := F.cutoff w.scale cW with hc
  have hlc : w.scale ≤ c := by
    rw [hc]
    cases F <;> first | exact hcW | exact le_rfl
  set L := shellBand ω w.scale c with hL
  have hLmem : L ∈ w.perturbations γ (windowShellSum γ c w ω) :=
    shellBand_mem_perturbations_of_le γ w hlc ω
  refine ⟨K + L, add_mem_perturbations hr (windowShellSum_nonneg _ _ _ _) hK hLmem, ?_⟩
  have hfield : ∀ y, coeffField ν c ω y - coeffField ν w.scale ω y = L y := fun y ↦ by
    rw [coeffField_eq_add_shellBand ν ω w.scale c y, add_sub_cancel_left]
  funext z
  have hz : (coeffField ν c ω z : Mat d) = coeffField ν w.scale ω z + L z :=
    coeffField_eq_add_shellBand ν ω w.scale c z
  change coeffField ν c ω z - volumeAverageMat w.bigCube
      (fun y ↦ coeffField ν c ω y - coeffField ν w.scale ω y) +
      (K z - volumeAverageMat w.bigCube K) = _
  rw [funext hfield, hz, transfer_average_add w hK.1 hLmem.1, Pi.add_apply]
  abel

/-- **`l.wt.transfer`(a), deterministic part** (`08:411-417`). -/
theorem canonicalError_le_poly (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (ν : ℝ), 0 < ν → ∀ (γ : ℝ) (σbar : ℤ → ℝ) (w : Window d),
      0 < σbar w.scale → ∀ cW : ℤ, w.scale ≤ cW → ∀ (F : Flavor) (s r : ℝ), 0 < s →
      s ≤ 1 / 32 → 0 ≤ r → ∃ T : Finset (Vec d), T.card ≤ N ∧
        (∀ y ∈ T, rotCube (w.rot : Mat d) y w.scale ⊆ w.nbhd (rhoC d + 3)) ∧
        ∀ ω : ℤ → ShellField d, ∀ X B : ℝ,
          Real.sqrt 2 * ∑ y ∈ T, homogErrorS s (w.rot : Mat d) y w.scale
            (coeffField ν w.scale ω) (σbar w.scale) ≤ X →
          (σbar w.scale)⁻¹ * (3 : ℝ) ^ (γ * (w.scale : ℝ)) *
            (r + windowShellSum γ (F.cutoff w.scale cW) w ω) ≤ B →
          canonicalError ν γ σbar w cW F s r ω ≤
            ENNReal.ofReal (C * s⁻¹ * (1 + X + B) ^ 2 * (X + B)) := by
  obtain ⟨C, hC, hmain⟩ := familyError_add_smooth_skew_sup_le (d := d) hd
    ((2 * (rhoC d + 3) + 1) * Real.sqrt d)
  obtain ⟨N, hN⟩ := exists_base_cubes d
  refine ⟨C, hC, N, fun ν hν γ σbar w hσ cW hcW F s r hs hs' hr ↦ ?_⟩
  obtain ⟨T, hTcard, hTsub, hTlow, hTup⟩ := hN w F
  refine ⟨T, hTcard, hTsub, fun ω X B hX hB ↦ ?_⟩
  set σ := σbar w.scale with hσdef
  set U := w.nbhd (rhoC d + 3) with hUdef
  have hUo : IsOpen U := rootNear_isOpen_nbhd w _
  have hUb : Bornology.IsBounded U := rootNear_isBounded_nbhd w _
  have hUc : Convex ℝ U := rootNear_convex_nbhd w _
  have hUdiam : ∀ y ∈ U, ∀ z ∈ U,
      vecNorm (y - z) ≤ (2 * (rhoC d + 3) + 1) * Real.sqrt d * (3 : ℝ) ^ w.scale :=
    fun y hy z hz ↦ rootNear_vecNorm_sub_le_of_mem_nbhd w hy hz
  set a : CoeffField d := (coeffField ν w.scale ω).toFun with ha
  have haU : IsUniformlyElliptic U a := coeffField_isUniformlyElliptic hν w.scale ω hUb
  set A := w.cubeFamily F
  set wt := w.errorWeight F s
  have hA : IsWeightedFamily A wt := w.isWeightedFamily F hs hs'
  have hsub : ∀ k, ∀ Q ∈ A k, Q ⊆ U := by
    rintro k _ ⟨x, hx, rfl⟩
    exact subset_closure.trans (w.closure_rotCube_family_subset hx)
  have hGdom := rotCube_isDomain w.rot.2 w.centre (w.scale + cG d)
  have hGo : IsOpen w.bigCube := (isOpenBoundedConvexDomain_rotCube w.rot.2 _ _).1
  have hGvol : 0 < (volume w.bigCube).toReal :=
    ENNReal.toReal_pos (hGo.measure_pos volume hGdom.2.2).ne' hGdom.2.1.measure_lt_top.ne
  have hAtop : ∀ k > w.scale + 2, A k = ∅ := fun k hk ↦
    Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun x hx ↦
      not_le.2 hk ((Window.le_top_of_mem_family hx).trans (w.top_le F)))
  have hwt : ∀ k, (A k).Nonempty → wt k = (1 - (3 : ℝ) ^ (-(2 * s))) *
      (3 : ℝ) ^ (-(2 * s) * ((w.scale - k : ℤ) : ℝ)) := by
    rintro k ⟨_, x, hx, -⟩
    exact ite_eq_left (Window.le_top_of_mem_family hx)
  -- the error of the family
  set E := familyError A wt a σ with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hEX : E ≤ X := by
    refine le_trans ?_ hX
    exact windowError_le_sum_homogErrorS w F hs hs' hσ haU hTsub hTlow hTup
  have hZ := windowShellSum_nonneg γ (F.cutoff w.scale cW) w ω
  set B₀ := σ⁻¹ * (3 : ℝ) ^ (γ * (w.scale : ℝ)) *
    (r + windowShellSum γ (F.cutoff w.scale cW) w ω) with hB₀def
  have hB₀ : 0 ≤ B₀ := mul_nonneg (mul_nonneg (inv_nonneg.2 hσ.le)
    (Real.rpow_nonneg zero_le_three _)) (add_nonneg hr hZ)
  have key := hmain hs hs' hσ hUo hUb hUc hUdiam hGo.measurableSet hGvol
    (subset_closure.trans w.closure_bigCube_subset) hA (isSubdivisionClosed_cubeFamily w F)
    hAtop hwt hsub haU hB₀
  dsimp only at key
  obtain ⟨hfin, hsum, hbound, -⟩ := key
  set S : Set (Vec d) → ℝ≥0∞ := fun Q ↦
    ⨆ K : {K : Vec d → Mat d // IsSkewW2Infty U K ∧ skewSize σ w.scale U K ≤ ENNReal.ofReal B₀},
      ENNReal.ofReal (coarseJ Q (fun y ↦ a y + (K.1 y - volumeAverageMat w.bigCube K.1)) σ)
    with hS
  set f : ℤ → ℝ := fun k ↦ wt k * sSup ((fun Q ↦ (S Q).toReal) '' A k) with hf
  change Summable f at hsum
  change Real.sqrt (∑' k, f k) ≤ C * s⁻¹ * (1 + E + B₀) ^ 2 * (E + B₀) at hbound
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ mul_nonneg (hA.2.2.2.1 k)
    (Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ ENNReal.toReal_nonneg)
  have hlevel : ∀ k, canonicalLevel ν γ σbar w cW F r k ω ≤
      ENNReal.ofReal (sSup ((fun Q ↦ (S Q).toReal) '' A k)) := by
    intro k
    refine iSup₂_le fun x hx ↦ iSup₂_le fun K hK ↦ ?_
    have hQ : rotCube (w.rot : Mat d) x k ∈ A k := ⟨x, hx, rfl⟩
    obtain ⟨K', hK', heq⟩ := exists_canonicalField_add_eq ν γ w hcW F hr ω hK
    have hsize := skewSize_le_of_mem_perturbations (add_nonneg hr hZ) hσ hK'
    have h1 : ENNReal.ofReal (coarseJ (rotCube (w.rot : Mat d) x k)
        (fun z ↦ canonicalField ν w cW F ω z + (K z - volumeAverageMat w.bigCube K)) σ) ≤
        S (rotCube (w.rot : Mat d) x k) := by
      rw [heq]
      exact le_iSup_of_le ⟨K', hsize⟩ le_rfl
    have hS' : S (rotCube (w.rot : Mat d) x k) ≠ ∞ := hfin k _ hQ
    refine h1.trans ((ENNReal.ofReal_toReal hS').symm.le.trans ?_)
    exact ENNReal.ofReal_le_ofReal
      (le_csSup ((hA.2.1 k).image _).bddAbove (Set.mem_image_of_mem _ hQ))
  have htsum : ENNReal.ofReal (1 - (3 : ℝ) ^ (-(2 * s))) *
      ∑' n : ℕ, ENNReal.ofReal
          ((3 : ℝ) ^ (-(2 * s) * ((w.scale - (F.top w.scale - n) : ℤ) : ℝ))) *
        canonicalLevel ν γ σbar w cW F r (F.top w.scale - n) ω ≤
      ENNReal.ofReal (∑' k, f k) := by
    rw [← ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hf0 hsum]
    have hinj : Function.Injective fun n : ℕ ↦ F.top w.scale - (n : ℤ) := fun m n h ↦ by
      simp only at h
      lia
    refine le_trans (ENNReal.tsum_le_tsum fun n ↦ ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun k ↦ ENNReal.ofReal (f k))
    have h1 : 0 ≤ 1 - (3 : ℝ) ^ (-(2 * s)) := sub_nonneg.2
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hs]))
    have hw : wt (F.top w.scale - n) = (1 - (3 : ℝ) ^ (-(2 * s))) *
        (3 : ℝ) ^ (-(2 * s) * ((w.scale - (F.top w.scale - n) : ℤ) : ℝ)) :=
      ite_eq_left (sub_le_self _ (Int.natCast_nonneg n))
    refine (mul_le_mul_right (mul_le_mul_right (hlevel _) _) _).trans (le_of_eq ?_)
    simp only [hf, hw]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _), ← ENNReal.ofReal_mul h1,
      ← mul_assoc]
  have hmono : C * s⁻¹ * (1 + E + B₀) ^ 2 * (E + B₀) ≤ C * s⁻¹ * (1 + X + B) ^ 2 * (X + B) := by
    have hX0 : 0 ≤ X := hE0.trans hEX
    have hB0 : 0 ≤ B := hB₀.trans hB
    have h1 : 0 ≤ C * s⁻¹ := mul_nonneg hC.le (inv_nonneg.2 hs.le)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg (add_nonneg zero_le_one hE0) hB₀) (add_le_add (add_le_add le_rfl hEX) hB) 2) h1)
      (add_le_add hEX hB) (add_nonneg hE0 hB₀) (mul_nonneg h1 (sq_nonneg _))
  unfold canonicalError
  refine (ENNReal.rpow_le_rpow htsum (by norm_num)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hf0) (by norm_num), ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (hbound.trans hmono)

end AnomalousScaling.Weighted
