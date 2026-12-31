module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.FirstOrder.Shell.Glue
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Besov

/-!
# Consequences of the good event: quadratic means over the cells

For the proof of AZ Lemma `l.fo.good` (`sections/13-first-order.tex:219` and `:221`): the
quadratic mean of `𝖿(Q;g)` over `Q ∈ Q̃_{k^+}(V)` is bounded by the amplitude of `g`, and the
quadratic mean `B̄_φ` of a solution by its energy and these sizes.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg
  normalizedL2On_sq)
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `|V| ≤ #Q̃_l(V) |Q|` and `#Q̃_l(V) |Q| ≤ 3^d |V|`. -/
private theorem foGood_ncard_bounds (d : ℕ) {l t : ℤ} (h : l ≤ t) :
    ((3 : ℝ) ^ t) ^ d ≤ (foCentres d l t).ncard * ((3 : ℝ) ^ l) ^ d ∧
      ((foCentres d l t).ncard : ℝ) * ((3 : ℝ) ^ l) ^ d ≤ 3 ^ d * ((3 : ℝ) ^ t) ^ d := by
  have hcard : (cellIndex d l t).ncard = (3 ^ d) ^ (t - l).toNat := by
    rw [ncard_cellIndex_eq h, descendantsAtScale_eq_descendantsAtDepth (originCube d t)
      (by exact h), descendantsAtDepth_card]
    rfl
  have e : (((3 : ℝ) ^ d) ^ (t - l).toNat) * ((3 : ℝ) ^ l) ^ d = ((3 : ℝ) ^ t) ^ d := by
    rw [← pow_mul, mul_comm d, pow_mul, ← mul_pow, ← zpow_natCast (3 : ℝ) (t - l).toNat,
      ← zpow_add₀ (three_ne_zero' ℝ)]
    congr 2
    lia
  have hlow : (cellIndex d l t).ncard ≤ (foCentres d l t).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun z ↦ (3 : ℤ) • z)
      (fun z hz ↦ (three_smul_mem_foCentres h hz).1) (fun a _ b _ hab ↦ ?_) (finite_foCentres h)
    funext i
    have := congrFun hab i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    lia
  have h0 : (0 : ℝ) ≤ ((3 : ℝ) ^ l) ^ d := by positivity
  constructor
  · rw [← e]
    refine mul_le_mul_of_nonneg_right ?_ h0
    exact_mod_cast hcard ▸ hlow
  · rw [← e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h0
    exact_mod_cast hcard ▸ ncard_foCentres_le (d := d) h

/-- A sum over cubes which meet at most `3^d` times is at most `3^d` times the whole. -/
private theorem foGood_sum_setIntegral_le {x : Vec d} {k t : ℤ} (h : k ≤ t) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cube x t)) (h0 : ∀ p, 0 ≤ f p) :
    ∑ z ∈ (finite_foCentres (d := d) h).toFinset, ∫ p in cube (x + latticePt (k - 1) z) k, f p ≤
      3 ^ d * ∫ p in cube x t, f p := by
  classical
  set Z := (finite_foCentres (d := d) h).toFinset with hZ
  set B : (Fin d → ℤ) → Set (Vec d) := fun z ↦ cube (x + latticePt (k - 1) z) k with hB
  have hBm : ∀ z, MeasurableSet (B z) := fun z ↦ (compare_cube_domain _ _).1.isOpen.measurableSet
  have hBsub : ∀ z ∈ Z, B z ⊆ cube x t := fun z hz ↦
    foCentres_cube_subset ((finite_foCentres h).mem_toFinset.1 hz) x
  have hint : ∀ z ∈ Z, Integrable ((B z).indicator f) (volume.restrict (cube x t)) :=
    fun z _ ↦ hf.integrable.indicator (hBm z)
  have heq : ∀ z ∈ Z, ∫ p in B z, f p = ∫ p in cube x t, (B z).indicator f p := fun z hz ↦ by
    rw [setIntegral_indicator (hBm z), Set.inter_eq_self_of_subset_right (hBsub z hz)]
  rw [Finset.sum_congr rfl heq, ← integral_finsetSum _ hint, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hint) (hf.integrable.const_mul _) fun p ↦ ?_
  have hcount : (Z.filter fun z ↦ p ∈ B z).card ≤ 3 ^ d := by
    refine le_trans (le_of_eq ?_) (ncard_foCentres_mem_le x p k t)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [hZ, hB]
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (h0 p)

/-- The cells of scale `k` of the cubes of `Q̃_L(V)` are cells of `V`, each at most `3^d`
times. -/
private theorem foGood_sum_cells_le {k L mV : ℤ} (hkL : k ≤ L) (hL : L ≤ mV)
    {F : (Fin d → ℤ) → ℝ} (hF : ∀ w, 0 ≤ F w) :
    ∑ z ∈ (finite_foCentres (d := d) hL).toFinset,
        ∑ z' ∈ (finite_foCentres (d := d) hkL).toFinset, F ((3 : ℤ) ^ (L - k).toNat • z + z') ≤
      3 ^ d * ∑ w ∈ (finite_foCentres (d := d) (hkL.trans hL)).toFinset, F w := by
  classical
  set Z := (finite_foCentres (d := d) hL).toFinset with hZ
  set Z' := (finite_foCentres (d := d) hkL).toFinset with hZ'
  set W := (finite_foCentres (d := d) (hkL.trans hL)).toFinset with hW
  set e : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) :=
    fun p ↦ (3 : ℤ) ^ (L - k).toNat • p.1 + p.2 with he
  have hpt : ∀ z z' : Fin d → ℤ, latticePt (k - 1) (e (z, z')) =
      latticePt (L - 1) z + latticePt (k - 1) z' := fun z z' ↦ by
    have h3 : (3 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (L - k).toNat = (3 : ℝ) ^ (L - 1) := by
      rw [← zpow_natCast, ← zpow_add₀ (three_ne_zero' ℝ)]
      congr 1
      lia
    funext i
    simp only [he, latticePt, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    linear_combination (z i : ℝ) * h3
  have hsub : ∀ z ∈ Z, ∀ z' ∈ Z',
      cube (latticePt (k - 1) (e (z, z'))) k ⊆ cube (latticePt (L - 1) z) L := fun z _ z' hz' ↦ by
    rw [hpt]
    exact foCentres_cube_subset ((finite_foCentres hkL).mem_toFinset.1 hz') _
  have hmaps : ∀ p ∈ Z ×ˢ Z', e p ∈ W := fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    refine (finite_foCentres (hkL.trans hL)).mem_toFinset.2 ?_
    exact (hsub _ hp1 _ hp2).trans (by
      simpa only [zero_add] using
        foCentres_cube_subset ((finite_foCentres hL).mem_toFinset.1 hp1) 0)
  rw [← Finset.sum_product' Z Z' fun z z' ↦ F (e (z, z')), Finset.mul_sum]
  refine le_of_eq_of_le (Finset.sum_fiberwise_of_maps_to' hmaps F).symm
    (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF w)
  have hcount : ((Z ×ˢ Z').filter fun p ↦ e p = w).card ≤ 3 ^ d := by
    set A := (Z ×ˢ Z').filter fun p ↦ e p = w with hA
    have hinj : Set.InjOn Prod.fst (A : Set ((Fin d → ℤ) × (Fin d → ℤ))) := by
      intro a ha b hb hab
      have h := (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm
      simp only [he, hab] at h
      exact Prod.ext hab (add_left_cancel h)
    rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard ?_ ((finite_foCentres hL).subset fun z hz ↦ hz.1))
      (ncard_foCentres_mem_le 0 (latticePt (k - 1) w) L mV)
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hp, hpw⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    refine ⟨(finite_foCentres hL).mem_toFinset.1 hp1, ?_⟩
    rw [zero_add, ← hpw]
    refine hsub _ hp1 _ hp2 ?_
    rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    exact div_pos (zpow_pos three_pos _) two_pos
  exact_mod_cast hcount

/-- **`13:221`**: for a field of amplitude `θ` at the shell `k` on `V`, the quadratic mean of
`𝖿(Q;g)` over `Q ∈ Q̃_{k^+}(V)` is at most `C θ`. -/
theorem foGood_forcing_mean (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ θ : ℝ), 0 < σ → ∀ (xV : Vec d) (mV k : ℤ), k ≤ mV →
      ∀ g : Vec d → Vec d, HasFoAmplitude σ s θ xV mV k g →
        (∑ᶠ z ∈ foCentres d (foPlus mV k) mV,
            foForcing σ s (xV + latticePt (foPlus mV k - 1) z) (foPlus mV k) g ^ 2) /
          (foCentres d (foPlus mV k) mV).ncard ≤ (C * θ) ^ 2 := by
  obtain ⟨C, hC, H⟩ := foShell_amplitude_of_cells d hs
  refine ⟨3 * C * 3 ^ d, by positivity, fun σ θ hσ xV mV k hk g hamp ↦ ?_⟩
  obtain ⟨hg, hfin, -, hmean⟩ := hamp
  set L := foPlus mV k with hLdef
  have hkL : k ≤ L := le_min (by lia) hk
  have hL : L ≤ mV := min_le_right _ _
  have hLk : L ≤ k + 2 := min_le_left _ _
  have hvol := (compare_cube_domain xV mV).2.2.1
  -- a measurable representative of the forcing
  set G : Vec d → Vec d := hg.aemeasurable.mk g with hGdef
  have hGm : Measurable G := hg.aemeasurable.measurable_mk
  have hae : g =ᵐ[volume.restrict (cube xV mV)] G := hg.aemeasurable.ae_eq_mk
  have hcongr : ∀ (c : Vec d) (l : ℤ), cube c l ⊆ cube xV mV →
      fracSeminorm s (cube c l) g = fracSeminorm s (cube c l) G ∧
        foCellSize σ s c l g = foCellSize σ s c l G := fun c l h ↦ by
    have h' := ae_restrict_of_ae_restrict_of_subset h hae
    refine ⟨foShell_fracSeminorm_congr s h', ?_⟩
    have hn : (normalizedL2On (cube c l) fun y ↦ vecNorm (g y)) =
        normalizedL2On (cube c l) fun y ↦ vecNorm (G y) := by
      unfold normalizedL2On volumeAverage
      exact congrArg Real.sqrt (congrArg _ (integral_congr_ae
        (h'.mono fun y hy ↦ by dsimp only; rw [hy])))
    rw [foCellSize, foCellSize, hn, foShell_fracSeminorm_congr s h']
  set Z := (finite_foCentres (d := d) hL).toFinset with hZ
  set Z' := (finite_foCentres (d := d) hkL).toFinset with hZ'
  set W := (finite_foCentres (d := d) hk).toFinset with hW
  set F : (Fin d → ℤ) → ℝ := fun w ↦ foCellSize σ s (xV + latticePt (k - 1) w) k g ^ 2 with hF
  set NZ := (foCentres d L mV).ncard with hNZ
  set NZ' := (foCentres d k L).ncard with hNZ'
  set NW := (foCentres d k mV).ncard with hNW
  have hNZ0 : (0 : ℝ) < NZ := by exact_mod_cast foShell_ncard_pos (d := d) hL
  have hNZ'0 : (0 : ℝ) < NZ' := by exact_mod_cast foShell_ncard_pos (d := d) hkL
  have hNW0 : (0 : ℝ) < NW := by exact_mod_cast foShell_ncard_pos (d := d) hk
  have hθ2 : ∑ w ∈ W, F w ≤ θ ^ 2 * NW := by
    have h := hmean hk
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_foCentres hk)] at h
    have h0 : 0 ≤ (∑ w ∈ W, F w) / NW :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hNW0.le
    have h' := (Real.sqrt_le_iff.1 h).2
    exact (div_le_iff₀ hNW0).1 h'
  -- each cube of scale `k^+`
  have hone : ∀ z ∈ Z, foForcing σ s (xV + latticePt (L - 1) z) L g ^ 2 ≤
      (3 * C) ^ 2 * ((∑ z' ∈ Z', F ((3 : ℤ) ^ (L - k).toNat • z + z')) / NZ') := by
    intro z hz
    set c := xV + latticePt (L - 1) z with hc
    have hcV : cube c L ⊆ cube xV mV :=
      foCentres_cube_subset ((finite_foCentres hL).mem_toFinset.1 hz) xV
    have hcell : ∀ z' : Fin d → ℤ, c + latticePt (k - 1) z' =
        xV + latticePt (k - 1) ((3 : ℤ) ^ (L - k).toNat • z + z') := fun z' ↦ by
      have h3 : (3 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (L - k).toNat = (3 : ℝ) ^ (L - 1) := by
        rw [← zpow_natCast, ← zpow_add₀ (three_ne_zero' ℝ)]
        congr 1
        lia
      funext i
      simp only [hc, latticePt, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      linear_combination -(z i : ℝ) * h3
    have hsubV : ∀ z' ∈ foCentres d k L,
        cube (c + latticePt (k - 1) z') k ⊆ cube xV mV :=
      fun z' hz' ↦ (foCentres_cube_subset hz' c).trans hcV
    set X := (∑ z' ∈ Z', F ((3 : ℤ) ^ (L - k).toNat • z + z')) / NZ' with hX
    have hX0 : 0 ≤ X := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hNZ'0.le
    have hcellfin : ∀ z' ∈ foCentres d k L,
        fracSeminorm s (cube (c + latticePt (k - 1) z') k) G ≠ ∞ := fun z' hz' ↦ by
      have h := hsubV z' hz'
      rw [← (hcongr _ _ h).1]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.div_ne_top hvol (volume_cube_pos _ _).ne')) hfin)
        (foFracSeminorm_subset_le h (volume_cube_pos xV mV).ne' hvol s g)
    have hsum : (∑ᶠ z' ∈ foCentres d k L,
        foCellSize σ s (c + latticePt (k - 1) z') k G ^ 2) / (foCentres d k L).ncard ≤
          Real.sqrt X ^ 2 := by
      rw [Real.sq_sqrt hX0, finsum_mem_eq_finite_toFinset_sum _ (finite_foCentres hkL), hX]
      refine le_of_eq (congrArg (· / (NZ' : ℝ)) (Finset.sum_congr rfl fun z' hz' ↦ ?_))
      rw [← (hcongr _ _ (hsubV z' ((finite_foCentres hkL).mem_toFinset.1 hz'))).2, hcell]
    have hA := H σ hσ c L k hkL G hGm
      ((hg.mono_measure (Measure.restrict_mono hcV le_rfl)).ae_eq
        (ae_restrict_of_ae_restrict_of_subset hcV hae)) hcellfin (Real.sqrt X)
      (Real.sqrt_nonneg _) hsum
    have h1 := hA.2.2.1
    have h2 := (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 hσ.le)
      (normalizedL2On_nonneg _ _))).trans h1
    have hf : foForcing σ s c L g = foForcing σ s c L G := by
      rw [foForcing, foForcing, (hcongr c L hcV).1]
    have hexp : s * max ((L : ℝ) - k) 0 ≤ 1 := by
      have h2' : max ((L : ℝ) - k) 0 ≤ 2 := by
        refine max_le ?_ (by norm_num)
        have : (L : ℝ) ≤ k + 2 := by exact_mod_cast hLk
        linarith only [this]
      have := mul_le_mul hs2 h2' (le_max_right _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith only [this]
    rw [Real.rpow_neg zero_le_three, inv_mul_le_iff₀ (Real.rpow_pos_of_pos three_pos _),
      ← hf] at h2
    have h3 : foForcing σ s c L g ≤ 3 * C * Real.sqrt X := by
      refine h2.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC.le (Real.sqrt_nonneg _))
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_one _)
    have h4 := pow_le_pow_left₀ (foForcing_nonneg hσ.le ..) h3 2
    rwa [mul_pow, Real.sq_sqrt hX0] at h4
  have hcells := foGood_sum_cells_le (d := d) hkL hL (F := F) fun _ ↦ sq_nonneg _
  have hcount : (NW : ℝ) ≤ 3 ^ d * (NZ * NZ') := by
    have h1 := (foGood_ncard_bounds d hk).2
    have h2 := (foGood_ncard_bounds d hL).1
    have h3 := (foGood_ncard_bounds d hkL).1
    have hv : (0 : ℝ) < ((3 : ℝ) ^ k) ^ d := by positivity
    refine le_of_mul_le_mul_right (h1.trans ?_) hv
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left h3 hNZ0.le
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_foCentres hL), div_le_iff₀ hNZ0]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ hNZ'0]
  refine (mul_le_mul_of_nonneg_left (hcells.trans (mul_le_mul_of_nonneg_left
    (hθ2.trans (mul_le_mul_of_nonneg_left hcount (sq_nonneg θ))) (by positivity)))
    (sq_nonneg _)).trans_eq ?_
  ring

/-- **`13:219`, `13:221`**: if `-∇·η∇φ = ∇·g` in `V`, the cubes of `Q̃_{k^+}(V)` have errors at
most `1` and the quadratic mean of `𝖿(Q;g)` over them is at most `A`, then
`B̄_φ ≤ C (𝖾(V;φ) + A)`. -/
theorem foGood_bbar (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xV : Vec d) (mV k : ℤ), k ≤ mV → ∀ η : CoeffField d,
      IsUniformlyElliptic (cube xV mV) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube xV mV), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d, MemVectorL2 (cube xV mV) g →
        fracSeminorm s (cube xV mV) g ≠ ∞ →
      ∀ φ : H1Function (cube xV mV), IsDivFormWeakSolutionOn η (cube xV mV) φ g →
      (∀ z ∈ foCentres d (foPlus mV k) mV,
        foError (s / 8) σ (xV + latticePt (foPlus mV k - 1) z) (foPlus mV k) η ≤ 1) →
      ∀ A : ℝ, 0 ≤ A → (∑ᶠ z ∈ foCentres d (foPlus mV k) mV,
          foForcing σ s (xV + latticePt (foPlus mV k - 1) z) (foPlus mV k) g ^ 2) /
            (foCentres d (foPlus mV k) mV).ncard ≤ A ^ 2 →
        foBbar s xV mV k φ.toFun ≤
          ENNReal.ofReal (C * (foEnergy σ ν (cube xV mV) φ.grad + A)) := by
  obtain ⟨C, hC, H⟩ := foGood_osc_solution d hs hs4
  set K : ℝ := 3 ^ d with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  refine ⟨2 * C * K, by positivity,
    fun xV mV k hk η hη ν hν hsymm σ hσ g hg hfin φ hφ hε A hA0 hA ↦ ?_⟩
  set L := foPlus mV k with hLdef
  have hL : L ≤ mV := min_le_right _ _
  set Z := (finite_foCentres (d := d) hL).toFinset with hZ
  set N := (foCentres d L mV).ncard with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast foShell_ncard_pos (d := d) hL
  set c : (Fin d → ℤ) → Vec d := fun z ↦ xV + latticePt (L - 1) z with hc
  set e : ℝ := foEnergy σ ν (cube xV mV) φ.grad with he
  have he0 : 0 ≤ e := foEnergy_nonneg ..
  -- the energies of the cubes of scale `k^+`
  set f : Vec d → ℝ := fun p ↦ vecNormSq (φ.grad p) with hf
  have hfint : IntegrableOn f (cube xV mV) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (φ.gradMemL2 i).integrable_mul (φ.gradMemL2 i)
  have hesq : ∀ (p : Vec d) (l : ℤ), foEnergy σ ν (cube p l) φ.grad ^ 2 =
      σ⁻¹ * ν * ((((3 : ℝ) ^ l) ^ d)⁻¹ * ∫ q in cube p l, f q) := fun p l ↦ by
    rw [foEnergy, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hν.le,
      normalizedL2On_sq, volumeAverage, (compare_cube_domain p l).2.2.2]
    simp only [vecNorm_sq_eq_vecNormSq, hf, mul_assoc]
  have hI0 : 0 ≤ ∫ q in cube xV mV, f q := integral_nonneg fun _ ↦ vecNormSq_nonneg _
  have hesum : ∑ z ∈ Z, foEnergy σ ν (cube (c z) L) φ.grad ^ 2 ≤ N * (K * e ^ 2) := by
    simp only [hesq]
    rw [← Finset.mul_sum, ← Finset.mul_sum, he, hesq]
    have hov : ∑ z ∈ Z, ∫ q in cube (c z) L, f q ≤ K * ∫ q in cube xV mV, f q :=
      foGood_sum_setIntegral_le hL hfint fun _ ↦ vecNormSq_nonneg _
    have hv : (((3 : ℝ) ^ L) ^ d)⁻¹ ≤ N * (((3 : ℝ) ^ mV) ^ d)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
        mul_comm (((3 : ℝ) ^ L) ^ d)]
      exact (foGood_ncard_bounds d hL).1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hv hov
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ vecNormSq_nonneg _)
      (by positivity)) (mul_nonneg (inv_nonneg.2 hσ.le) hν.le)).trans_eq ?_
    ring
  have hfsum : ∑ z ∈ Z, foForcing σ s (c z) L g ^ 2 ≤ N * A ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_foCentres hL), div_le_iff₀ hN0] at hA
    rw [mul_comm]
    exact hA
  -- the solution bound on each cube
  set a : (Fin d → ℤ) → ℝ := fun z ↦
    C * (foEnergy σ ν (cube (c z) L) φ.grad + foForcing σ s (c z) L g) with ha
  have ha0 : ∀ z, 0 ≤ a z := fun z ↦
    mul_nonneg hC.le (add_nonneg (foEnergy_nonneg ..) (foForcing_nonneg hσ.le ..))
  have hosc : ∀ z ∈ Z, foOsc s (c z) L φ.toFun ≤ ENNReal.ofReal (a z) := fun z hz ↦ by
    have hz' := (finite_foCentres hL).mem_toFinset.1 hz
    exact H xV mV η hη ν hν hsymm σ hσ g hg hfin φ hφ (c z) L (foCentres_cube_subset hz' xV)
      (hε z hz')
  have hasum : ∑ z ∈ Z, a z ^ 2 ≤ N * (2 * C * K * (e + A)) ^ 2 := by
    have h1 : ∀ z ∈ Z, a z ^ 2 ≤ 2 * C ^ 2 * (foEnergy σ ν (cube (c z) L) φ.grad ^ 2 +
        foForcing σ s (c z) L g ^ 2) := fun z _ ↦ by
      rw [ha]
      dsimp only
      rw [mul_pow, mul_comm 2 (C ^ 2), mul_assoc (C ^ 2)]
      exact mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add hesum hfsum) (by positivity)).trans ?_
    have h2 : K * e ^ 2 + A ^ 2 ≤ K * (e + A) ^ 2 := by
      have h3 := le_mul_of_one_le_left (sq_nonneg A) hK1
      have h4 := mul_nonneg (zero_le_one.trans hK1) (mul_nonneg he0 hA0)
      linear_combination h3 + 2 * h4
    have h5 : K * (e + A) ^ 2 ≤ 2 * K ^ 2 * (e + A) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := le_mul_of_one_le_left (zero_le_one.trans hK1) hK1
      linarith only [this, hK1, sq K]
    have h6 := mul_le_mul_of_nonneg_left (h2.trans h5)
      (show (0 : ℝ) ≤ 2 * C ^ 2 * N by positivity)
    linear_combination h6
  -- the quadratic mean
  have hR : 0 ≤ 2 * C * K * (e + A) := mul_nonneg (by positivity) (add_nonneg he0 hA0)
  have hsum : ∑ᶠ z ∈ foCentres d L mV, foOsc s (c z) L φ.toFun ^ 2 ≤
      ENNReal.ofReal ((2 * C * K * (e + A)) ^ 2) * N := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_foCentres hL)]
    refine (Finset.sum_le_sum fun z hz ↦ pow_le_pow_left' (hosc z hz) 2).trans ?_
    simp only [← ENNReal.ofReal_pow (ha0 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm _ (N : ℝ)]
    exact ENNReal.ofReal_le_ofReal hasum
  refine (ENNReal.rpow_le_rpow (ENNReal.div_le_of_le_mul hsum) (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_pow hR, ← ENNReal.rpow_natCast_mul]
  norm_num

end AnomalousScaling.FirstOrder
