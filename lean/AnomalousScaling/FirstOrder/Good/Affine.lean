module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.Good.Chain
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.FirstOrder.Good.Mean
import AnomalousScaling.FirstOrder.PropAB.Chain
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Model.BlockLinear.AffineSlope
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Consequences of the good event: the solutions with affine data

AZ Lemma `l.fo.good`(b) (`sections/13-first-order.tex:197-201`, proof `13:215-219`) for one field
on one domain `V`: if the errors of the lattice cubes are at most `1` and their sums along chains
at most `S ≤ ε̄`, then `w = F(V,ξ,0;η)` and `w - ℓ_ξ` are bounded by `C |ξ|` and `C |ξ| S`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `M(U;F) ≤ 3^{-t} ‖F‖_{L̲²(U)}` on a cube of scale `t`. -/
private theorem foGood_oscillation_le_l2 (x : Vec d) (t : ℤ) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube x t))) :
    cubeOscillation (cube x t) t F ≤ (3 : ℝ) ^ (-t) * normalizedL2On (cube x t) F := by
  have : IsFiniteMeasure (volume.restrict (cube x t)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x t).ne
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (zpow_nonneg zero_le_three _)
  refine mul_le_mul_of_nonneg_left (foVariance_le ?_ hF) (inv_nonneg.2 ENNReal.toReal_nonneg)
  rw [(compare_cube_domain x t).2.2.2]
  positivity

/-- `∇ℓ(w - ℓ_ξ, U) = ∇ℓ(w,U) - ξ`. -/
private theorem foGood_affineSlope_sub {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict U)) {ξ : Vec d}
    (hℓ : MemLp (fun y ↦ vecDot ξ y) 2 (volume.restrict U))
    (hF : MemLp (fun y ↦ w y - vecDot ξ y) 2 (volume.restrict U)) :
    affineSlope U hU (hF.toLp _) = affineSlope U hU (hw.toLp w) - ξ := by
  have hsplit : hF.toLp _ = (-1 : ℝ) • hℓ.toLp _ + hw.toLp w := by
    refine Lp.ext ?_
    filter_upwards [hF.coeFn_toLp, hℓ.coeFn_toLp, hw.coeFn_toLp,
      Lp.coeFn_add ((-1 : ℝ) • hℓ.toLp _) (hw.toLp w),
      Lp.coeFn_smul (-1 : ℝ) (hℓ.toLp _)] with y h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h5, Pi.smul_apply, h2, h3, smul_eq_mul]
    ring
  have haff : affineSlope U hU (hℓ.toLp _) = ξ := by
    refine ((eq_affineSlope_iff U hU _ ξ).2 ⟨0, ?_⟩).symm
    have h0 : affineDistOn U (hℓ.toLp _) 0 ξ = 0 := by
      have h : ∫ y in U, ((hℓ.toLp _ : Vec d → ℝ) y - affineEval 0 ξ y) ^ 2 = 0 := by
        refine integral_eq_zero_of_ae (hℓ.coeFn_toLp.mono fun y hy ↦ ?_)
        simp [hy, affineEval]
      unfold affineDistOn normalizedL2On volumeAverage
      rw [h, mul_zero, Real.sqrt_zero]
    refine le_antisymm ?_ (affineExcessRaw_le_affineDistOn U _ 0 ξ)
    rw [h0]
    exact le_csInf (affineDistSet_nonempty U _) (by
      rintro _ ⟨q, rfl⟩
      exact affineDistOn_nonneg U _ q.1 q.2)
  rw [hsplit, AnomalousScaling.Model.affineSlope_smul_add, haff, neg_one_smul, neg_add_eq_sub]

/-- **`l.fo.good`(b)** (`13:197-201`) for one field. -/
theorem foGood_affine (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ ∀ (L' : ℤ) (xV : Vec d) (mV : ℤ),
      (∃ w : Fin d → ℤ, xV = latticePt (L' - 2) w) → L' ≤ mV → ∀ η : CoeffField d,
      IsUniformlyElliptic (cube xV mV) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube xV mV), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ →
      (∀ y l, IsFoLatticeCube L' xV mV y l → foError (s / 8) σ y l η ≤ 1) →
      ∀ S : ℝ, S ≤ εbar → (∀ (y : Vec d) (T : Finset ℤ),
        (∀ t ∈ T, IsFoLatticeCube L' xV mV y t) → ∑ t ∈ T, foError (s / 8) σ y t η ≤ S) →
      ∀ k : ℤ, L' < k → k ≤ mV → ∀ (ξ : Vec d) (w : H1Function (cube xV mV)),
      IsDivFormWeakSolutionOn η (cube xV mV) w 0 →
      (∃ z : H10Function (cube xV mV), z.toH1Function.toFun
        =ᵐ[volume.restrict (cube xV mV)] fun y ↦ w.toFun y - vecDot ξ y) →
        ENNReal.ofReal (foEnergy σ ν (cube xV mV) w.grad) + foBbar s xV mV k w.toFun ≤
            ENNReal.ofReal (C * vecNorm ξ) ∧
          cubeOscillation (cube xV mV) mV (fun y ↦ w.toFun y - vecDot ξ y) ≤
            C * vecNorm ξ * S ∧
          (∀ (y : Vec d) (l : ℤ), IsFoInner 4 L' xV mV y l →
            ∀ hw : MemLp w.toFun 2 (volume.restrict (cube y l)),
              cubeOscillation (cube y l) l w.toFun + foEnergy σ ν (cube y l) w.grad ≤
                  C * vecNorm ξ ∧
                cubeOscillation (cube y l) l (fun p ↦ w.toFun p - vecDot ξ p) +
                    vecNorm (affineSlope (cube y l) (AnomalousScaling.TwoLevel.isBox_cube y l).affineDomain
                      (hw.toLp w.toFun) - ξ) ≤ C * vecNorm ξ * S) ∧
          ∀ (y : Vec d) (l : ℤ), IsFoInner 3 L' xV mV y l →
            foB s xV mV k y l w.toFun ≤ ENNReal.ofReal (C * vecNorm ξ) ∧
              foB0 xV mV k y l (fun p ↦ w.toFun p - vecDot ξ p) ≤
                ENNReal.ofReal (C * vecNorm ξ * S) := by
  have hs4 : s ≤ 1 / 4 := by linarith only [hs8]
  have hs8' : 0 < s / 8 := by linarith only [hs]
  obtain ⟨Co, hCo, Ho⟩ := foGood_osc_solution d hs hs4
  obtain ⟨Cb, hCb, Hb⟩ := foGood_bbar d hs hs4
  obtain ⟨Cp, εbar, hCp, hε, hε1, Hp⟩ := foGood_chain d hd hs hs8
  obtain ⟨Cc, hCc, Hc⟩ := fo_propagation_chain d hd hs hs8
  obtain ⟨Cd, hCd, Hd⟩ := fo_propagation_dirichlet d hd hs hs8
  set K : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (5 : ℕ)) with hK
  set Ke : ℝ := (3 : ℝ) ^ ((d : ℝ) / 2 * (3 : ℕ)) with hKe
  have hK0 : 0 < K := Real.rpow_pos_of_pos three_pos _
  have hKe0 : 0 < Ke := Real.rpow_pos_of_pos three_pos _
  -- `A₁` bounds `M(V;w)`, `A₂` the energies and oscillations, `A₃` the differences
  set A₁ : ℝ := 3 * Co with hA₁
  set A₂ : ℝ := 2 * (Cp * (K * A₁)) + 3 * Ke with hA₂
  set A₃ : ℝ := Cc * (K * (3 * Cd) + A₂) with hA₃
  have hA₁0 : 0 < A₁ := by positivity
  have hA₂0 : 0 < A₂ := by positivity
  have hA₃0 : 0 < A₃ := by positivity
  set C : ℝ := (3 + 3 * Cb) + 3 * Cd + A₂ + A₃ + K * (Co * A₂ + A₁) + K * (A₃ + 3 * Cd) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, εbar, hC0, hε, hε1, ?_⟩
  intro L' xV mV hxV hLm η hη ν hν hsymm σ hσ hsmall S hS hchain k hLk hk ξ w hw hbc
  have hξ : 0 ≤ vecNorm ξ := vecNorm_nonneg ξ
  have hVlat : IsFoLatticeCube L' xV mV xV mV := ⟨hLm, le_rfl, hxV, Set.Subset.rfl⟩
  set εV := foError (s / 8) σ xV mV η with hεV
  have hεV0 : 0 ≤ εV := foError_nonneg hs8' ..
  have hεV1 : εV ≤ 1 := hsmall _ _ hVlat
  have hεVS : εV ≤ S := by
    have h := hchain xV {mV} fun t ht ↦ by rwa [Finset.mem_singleton.1 ht]
    rwa [Finset.sum_singleton] at h
  have hS0 : 0 ≤ S := hεV0.trans hεVS
  -- the energy of `V`
  set eV := foEnergy σ ν (cube xV mV) w.grad with heV
  have heV0 : 0 ≤ eV := foEnergy_nonneg ..
  have heV3 : eV ≤ 3 * vecNorm ξ := by
    refine (fo_affine hη hν.le hsymm hσ hs ξ w hw hbc).trans
      (mul_le_mul_of_nonneg_right ?_ hξ)
    linarith only [hεV1]
  have hg0 : MemVectorL2 (cube xV mV) (0 : Vec d → Vec d) := MemLp.zero
  have hfin0 : fracSeminorm s (cube xV mV) (0 : Vec d → Vec d) ≠ ∞ := by
    rw [foGood_fracSeminorm_zero]
    exact ENNReal.zero_ne_top
  have hf0 : ∀ (c : Vec d) (l : ℤ), foForcing σ s c l (0 : Vec d → Vec d) = 0 := fun c l ↦ by
    simp [foForcing, foGood_fracSeminorm_zero]
  have hosc : ∀ (c : Vec d) (l : ℤ), IsFoLatticeCube L' xV mV c l →
      foOsc s c l w.toFun ≤ ENNReal.ofReal (Co * foEnergy σ ν (cube c l) w.grad) :=
    fun c l hc ↦ by
      have h := Ho xV mV η hη ν hν hsymm σ hσ 0 hg0 hfin0 w hw c l hc.2.2.2 (hsmall _ _ hc)
      rwa [hf0, add_zero] at h
  have hoscV : foOsc s xV mV w.toFun ≤ ENNReal.ofReal (A₁ * vecNorm ξ) := by
    refine (hosc _ _ hVlat).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left heV3 hCo.le).trans_eq ?_
    rw [hA₁]
    ring
  have hMV : cubeOscillation (cube xV mV) mV w.toFun ≤ A₁ * vecNorm ξ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA₁0.le hξ)).1 (le_self_add.trans hoscV)
  -- the affine function and the difference
  have hdom := (compare_cube_domain xV mV).1
  have : IsFiniteMeasure (volumeMeasureOn (cube xV mV)) :=
    hdom.isSobolevRegularDomain.2.isFiniteMeasure_restrict_volume
  set ℓ := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ with hℓdef
  have hℓfun : ℓ.toFun = fun y ↦ vecDot ξ y := funext fun y ↦
    H1Function.affineOnIsSobolevRegularDomain_apply hdom.isSobolevRegularDomain ξ y
  have hℓmem : MemLp (fun y ↦ vecDot ξ y) 2 (volume.restrict (cube xV mV)) := hℓfun ▸ ℓ.memL2
  set F : Vec d → ℝ := fun y ↦ w.toFun y - vecDot ξ y with hFdef
  have hFmem : MemLp F 2 (volume.restrict (cube xV mV)) := w.memL2.sub hℓmem
  have hℓsol : ∀ (c : Vec d) (l : ℤ) (h : cube c l ⊆ cube xV mV),
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube c l)
        (ℓ.restrict (compare_cube_domain c l).1.isOpen h) 0 := fun c l _ φ ↦ by
    have hc := (compare_cube_domain c l).1
    have : IsFiniteMeasure (volumeMeasureOn (cube c l)) :=
      hc.isSobolevRegularDomain.2.isFiniteMeasure_restrict_volume
    have hvol : (volume (cube c l)).toReal ≠ 0 := by
      rw [(compare_cube_domain c l).2.2.2]
      positivity
    have h := IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
      hc.isSobolevRegularDomain hvol (matVecMul (σ • (1 : Mat d)) ξ) φ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).trans h
    change vecDot (matVecMul (σ • (1 : Mat d)) (ℓ.grad y)) _ = _
    rw [hℓdef, H1Function.affineOnIsSobolevRegularDomain_grad]
  have hq0 : ∀ (c : Vec d) (l : ℤ), foNegForcing σ c l (0 : Vec d → Vec d) = 0 := fun c l ↦ by
    refine le_antisymm ?_ (foNegForcing_nonneg hσ.le ..)
    refine (foNegForcing_le hσ c l MemLp.zero).trans_eq ?_
    have h : Homogenization.Book.Ch02.vecNorm (0 : Vec d) = 0 := by
      simp [Homogenization.Book.Ch02.vecNorm]
    simp [h, normalizedL2On, volumeAverage]
  have hMF : cubeOscillation (cube xV mV) mV F ≤ 3 * Cd * vecNorm ξ * S := by
    have hτ := Hd xV mV η hη ν hν hsymm σ hσ 0 0 hg0 hfin0 hg0 w ℓ hw (by
        have h := hℓsol xV mV Set.Subset.rfl
        rw [sub_zero]
        exact h) (by
        obtain ⟨z, hz⟩ := hbc
        exact ⟨z, by rw [hℓfun]; exact hz⟩) (s / 8) (Or.inl rfl)
    rw [hf0, hq0, mul_zero, add_zero, add_zero, hℓfun] at hτ
    refine (foGood_oscillation_le_l2 xV mV hFmem).trans (hτ.trans ?_)
    have h := mul_le_mul hεVS heV3 heV0 hS0
    refine (mul_le_mul_of_nonneg_left h hCd.le).trans_eq (by ring)
  -- the four-inner cubes
  have hsubtop : ∀ (r : ℕ), r ≤ 4 → ∀ (y : Vec d) (l : ℤ), IsFoInner r L' xV mV y l →
      cube y (mV - 2) ⊆ cube xV mV := fun r hr y l h ↦
    (h.concentric hr h.2.1 le_rfl).1.2.2.2
  have hfour : ∀ (y : Vec d) (l : ℤ), IsFoInner 4 L' xV mV y l →
      cubeOscillation (cube y l) l w.toFun + foEnergy σ ν (cube y l) w.grad ≤
        A₂ * vecNorm ξ := by
    intro y l hU
    have hUV := hU.1.2.2.2
    have hwU : MemLp w.toFun 2 (volume.restrict (cube y l)) :=
      w.memL2.mono_measure (Measure.restrict_mono hUV le_rfl)
    have htop := hsubtop 4 le_rfl y l hU
    have hamp : ∀ t ∈ Finset.Icc l (mV - 2), HasFoAmplitude σ s 0 y t mV 0 := fun t ht ↦ by
      refine ⟨MemLp.zero, by rw [foGood_fracSeminorm_zero]; exact ENNReal.zero_ne_top, ?_,
        fun h ↦ absurd h (by have := (Finset.mem_Icc.1 ht).2; omega)⟩
      have h : Homogenization.Book.Ch02.vecNorm (0 : Vec d) = 0 := by
        simp [Homogenization.Book.Ch02.vecNorm]
      rw [hf0, mul_zero, add_zero]
      simp [h, normalizedL2On, volumeAverage]
    have h := Hp L' xV mV η hη ν hν hsymm σ hσ hsmall S hS hchain 4 le_rfl y l hU mV hLm
      le_rfl w 0 0 hw hamp hwU
    dsimp only at h
    rw [zero_mul, add_zero] at h
    have hMtop : cubeOscillation (cube y (mV - 2)) (mV - 2) w.toFun ≤ K * (A₁ * vecNorm ξ) :=
      (foGood_oscillation_le htop (by omega) w.memL2).trans
        (mul_le_mul_of_nonneg_left hMV hK0.le)
    have hR := h.1.trans (mul_le_mul_of_nonneg_left hMtop hCp.le)
    have hM : cubeOscillation (cube y l) l w.toFun ≤ Cp * (K * (A₁ * vecNorm ξ)) :=
      (le_add_of_nonneg_right (vecNorm_nonneg _)).trans hR
    have hE : foEnergy σ ν (cube y l) w.grad ≤
        Cp * (K * (A₁ * vecNorm ξ)) + Ke * (3 * vecNorm ξ) := by
      rcases le_or_gt l (mV - 4) with hl | hl
      · refine ((h.2 hl).trans (mul_le_mul_of_nonneg_left hMtop hCp.le)).trans
          (le_add_of_nonneg_right (mul_nonneg hKe0.le (mul_nonneg (by norm_num) hξ)))
      · refine ((foGood_energy_le σ ν hUV (by omega) w.grad_memVectorL2).trans
          (mul_le_mul_of_nonneg_left heV3 hKe0.le)).trans (le_add_of_nonneg_left
          (mul_nonneg hCp.le (mul_nonneg hK0.le (mul_nonneg hA₁0.le hξ))))
    refine (add_le_add hM hE).trans_eq ?_
    rw [hA₂]
    ring
  have hfourF : ∀ (y : Vec d) (l : ℤ), IsFoInner 4 L' xV mV y l →
      ∀ hwU : MemLp w.toFun 2 (volume.restrict (cube y l)),
      cubeOscillation (cube y l) l F +
        vecNorm (affineSlope (cube y l) (AnomalousScaling.TwoLevel.isBox_cube y l).affineDomain
          (hwU.toLp w.toFun) - ξ) ≤ A₃ * vecNorm ξ * S := by
    intro y l hU hwU
    have hUV := hU.1.2.2.2
    have hl := hU.2.1
    have htop := hsubtop 4 le_rfl y l hU
    have hopen := (compare_cube_domain y (mV - 2)).1.isOpen
    have hin : ∀ t, l ≤ t → t ≤ mV - 2 → IsFoInner 4 L' xV mV y t := fun t h1 h2 ↦
      hU.concentric le_rfl h1 h2
    have hsub : ∀ t, l < t → t ≤ mV - 2 → cube y t ⊆ cube xV mV := fun t h1 h2 ↦
      (hin t h1.le h2).1.2.2.2
    have h := Hc y l (mV - 2) hl η (compare_isUniformlyElliptic_mono hη htop) ν hν
      (ae_restrict_of_ae_restrict_of_subset htop hsymm) σ hσ (w.restrict hopen htop)
      (ℓ.restrict hopen htop) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t _ ↦ ⟨MemLp.zero, by rw [foGood_fracSeminorm_zero]; exact ENNReal.zero_ne_top,
        MemLp.zero⟩)
      (fun t ht htt ↦ by
        have htV := hsub t (Finset.mem_Ioc.1 ht).1 htt
        refine ⟨isDivFormWeakSolutionOn_restrict _ _
          (isDivFormWeakSolutionOn_restrict hopen htop hw), ?_⟩
        rw [sub_zero]
        exact hℓsol y t htV)
      (s / 8) (Or.inl rfl)
    simp only [H1Function.restrict, hℓfun] at h
    have hFU : MemLp F 2 (volume.restrict (cube y l)) :=
      hFmem.mono_measure (Measure.restrict_mono hUV le_rfl)
    have h' := h hFU
    rw [foGood_affineSlope_sub _ hwU
      (hℓmem.mono_measure (Measure.restrict_mono hUV le_rfl)) hFU] at h'
    refine h'.trans ?_
    have hMtop : cubeOscillation (cube y (mV - 2)) (mV - 2) F ≤
        K * (3 * Cd * vecNorm ξ * S) :=
      (foGood_oscillation_le htop (by omega) hFmem).trans (mul_le_mul_of_nonneg_left hMF hK0.le)
    have hsum : ∑ t ∈ Finset.Ioc l (mV - 2),
        (foError (s / 8) σ y t η * foEnergy σ ν (cube y t) w.grad +
          foError (s / 8) σ y t η * (1 + foError (s / 8) σ y t η) * foForcing σ s y t 0 +
          foNegForcing σ y t 0) ≤ (A₂ * vecNorm ξ) * S := by
      have h1 : ∀ t ∈ Finset.Ioc l (mV - 2),
          (foError (s / 8) σ y t η * foEnergy σ ν (cube y t) w.grad +
            foError (s / 8) σ y t η * (1 + foError (s / 8) σ y t η) * foForcing σ s y t 0 +
            foNegForcing σ y t 0) ≤ (A₂ * vecNorm ξ) * foError (s / 8) σ y t η := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_Ioc.1 ht
        rw [hf0, hq0, mul_zero, add_zero, add_zero, mul_comm (A₂ * vecNorm ξ)]
        refine mul_le_mul_of_nonneg_left ?_ (foError_nonneg hs8' ..)
        exact (le_add_of_nonneg_left (mul_nonneg (zpow_nonneg zero_le_three _)
          (normalizedL2On_nonneg _ _))).trans (hfour y t (hin t ht1.le ht2))
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (hchain y _ fun t ht ↦ ?_) (mul_nonneg hA₂0.le hξ)
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ioc.1 ht
      exact (hin t ht1.le ht2).1
    refine (mul_le_mul_of_nonneg_left (add_le_add hMtop hsum) hCc.le).trans_eq ?_
    rw [hA₃]
    ring
  have hle : ∀ a : ℝ, a ≤ C → a * vecNorm ξ ≤ C * vecNorm ξ := fun a ha ↦
    mul_le_mul_of_nonneg_right ha hξ
  have hleS : ∀ a : ℝ, a ≤ C → a * vecNorm ξ * S ≤ C * vecNorm ξ * S := fun a ha ↦
    mul_le_mul_of_nonneg_right (hle a ha) hS0
  have h1 : 0 ≤ 3 + 3 * Cb := by positivity
  have h2 : 0 ≤ 3 * Cd := by positivity
  have h3 : 0 ≤ K * (Co * A₂ + A₁) := by positivity
  have h4 : 0 ≤ K * (A₃ + 3 * Cd) := by positivity
  refine ⟨?_, ?_, fun y l hU hwU ↦ ⟨?_, ?_⟩, fun y l hU ↦ ⟨?_, ?_⟩⟩
  · -- `𝖾(V;w) + B̄_w`
    have hL : L' < foPlus mV k := lt_min (by omega) (by omega)
    have hB := Hb xV mV k hk η hη ν hν hsymm σ hσ 0 hg0 hfin0 w hw (fun z hz ↦
      hsmall _ _ (foGood_lattice_foCentres hxV hL (min_le_right _ _) hz)) 0 le_rfl (by
        simp only [hf0]
        simp)
    rw [add_zero] at hB
    refine (add_le_add (ENNReal.ofReal_le_ofReal heV3)
      (hB.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left heV3 hCb.le)))).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hξ)
      (mul_nonneg hCb.le (mul_nonneg (by norm_num) hξ))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (b := (3 + 3 * Cb) * vecNorm ξ) (by ring)
      (hle _ ?_))
    linarith only [hC, h2, h3, h4, hA₂0, hA₃0]
  · exact hMF.trans (hleS _ (by linarith only [hC, h1, h3, h4, hA₂0, hA₃0]))
  · exact (hfour y l hU).trans (hle _ (by linarith only [hC, h1, h2, h3, h4, hA₃0]))
  · exact (hfourF y l hU hwU).trans (hleS _ (by linarith only [hC, h1, h2, h3, h4, hA₂0]))
  · -- `B_w(U)`
    have h := foGood_sup_le (r := 3) le_rfl hxV hU hLk (X := fun c l ↦ foOsc s c l w.toFun)
      (A := ENNReal.ofReal K) (b := ENNReal.ofReal ((Co * A₂ + A₁) * vecNorm ξ))
      (fun c l c' l' hsub hsub' hl' ↦ foGood_osc_le hs.le hsub hl'
        (w.memL2.mono_measure (Measure.restrict_mono hsub' le_rfl)))
      (fun c l hc _ ↦ by
        refine (hosc c l hc.1).trans (ENNReal.ofReal_le_ofReal ?_)
        have h := (le_add_of_nonneg_left (a := foEnergy σ ν (cube c l) w.grad)
          (mul_nonneg (zpow_nonneg zero_le_three (-l)) (normalizedL2On_nonneg (cube c l)
            fun y ↦ w.toFun y - volumeAverage (cube c l) w.toFun))).trans (hfour c l hc)
        refine (mul_le_mul_of_nonneg_left h hCo.le).trans
          ((le_add_of_nonneg_right (mul_nonneg hA₁0.le hξ)).trans_eq (by ring)))
      (fun _ ↦ hoscV.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg hCo.le hA₂0.le)) hξ)))
    refine h.trans ?_
    rw [← ENNReal.ofReal_mul hK0.le, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (hle _ (by linarith only [hC, h1, h2, h4, hA₂0, hA₃0]))
  · -- `B^0_{w - ℓ_ξ}(U)`
    have h := foGood_sup_le (r := 3) le_rfl hxV hU hLk
      (X := fun c l ↦ ENNReal.ofReal (cubeOscillation (cube c l) l F))
      (A := ENNReal.ofReal K) (b := ENNReal.ofReal ((A₃ + 3 * Cd) * vecNorm ξ * S))
      (fun c l c' l' hsub hsub' hl' ↦ by
        rw [← ENNReal.ofReal_mul hK0.le]
        exact ENNReal.ofReal_le_ofReal (foGood_oscillation_le hsub hl'
          (hFmem.mono_measure (Measure.restrict_mono hsub' le_rfl))))
      (fun c l hc _ ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := (le_add_of_nonneg_right (vecNorm_nonneg _)).trans (hfourF c l hc
          (w.memL2.mono_measure (Measure.restrict_mono hc.1.2.2.2 le_rfl)))
        refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hξ) hS0)
        exact le_add_of_nonneg_right h2)
      (fun _ ↦ ENNReal.ofReal_le_ofReal (hMF.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₃0.le) hξ) hS0)))
    refine h.trans ?_
    rw [← ENNReal.ofReal_mul hK0.le, ← mul_assoc, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (hleS _ (by linarith only [hC, h1, h2, h3, hA₂0, hA₃0]))

end AnomalousScaling.FirstOrder
