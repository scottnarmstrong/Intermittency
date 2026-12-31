module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.PropAB.Harmonic
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainA.Cubes
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative

/-!
# Forced problems of one shell: the sharp chain

AZ Lemma `l.fo.propagation`(a) (`sections/13-first-order.tex:115-123`, proof `13:144-152`). A
forced solution `v` is compared with the solution `ψ` of a constant-coefficient problem along
the cubes `x + □_t`, and on a whole cube `V` when `v - ψ ∈ H¹₀(V)`.

The two statements carry an index `τ`: `τ = s/8` gives the errors `ε` of AZ, and `τ = 1/16`,
allowed when the forcings `g` vanish, the errors `ε^♭` (`13:123`).
-/

public section

open MeasureTheory Homogenization InnerProductSpace
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (toEuc exists_harmonicRepresentative_full)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The oscillation and the slope of the affine fit on a cube, by `(e.two.pyth)`. -/
private theorem foProp_pyth (x : Vec d) (l : ℤ) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube x l))) :
    let g := affineSlope (cube x l) (AnomalousScaling.TwoLevel.isBox_cube x l).affineDomain (hF.toLp F)
    affineExcessScaled l (cube x l) F ≤ cubeOscillation (cube x l) l F ∧
      vecNorm g ≤ 14 * cubeOscillation (cube x l) l F ∧
      cubeOscillation (cube x l) l F ≤ affineExcessScaled l (cube x l) F + vecNorm g := by
  intro g
  obtain ⟨c, hc⟩ := (eq_affineSlope_iff (cube x l) (AnomalousScaling.TwoLevel.isBox_cube x l).affineDomain
    (hF.toLp F) g).1 rfl
  have hdist : ∀ (c : ℝ) (g : Vec d),
      affineDistOn (cube x l) (hF.toLp F) c g = affineDistOn (cube x l) F c g := fun c g ↦ by
    unfold affineDistOn normalizedL2On volumeAverage
    exact congrArg Real.sqrt (congrArg _ (integral_congr_ae
      (hF.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])))
  have hex : affineExcessRaw (cube x l) (hF.toLp F) = affineExcessRaw (cube x l) F := by
    unfold affineExcessRaw affineDistSet
    simp only [hdist]
  have hmin : IsAffineMinimizer (cube x l) F c g := (hdist _ _).symm.trans (hc.trans hex)
  obtain ⟨hlo, hup⟩ := AnomalousScaling.TwoLevel.two_pyth (AnomalousScaling.TwoLevel.isBox_cube x l) hF hmin
  have hM : 0 ≤ cubeOscillation (cube x l) l F :=
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hE : 0 ≤ affineExcessScaled l (cube x l) F :=
    mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have hg : vecNorm g ^ 2 = vecNormSq g := vecNorm_sq_eq_vecNormSq g
  have hg0 : 0 ≤ vecNorm g := vecNorm_nonneg g
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_pow_le_pow_left₀ two_ne_zero hM (le_trans ?_ hlo)
    exact le_add_of_nonneg_right (div_nonneg (vecNormSq_nonneg _) (by norm_num))
  · refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) hM) ?_
    nlinarith only [hlo, hg, sq_nonneg (affineExcessScaled l (cube x l) F),
      sq_nonneg (cubeOscillation (cube x l) l F)]
  · refine le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg hE hg0) (hup.trans ?_)
    nlinarith only [hg, mul_nonneg hE hg0, sq_nonneg (vecNorm g)]

/-- **`l.fo.propagation`(a), along the chain** (`13:115-118`): for `v, ψ` with
`-∇·η∇v = ∇·g_t` and `-σΔψ = ∇·(g_t - b_t)` in `U_t = x + □_t`, `t₀ < t ≤ t₁`,
`M(U_{t₀}; v-ψ) + |∇ℓ(v-ψ, U_{t₀})| ≤ C [M(U_{t₁}; v-ψ) + ∑_t (ε_t 𝖾(U_t;v) +`
`ε_t (1+ε_t) 𝖿(U_t;g_t) + 𝗊(U_t;b_t))]`. Here `ε_t` is the error of index `τ`. -/
theorem fo_propagation_chain (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (t₀ t₁ : ℤ), t₀ ≤ t₁ → ∀ η : CoeffField d,
      IsUniformlyElliptic (cube x t₁) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube x t₁), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ (v ψ : H1Function (cube x t₁)) (g b : ℤ → Vec d → Vec d),
      (∀ t ∈ Finset.Ioc t₀ t₁, MemVectorL2 (cube x t) (g t) ∧
        fracSeminorm s (cube x t) (g t) ≠ ∞ ∧ MemVectorL2 (cube x t) (b t)) →
      (∀ t ∈ Finset.Ioc t₀ t₁, ∀ h : t ≤ t₁,
        IsDivFormWeakSolutionOn η (cube x t)
            (v.restrict (compare_cube_domain x t).1.isOpen (compare_cube_mono x h)) (g t) ∧
          IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x t)
            (ψ.restrict (compare_cube_domain x t).1.isOpen (compare_cube_mono x h))
            (g t - b t)) →
      ∀ τ : ℝ, (τ = s / 8 ∨ τ = 1 / 16 ∧ ∀ t ∈ Finset.Ioc t₀ t₁, g t = 0) →
      ∀ hF : MemLp (fun y ↦ v.toFun y - ψ.toFun y) 2 (volume.restrict (cube x t₀)),
        cubeOscillation (cube x t₀) t₀ (fun y ↦ v.toFun y - ψ.toFun y) +
            vecNorm (affineSlope (cube x t₀) (AnomalousScaling.TwoLevel.isBox_cube x t₀).affineDomain
              (hF.toLp _)) ≤
          C * (cubeOscillation (cube x t₁) t₁ (fun y ↦ v.toFun y - ψ.toFun y) +
            ∑ t ∈ Finset.Ioc t₀ t₁,
              (foError τ σ x t η * foEnergy σ ν (cube x t) v.grad +
                foError τ σ x t η * (1 + foError τ σ x t η) * foForcing σ s x t (g t) +
                foNegForcing σ x t (b t))) := by
  obtain ⟨CA, hCA, HA⟩ := AnomalousScaling.TwoLevel.exists_cube_chain_bound_real d
  obtain ⟨Ch, hCh, Hh⟩ := foProp_harmonic_approx d hd hs hs8
  have hCA0 : 0 < CA := zero_lt_one.trans_le hCA
  set C : ℝ := 2 * CA + 28 + 2 * CA * Ch with hC
  have hCCh : 0 < 2 * CA * Ch := by positivity
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro x t₀ t₁ ht η hη ν hν hsymm σ hσ v ψ g b hgb hsol τ hτ hF0
  set F : Vec d → ℝ := fun y ↦ v.toFun y - ψ.toFun y with hFdef
  have hF : MemLp F 2 (volume.restrict (cube x t₁)) := v.memL2.sub ψ.memL2
  have hτ0 : 0 < τ := by
    rcases hτ with h | ⟨h, -⟩ <;> rw [h]
    · exact div_pos hs (by norm_num)
    · norm_num
  set Y : ℤ → ℝ := fun t ↦ foError τ σ x t η * foEnergy σ ν (cube x t) v.grad +
    foError τ σ x t η * (1 + foError τ σ x t η) * foForcing σ s x t (g t) +
    foNegForcing σ x t (b t) with hY
  have hY0 : ∀ t, 0 ≤ Y t := fun t ↦ by
    have hε : 0 ≤ foError τ σ x t η := foError_nonneg hτ0 ..
    exact add_nonneg (add_nonneg (mul_nonneg hε (foEnergy_nonneg ..))
      (mul_nonneg (mul_nonneg hε (by linarith only [hε])) (foForcing_nonneg hσ.le ..)))
      (foNegForcing_nonneg hσ.le ..)
  have hM : ∀ l, 0 ≤ cubeOscillation (cube x l) l F := fun l ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hS : 0 ≤ ∑ t ∈ Finset.Ioc t₀ t₁, Y t := Finset.sum_nonneg fun t _ ↦ hY0 t
  obtain ⟨-, hslope0, hMup⟩ := foProp_pyth x t₀ hF0
  change cubeOscillation (cube x t₀) t₀ F + _ ≤
    C * (cubeOscillation (cube x t₁) t₁ F + ∑ t ∈ Finset.Ioc t₀ t₁, Y t)
  rcases ht.eq_or_lt with rfl | hlt
  · rw [Finset.Ioc_self, Finset.sum_empty, add_zero]
    have h : 15 ≤ C := by linarith only [hC, hCA, hCCh]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (hM t₀))
    linarith only [hslope0]
  refine le_of_forall_pos_le_add fun ρ hρ ↦ ?_
  set n : ℝ := ((Finset.Ioc t₀ t₁).card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set δ : ℝ := ρ / (2 * CA * Ch * (n + 1)) with hδdef
  have hδ : 0 < δ := div_pos hρ (mul_pos hCCh (by linarith only [hn0]))
  -- the harmonic functions of the chain
  have happ : ∀ t, ∃ w : Vec d → ℝ, t ∈ Finset.Ioc t₀ t₁ →
      HarmonicOnNhd (w ∘ toEuc.symm) (toEuc '' cube x t) ∧
      MemLp (fun y ↦ F y - w y) 2 (volume.restrict (cube x t)) ∧
      (3 : ℝ) ^ (-t) * normalizedL2On (cube x t) (fun y ↦ F y - w y) ≤ Ch * (Y t + δ) := by
    intro t
    by_cases htm : t ∈ Finset.Ioc t₀ t₁
    swap
    · exact ⟨0, fun h ↦ (htm h).elim⟩
    have htt : t ≤ t₁ := (Finset.mem_Ioc.1 htm).2
    have hsub := compare_cube_mono x htt
    have hopen := (compare_cube_domain x t).1.isOpen
    obtain ⟨hg, hfin, hb⟩ := hgb t htm
    obtain ⟨hv, hψ⟩ := hsol t htm htt
    obtain ⟨h, hharm, -, hbound⟩ := Hh x t η (compare_isUniformlyElliptic_mono hη hsub) ν hν
      (ae_restrict_of_ae_restrict_of_subset hsub hsymm) σ hσ (g t) (b t) hg hfin hb
      (v.restrict hopen hsub) (ψ.restrict hopen hsub) hv hψ τ
      (hτ.imp_right fun h ↦ ⟨h.1, h.2 t htm⟩) δ hδ
    obtain ⟨w, hw, hwae⟩ := exists_harmonicRepresentative_full hopen hharm
    have hwh : (fun y ↦ F y - w y) =ᵐ[volume.restrict (cube x t)]
        fun y ↦ F y - h.toFun y := by
      filter_upwards [ae_restrict_of_ae hwae, ae_restrict_mem hopen.measurableSet] with y hy hmem
      rw [hy, Set.indicator_of_mem hmem]
    have hmem : MemLp (fun y ↦ F y - h.toFun y) 2 (volume.restrict (cube x t)) :=
      (hF.mono_measure (Measure.restrict_mono hsub le_rfl)).sub h.memL2
    have hnorm : normalizedL2On (cube x t) (fun y ↦ F y - w y) =
        normalizedL2On (cube x t) (fun y ↦ F y - h.toFun y) := by
      unfold normalizedL2On volumeAverage
      exact congrArg Real.sqrt (congrArg _ (integral_congr_ae
        (hwh.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])))
    refine ⟨w, fun _ ↦ ⟨hw, hmem.ae_eq hwh.symm, ?_⟩⟩
    rw [hnorm]
    exact hbound
  choose w hw using happ
  have hchain := HA x t₀ t₁ hlt F hF w (fun t htm ↦ (hw t htm).1) (fun t htm ↦ (hw t htm).2.1)
  have hdist : ∑ t ∈ Finset.Ioc t₀ t₁,
        (3 : ℝ) ^ (-t) * normalizedL2On (cube x t) (fun y ↦ F y - w t y) ≤
      Ch * (∑ t ∈ Finset.Ioc t₀ t₁, Y t + n * δ) := by
    refine (Finset.sum_le_sum fun t htm ↦ (hw t htm).2.2).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hE1, hslope1, -⟩ := foProp_pyth x t₁ hF
  set ξ₀ := affineSlope (cube x t₀) (AnomalousScaling.TwoLevel.isBox_cube x t₀).affineDomain (hF0.toLp F)
    with hξ₀
  set ξ₁ := affineSlope (cube x t₁) (AnomalousScaling.TwoLevel.isBox_cube x t₁).affineDomain (hF.toLp F)
    with hξ₁
  have htri : vecNorm ξ₀ ≤ vecNorm (ξ₀ - ξ₁) + vecNorm ξ₁ :=
    norm_le_norm_sub_add (WithLp.toLp 2 ξ₀ : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 ξ₁)
  have hE0 : affineExcessScaled t₀ (cube x t₀) F ≤
      ∑ l ∈ Finset.Icc t₀ t₁, affineExcessScaled l (cube x l) F :=
    Finset.single_le_sum (f := fun l ↦ affineExcessScaled l (cube x l) F)
      (fun l _ ↦ mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _))
      (Finset.mem_Icc.2 ⟨le_rfl, hlt.le⟩)
  have hsum0 : 0 ≤ ∑ l ∈ Finset.Icc t₀ t₁, affineExcessScaled l (cube x l) F :=
    Finset.sum_nonneg fun l _ ↦
      mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have hmain := hchain.trans
    (mul_le_mul_of_nonneg_left (add_le_add hE1 hdist) hCA0.le)
  have hdiff : 0 ≤ vecNorm (ξ₀ - ξ₁) := vecNorm_nonneg _
  have hstep : cubeOscillation (cube x t₀) t₀ F + vecNorm ξ₀ ≤
      2 * (CA * (cubeOscillation (cube x t₁) t₁ F +
        Ch * (∑ t ∈ Finset.Ioc t₀ t₁, Y t + n * δ))) +
        28 * cubeOscillation (cube x t₁) t₁ F := by
    linarith only [hMup, htri, hE0, hmain, hslope1, hsum0, hdiff]
  have hρ' : 2 * CA * Ch * (n * δ) ≤ ρ := by
    have h : 2 * CA * Ch * ((n + 1) * δ) = ρ := by
      rw [← mul_assoc, hδdef, mul_div_cancel₀]
      exact (mul_pos hCCh (by linarith only [hn0])).ne'
    refine le_of_le_of_eq ?_ h
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only) hδ.le) hCCh.le
  refine hstep.trans ?_
  have h1 := mul_nonneg hCCh.le (hM t₁)
  have h2 := mul_nonneg (show 0 ≤ 2 * CA + 28 by linarith only [hCA0]) hS
  rw [hC]
  linarith only [hρ', h1, h2]

/-- **`l.fo.propagation`(a), on the whole cube** (`13:119-122`): if `v - ψ ∈ H¹₀(V)` and the two
equations hold in `V`, then `3^{-m_V} ‖v-ψ‖_{L̲²(V)} ≤`
`C [ε 𝖾(V;v) + ε (1+ε) 𝖿(V;g) + 𝗊(V;b)]`, with `ε = ε(V;η)` of index `τ`. -/
theorem fo_propagation_dirichlet (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xV : Vec d) (mV : ℤ) (η : CoeffField d),
      IsUniformlyElliptic (cube xV mV) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube xV mV), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g b : Vec d → Vec d, MemVectorL2 (cube xV mV) g →
        fracSeminorm s (cube xV mV) g ≠ ∞ → MemVectorL2 (cube xV mV) b →
      ∀ v ψ : H1Function (cube xV mV), IsDivFormWeakSolutionOn η (cube xV mV) v g →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube xV mV) ψ (g - b) →
        (∃ w : H10Function (cube xV mV), w.toH1Function.toFun
          =ᵐ[volume.restrict (cube xV mV)] fun y ↦ v.toFun y - ψ.toFun y) →
      ∀ τ : ℝ, (τ = s / 8 ∨ τ = 1 / 16 ∧ g = 0) →
        (3 : ℝ) ^ (-mV) * normalizedL2On (cube xV mV) (fun y ↦ v.toFun y - ψ.toFun y) ≤
          C * (foError τ σ xV mV η * foEnergy σ ν (cube xV mV) v.grad +
            foError τ σ xV mV η * (1 + foError τ σ xV mV η) * foForcing σ s xV mV g +
            foNegForcing σ xV mV b) := by
  obtain ⟨C, hC, H⟩ := foProp_harmonic_approx d hd hs hs8
  refine ⟨C, hC, ?_⟩
  intro xV mV η hη ν hν hsymm σ hσ g b hg hfin hb v ψ hv hψ htrace τ hτ
  refine le_of_forall_pos_le_add fun ρ hρ ↦ ?_
  obtain ⟨h, -, hzero, hbound⟩ := H xV mV η hη ν hν hsymm σ hσ g b hg hfin hb v ψ hv hψ τ hτ
    (ρ / C) (div_pos hρ hC)
  rw [hzero htrace] at hbound
  simp only [H1Function.zero_toFun, Pi.zero_apply, sub_zero] at hbound
  rwa [mul_add, mul_div_cancel₀ _ hC.ne'] at hbound

end AnomalousScaling.FirstOrder
