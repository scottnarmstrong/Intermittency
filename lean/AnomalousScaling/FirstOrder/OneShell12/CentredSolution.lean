module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.TwoLevel.Defs.Partition
public import Algsuperdiff.Section4.Support.Dirichlet
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.FirstOrder.Good.Good
import AnomalousScaling.FirstOrder.OneShell12.Centred
import AnomalousScaling.FirstOrder.OneShell12.SolutionFamily
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison

/-! # The centring estimate for the two choices of the function

AZ `(e.fo.centred)` (`sections/13-first-order.tex:289-310`): for `w₀ = ℓ_{ξ₀}`, surely, and for
`w₀ = F(V,ξ₀,0;η₀)` on the good event of `η₀`,
`‖1_E 𝗊(U;𝔊_K(w₀))‖_{16|G} ≤ C √γ |ξ₀| (1+(t-k)_+)^{1/2} 3^{-(t-k)_+/4}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open Algsuperdiff.Section4.Support
  (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_le_of_sq_le)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The oscillation `M(Q;ℓ_ξ)` of a linear function is at most `d |ξ|`. -/
private theorem oneShell_cubeOscillation_linear_le [NeZero d] (c ξ : Vec d) (l : ℤ) :
    cubeOscillation (cube c l) l (fun x ↦ vecDot ξ x) ≤ d * vecNorm ξ := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hfin : volume (cube c l) ≠ ∞ := (compare_cube_domain c l).2.2.1
  have : IsFiniteMeasure (volume.restrict (cube c l)) := isFiniteMeasure_restrict.2 hfin
  have hmeas : MeasurableSet (cube c l) := (compare_cube_domain c l).1.isOpen.measurableSet
  have hcont : Continuous fun x : Vec d ↦ vecDot ξ x := by
    unfold vecDot
    fun_prop
  set B : ℝ := d * vecNorm ξ * (3 : ℝ) ^ l with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (vecNorm_nonneg _)) h3.le
  have hpt : ∀ x ∈ cube c l, |vecDot ξ x - vecDot ξ c| ≤ B := fun x hx ↦ by
    have hx' := (mem_cube_iff_norm_sub_lt.1 hx).le
    have hξ : ‖ξ‖ ≤ vecNorm ξ :=
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.norm_le_vecNorm ξ
    have h : ∀ i : Fin d, |ξ i * x i - ξ i * c i| ≤ vecNorm ξ * (3 : ℝ) ^ l := fun i ↦ by
      rw [← mul_sub, abs_mul]
      refine mul_le_mul ((norm_le_pi_norm ξ i).trans hξ) ?_ (abs_nonneg _) (vecNorm_nonneg _)
      exact ((norm_le_pi_norm (x - c) i).trans hx').trans (by linarith only [h3])
    unfold vecDot
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB, mul_assoc]
  have hint : ∀ f : Vec d → ℝ, Continuous f → (∀ x ∈ cube c l, |f x| ≤ B + |vecDot ξ c|) →
      IntegrableOn f (cube c l) volume := fun f hf hb ↦ by
    refine Integrable.of_bound hf.aestronglyMeasurable (B + |vecDot ξ c|) ?_
    exact (ae_restrict_iff' hmeas).2 (ae_of_all _ hb)
  have hbd : ∀ x ∈ cube c l, |vecDot ξ x| ≤ B + |vecDot ξ c| := fun x hx ↦ by
    have h := abs_sub_abs_le_abs_sub (vecDot ξ x) (vecDot ξ c)
    linarith only [h, hpt x hx]
  have hf : IntegrableOn (fun x ↦ vecDot ξ x) (cube c l) volume := hint _ hcont hbd
  have hf2 : IntegrableOn (fun x ↦ vecDot ξ x ^ 2) (cube c l) volume := by
    refine Integrable.of_bound (hcont.pow 2).aestronglyMeasurable ((B + |vecDot ξ c|) ^ 2) ?_
    refine (ae_restrict_iff' hmeas).2 (ae_of_all _ fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2
  have hdev : normalizedL2On (cube c l) (fun x ↦ vecDot ξ x - vecDot ξ c) ≤ B := by
    refine normalizedL2On_le_of_sq_le hB0 ?_
    have hle : ∫ x in cube c l, (vecDot ξ x - vecDot ξ c) ^ 2
        ≤ ∫ _ in cube c l, B ^ 2 := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _) ?_
      refine (ae_restrict_iff' hmeas).2 (ae_of_all _ fun x hx ↦ ?_)
      have h := pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
      rwa [sq_abs] at h
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at hle
    unfold volumeAverage
    refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ENNReal.toReal_nonneg)).trans_eq ?_
    rw [inv_mul_cancel_left₀]
    exact (ENNReal.toReal_pos (volume_cube_pos c l).ne' hfin).ne'
  have hmin := Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_sub_average_le_sub_const
    (volume_cube_pos c l) hfin hf hf2 (vecDot ξ c)
  unfold cubeOscillation
  refine (mul_le_mul_of_nonneg_left (hmin.trans hdev) (zpow_nonneg zero_le_three _)).trans_eq ?_
  rw [hB, zpow_neg]
  field_simp

/-- **AZ `(e.fo.centred)`, 13:293-297**, for `w₀ = ℓ_{ξ₀}`: the event is arbitrary, and `U` is any
cube of `V`. -/
theorem exists_foCondNorm_negForcing_linear_le (d : ℕ) [NeZero d] {cstar κ : ℝ}
    (hc : 0 < cstar) (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (Nstar : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ {Ω : Type*} {G mΩ : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ], G ≤ mΩ →
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ →
      ∀ (L' k : ℤ), |k - L'| ≤ Nstar * h → ∀ {K : Ω → ShellField d}, Measurable[mΩ] K →
        @Indep Ω G (MeasurableSpace.comap K inferInstance) mΩ μ →
        @Measure.map Ω (ShellField d) mΩ _ K μ =
          M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) →
      ∀ (xV : Vec d) (mV : ℤ), k ≤ mV → ∀ (y : Vec d) (t : ℤ), cube y t ⊆ cube xV mV →
      ∀ ξ : Ω → Vec d, Measurable[G] ξ → ∀ E : Set Ω,
        @foCondNorm Ω mΩ G μ 16 (E.indicator fun ω ↦ ENNReal.ofReal
            (foNegForcing (sigmaBar M L') y t
              (partitionForcing (K ω) k xV mV fun x ↦ vecDot (ξ ω) x))) ≤ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (C * √γ * vecNorm (ξ ω) *
            √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)) := by
  obtain ⟨Cc, hCc, Hc⟩ := exists_foCondNorm_negForcing_le d (s := 1 / 2) (by norm_num) le_rfl
  obtain ⟨Ci, γ₀, hCi, hγ₀, Hi⟩ := fo_input d hc hκ hκ1 Nstar
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  refine ⟨Cc * Ci * d, γ₀, mul_pos (mul_pos hCc hCi) hd0, hγ₀, ?_⟩
  intro Ω G mΩ μ _ hG M γ hM hγ h hh L' k hkL K hK hind hlaw xV mV hk y t hU ξ hξ E
  obtain rfl : M.gamma = γ := hM.1
  have hin := (Hi M hM.2.1 hγ h hh L' k hkL).1
  have hσ : 0 < sigmaBar M L' := (Annealed.sigmaBar M L').2
  have hdom := (compare_cube_domain xV mV).1
  have : IsFiniteMeasure (volumeMeasureOn (cube xV mV)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain xV mV).2.2.1
  set φ : Ω → H1Function (cube xV mV) := fun ω ↦
    H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain (ξ ω) with hφ
  have hφfun : ∀ ω, (φ ω).toFun = fun x ↦ vecDot (ξ ω) x := fun ω ↦ by
    funext x
    exact H1Function.affineOnIsSobolevRegularDomain_apply hdom.isSobolevRegularDomain (ξ ω) x
  have hΦ : Measurable[G.prod inferInstance] fun p : Ω × Vec d ↦ vecDot (ξ p.1) p.2 := by
    let _ : MeasurableSpace Ω := G
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp (hξ.comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd)
  have ha : Measurable[G] fun ω ↦ (d : ℝ) * vecNorm (ξ ω) :=
    (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.measurable.comp
      hξ).const_mul _
  have H := Hc hG M M.gamma cstar hM k hK hind hlaw (sigmaBar M L') hσ xV mV hk y t hU φ
    (fun p ↦ vecDot (ξ p.1) p.2) hΦ (fun ω ↦ by rw [hφfun ω])
    (fun ω ↦ d * vecNorm (ξ ω)) ha (fun ω ↦ mul_nonneg hd0.le (vecNorm_nonneg _)) E
    (Or.inl fun ω _ ↦ by
      refine iSup₂_le fun q _ ↦ ENNReal.ofReal_le_ofReal ?_
      rw [hφfun ω]
      exact oneShell_cubeOscillation_linear_le _ _ _)
  simp only [hφfun] at H
  filter_upwards [H] with ω hω
  refine hω.trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    (Real.rpow_nonneg zero_le_three _)
  have h0 : 0 ≤ Cc * d * vecNorm (ξ ω) :=
    mul_nonneg (mul_nonneg hCc.le hd0.le) (vecNorm_nonneg _)
  calc Cc * (sigmaBar M L')⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) * (d * vecNorm (ξ ω))
      = Cc * d * vecNorm (ξ ω) * ((sigmaBar M L')⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ))) := by ring
    _ ≤ Cc * d * vecNorm (ξ ω) * (Ci * √M.gamma) := mul_le_mul_of_nonneg_left hin h0
    _ = Cc * Ci * d * √M.gamma * vecNorm (ξ ω) := by ring

/-- **AZ `(e.fo.centred)`, 13:289-310**, for `w₀ = F(V,ξ₀,0;η₀)`: `η₀` is a field known to `G`,
`E` is any part of its good event, and `U` is `V` or a `1`-inner cube of `V`. The solutions are
any `w ω` with the equation and the boundary values of `F(V,ξ₀ ω,0;η₀ ω)`. -/
theorem exists_foCondNorm_negForcing_solution_le (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar κ : ℝ} (hc : 0 < cstar) (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j)
    (hN : j + 1 ≤ Nstar) {s : ℝ} (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar γ₀ : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ 0 < γ₀ ∧
      ∀ {Ω : Type*} {G mΩ : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ], G ≤ mΩ →
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ → ∀ L' m : ℤ, m - L' = (j + 1) * h →
      ∀ (xV : Vec d) (mV : ℤ), (∃ z : Fin d → ℤ, xV = latticePt (L' - 2) z) → mV ≤ m →
      ∀ k : ℤ, L' < k → k ≤ mV → ∀ {K : Ω → ShellField d}, Measurable[mΩ] K →
        @Indep Ω G (MeasurableSpace.comap K inferInstance) mΩ μ →
        @Measure.map Ω (ShellField d) mΩ _ K μ =
          M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) →
      ∀ ν : ℝ, 0 < ν → ∀ η : Ω → CoeffField d,
        (∀ i i', Measurable[MeasurableSpace.prod inferInstance G]
          fun p : Vec d × Ω ↦ η p.2 p.1 i i') →
        (∀ ω, IsUniformlyElliptic (cube xV mV) (η ω)) →
        (∀ ω, ∀ᵐ x ∂volume.restrict (cube xV mV), symmPart (η ω x) = ν • (1 : Mat d)) →
      ∀ ξ : Ω → Vec d, Measurable[G] ξ → ∀ w : Ω → H1Function (cube xV mV),
        (∀ ω, IsDivFormWeakSolutionOn (η ω) (cube xV mV) (w ω) 0) →
        (∀ ω, ∃ z : H10Function (cube xV mV), z.toH1Function.toFun
          =ᵐ[volume.restrict (cube xV mV)] fun x ↦ (w ω).toFun x - vecDot (ξ ω) x) →
      ∀ E : Set Ω, (∀ ω ∈ E, IsFoGood s (sigmaBar M L') L' (εbar / (2 * j * h))
          (fun _ : Unit ↦ xV) (fun _ ↦ mV) (fun _ ↦ η ω)) →
      ∀ (y : Vec d) (t : ℤ), (y = xV ∧ t = mV) ∨ IsFoInner 1 L' xV mV y t →
        @foCondNorm Ω mΩ G μ 16 (E.indicator fun ω ↦ ENNReal.ofReal
            (foNegForcing (sigmaBar M L') y t
              (partitionForcing (K ω) k xV mV (w ω).toFun))) ≤ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (C * √γ * vecNorm (ξ ω) *
            √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)) := by
  have hNstar : (3 : ℝ) ≤ Nstar := by exact_mod_cast (show 3 ≤ Nstar by omega)
  have hs2 : s ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left
      (show (2 : ℝ) ≤ 128 * Nstar by linarith only [hNstar]) hs.le
    linarith only [h, hsN]
  obtain ⟨Cc, hCc, Hc⟩ := exists_foCondNorm_negForcing_le d hs hs2
  obtain ⟨Cg, εbar, hCg, hε, hε1, Hg⟩ := fo_good.{0} d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Ci, γ₀, hCi, hγ₀, Hi⟩ := fo_input d hc hκ hκ1 Nstar
  refine ⟨Cc * Ci * Cg, εbar, min γ₀ (1 / 256), mul_pos (mul_pos hCc hCi) hCg, hε, hε1,
    lt_min hγ₀ (by norm_num), ?_⟩
  intro Ω G mΩ μ _ hG M γ hM hγ h hh L' m hm xV mV hx hmV k hk1 hk K hK hind hlaw ν hν η hηm
    hηe hηs ξ hξ w hw hbc E hE y t hyt
  obtain rfl : M.gamma = γ := hM.1
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hkL : |k - L'| ≤ Nstar * h := by
    rw [abs_of_pos (sub_pos.2 hk1)]
    have h1 : ((j : ℤ) + 1) * h ≤ Nstar * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Int.natCast_nonneg _)
    omega
  have hin := (Hi M hM.2.1 (hγ.trans (min_le_left _ _)) h hh L' k hkL).1
  have hσ : 0 < sigmaBar M L' := (Annealed.sigmaBar M L').2
  have hU : cube y t ⊆ cube xV mV := by
    rcases hyt with ⟨rfl, rfl⟩ | h
    · exact subset_rfl
    · exact h.1.2.2.2
  obtain ⟨Φ, hΦ, hae⟩ := @oneShell_exists_measurable_solution d _ Ω G (cube xV mV)
    (compare_cube_domain xV mV).1 (cube_isDomain xV mV) η hηm hηe ξ hξ w hw hbc
  have ha : Measurable[G] fun ω ↦ Cg * vecNorm (ξ ω) :=
    (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.measurable.comp
      hξ).const_mul _
  have hgood : ∀ ω ∈ E, ∀ k : ℤ, L' < k → k ≤ mV → _ := fun ω hω ↦
    (Hg M.gamma hγ0 (hγ.trans (min_le_right _ _)) h hh (sigmaBar M L') ν hσ hν L' m hm
      (fun _ : Unit ↦ xV) (fun _ ↦ mV) (fun _ ↦ η ω) (fun _ ↦ hx)
      (fun _ ↦ ⟨hk1.le.trans hk, hmV⟩) (fun _ ↦ hηe ω) (fun _ ↦ hηs ω) (hE ω hω) ()).2
  have hosc : (∀ ω ∈ E, foB0 xV mV k y t (w ω).toFun ≤ ENNReal.ofReal (Cg * vecNorm (ξ ω))) ∨
      (y = xV ∧ t = mV ∧
        ∀ ω ∈ E, foBbar s xV mV k (w ω).toFun ≤ ENNReal.ofReal (Cg * vecNorm (ξ ω))) := by
    rcases hyt with ⟨hy, ht⟩ | hin1
    · refine Or.inr ⟨hy, ht, fun ω hω ↦ ?_⟩
      exact le_add_self.trans
        (((hgood ω hω k hk1 hk).1 (ξ ω) (w ω) (hw ω) (hbc ω)).1)
    · refine Or.inl fun ω hω ↦ (foB0_le_foB s _ _ _ _ _ _).trans ?_
      have hin3 : IsFoInner 3 L' xV mV y t :=
        ⟨hin1.1, hin1.2.1, hin1.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num)
          (zpow_nonneg zero_le_three _))⟩
      exact (((hgood ω hω k hk1 hk).1 (ξ ω) (w ω) (hw ω) (hbc ω)).2.2.2 y t hin3).1
  have H := Hc hG M M.gamma cstar hM k hK hind hlaw (sigmaBar M L') hσ xV mV hk y t hU w Φ hΦ
    hae (fun ω ↦ Cg * vecNorm (ξ ω)) ha (fun ω ↦ mul_nonneg hCg.le (vecNorm_nonneg _)) E hosc
  filter_upwards [H] with ω hω
  refine hω.trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    (Real.rpow_nonneg zero_le_three _)
  have h0 : 0 ≤ Cc * Cg * vecNorm (ξ ω) :=
    mul_nonneg (mul_nonneg hCc.le hCg.le) (vecNorm_nonneg _)
  calc Cc * (sigmaBar M L')⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) * (Cg * vecNorm (ξ ω))
      = Cc * Cg * vecNorm (ξ ω) * ((sigmaBar M L')⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ))) := by ring
    _ ≤ Cc * Cg * vecNorm (ξ ω) * (Ci * √M.gamma) := mul_le_mul_of_nonneg_left hin h0
    _ = Cc * Ci * Cg * √M.gamma * vecNorm (ξ ω) := by ring

end AnomalousScaling.FirstOrder
