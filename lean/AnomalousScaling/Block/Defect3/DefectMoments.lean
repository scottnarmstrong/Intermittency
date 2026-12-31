module

public import AnomalousScaling.Block.Defect3.DefectFields
public import AnomalousScaling.Block.Defect12.Chain
import AnomalousScaling.Block.Defect3.DefectAlgebra
import AnomalousScaling.Block.Defect3.Energy
import AnomalousScaling.Block.Defect3.EnergyMoment
import AnomalousScaling.Block.Defect3.EnergyMeasurable
import AnomalousScaling.Block.Defect3.ForcingMeasurable
import AnomalousScaling.Block.Defect3.Error
import AnomalousScaling.Block.Defect3.ForcingMoment
import AnomalousScaling.Block.Defect3.ForcingFracMoment
import AnomalousScaling.Block.Defect3.SpatialMoment
import AnomalousScaling.Block.Defect12.Setup
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import Homogenization.Sobolev.Foundations.CoerciveH1
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# Step 3 of the cell defect

The two moments of AZ (e.blk.moments) hold for the same affine correction
and fresh potential that satisfy the weak equations for the cell readout.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Block

private theorem blk_step3_smallness {A γ p : ℝ} {g : ℕ}
    (hA : 0 < A) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hp : 1 ≤ p)
    (h : p * γ * (2 + (g : ℝ)) ^ 2 ≤ 1 / (16 * max 1 A)) :
    let β := Real.sqrt (A * p * γ)
    A * p * γ ≤ 1 / 4 ∧ 2 * (β + γ) ≤ 1 ∧ (β + γ) * ((g : ℝ) + 2) ≤ 1 ∧
      64 * p * γ ≤ 1 := by
  intro β
  let T := 2 + (g : ℝ)
  let A' := max 1 A
  have hA' : 1 ≤ A' := le_max_left _ _
  have hAA' : A ≤ A' := le_max_right _ _
  have hT : 2 ≤ T := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hT2 : 4 ≤ T ^ 2 := by nlinarith
  have hp0 : 0 ≤ p := by linarith
  have hA'm : A' * (p * γ * T ^ 2) ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left h (zero_le_one.trans hA')).trans_eq ?_
    dsimp only [A']
    field_simp
  have hmain : p * γ * T ^ 2 ≤ 1 / 16 :=
    (le_mul_of_one_le_left (by positivity) hA').trans hA'm
  have hβ : β * T ≤ 1 / 4 := by
    have hh := mul_le_mul_of_nonneg_right hAA' (show 0 ≤ p * γ * T ^ 2 by positivity)
    have hsq : (β * T) ^ 2 ≤ 1 / 16 := by
      dsimp only [β]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hh, hA'm]
    nlinarith only [hsq, show 0 ≤ β * T by positivity]
  have hγT : γ * T ≤ 1 / 4 := by
    have hγsq : γ ^ 2 ≤ p * γ := by
      nlinarith only [mul_nonneg hγ.le (show 0 ≤ p - γ by linarith)]
    have hsq : (γ * T) ^ 2 ≤ 1 / 16 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hγsq (sq_nonneg _)).trans hmain
    nlinarith only [hsq, show 0 ≤ γ * T by positivity]
  have hβ2 : 2 * β ≤ 1 / 4 :=
    by simpa only [mul_comm (2 : ℝ)] using
      (mul_le_mul_of_nonneg_left hT (Real.sqrt_nonneg (A * p * γ))).trans hβ
  have hγ2 : 2 * γ ≤ 1 / 4 := by
    linarith only [mul_le_mul_of_nonneg_left hT hγ.le, hγT]
  have hp64 : 64 * p * γ ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ p * γ by positivity)
    nlinarith only [hmain, hh]
  have hh : β ^ 2 = A * p * γ := Real.sq_sqrt (by positivity)
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  refine ⟨by nlinarith only [hβ2, hh, hβ0], by linarith only [hβ2, hγ2], ?_, hp64⟩
  rw [add_mul, add_comm (g : ℝ) 2]
  linarith only [hβ, hγT]

private theorem blk_step3_local_energy {d : ℕ} (M : ABKModel d) {x y : Vec d} {m L i : ℤ}
    (hyi : cube y i ⊆ cube x m) (hy : y ∈ cube x m) (him : i ≤ m)
    {β : ℝ} {g : ℕ} (hg : m - L = g) (hiL : L - 1 ≤ i)
    (hβg : β * ((g : ℝ) + 2) ≤ 1) (hβ0 : 0 ≤ β)
    (hσ : (Annealed.sigmaBar M m : ℝ) ≤ 4 * (Annealed.sigmaBar M L : ℝ))
    {u : (ℤ → ShellField d) → H1Function (cube x m)} {Θ : (ℤ → ShellField d) → ℝ}
    (henv : ∀ᵐ ω ∂M.P.toMeasure, ∀ y ∈ cube x m, ∀ i ≤ m,
      foEnergy (Annealed.sigmaBar M m) M.nu (cube y i ∩ cube x m) (u ω).grad ≤
        (3 : ℝ) ^ (β * ((m : ℝ) - i)) * Θ ω) :
    ∀ᵐ ω ∂M.P.toMeasure, foEnergy (Annealed.sigmaBar M L) M.nu (cube y i) (u ω).grad ≤ 6 * |Θ ω| := by
  filter_upwards [henv] with ω hω
  have hi : (m : ℝ) - i ≤ (g : ℝ) + 2 := by
    have hi' : m - i ≤ (g : ℤ) + 2 := by omega
    exact_mod_cast hi'
  have hpow : (3 : ℝ) ^ (β * ((m : ℝ) - i)) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      ((mul_le_mul_of_nonneg_left hi hβ0).trans hβg)
  have hh := hω y hy i him
  rw [Set.inter_eq_left.2 hyi] at hh
  calc
    _ ≤ 2 * foEnergy (Annealed.sigmaBar M m) M.nu (cube y i) (u ω).grad :=
      blk_oscillation_energy_change (Annealed.sigmaBar M L).2 (Annealed.sigmaBar M m).2 hσ
    _ ≤ 2 * ((3 : ℝ) ^ (β * ((m : ℝ) - i)) * Θ ω) := by gcongr
    _ ≤ 2 * ((3 : ℝ) ^ (β * ((m : ℝ) - i)) * |Θ ω|) := by gcongr; exact le_abs_self _
    _ ≤ 2 * (3 * |Θ ω|) := by gcongr
    _ = _ := by ring

private theorem blk_step3_interior_windows {d : ℕ} {x y z : Vec d} {m : ℤ}
    (hyI : y ∈ cube x (m - 2)) (hz : z ∈ cube y (m - 1)) : cube z (m - 1) ⊆ cube x m := by
  intro w hw
  rw [chain_mem_cube] at hw hz hyI ⊢
  intro j
  have h1 : (3 : ℝ) ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    rw [show m - 1 = m - 2 + 1 by ring, zpow_add_one₀ (by norm_num), mul_comm]
  have h2 : (3 : ℝ) ^ m = 9 * 3 ^ (m - 2) := by
    conv_lhs => rw [show m = m - 2 + 2 by ring]
    rw [zpow_add₀ (by norm_num), mul_comm]
    norm_num
  rw [show w j - x j = ((w j - z j) + (z j - y j)) + (y j - x j) by ring]
  refine (abs_add_le ..).trans_lt ?_
  have hpos := zpow_pos (three_pos : (0 : ℝ) < 3) (m - 2)
  linarith only [abs_add_le (w j - z j) (z j - y j), hw j, hz j, hyI j, h1, h2, hpos]

private theorem blk_step3_remainder_measurable {d : ℕ} [NeZero d] (M : ABKModel d)
    (x y : Vec d) (L m i : ℤ) (s : ℝ) (hWV : cube y i ⊆ cube x m)
    (u : (ℤ → ShellField d) → H1Function (cube x m))
    (f : (ℤ → ShellField d) → H10Function (cube x m))
    (hum : StronglyMeasurable (fun ω ↦ (u ω).toScalarL2))
    (hug : StronglyMeasurable (fun ω ↦ (u ω).gradToHilbertVectorL2))
    (hfm : StronglyMeasurable (fun ω ↦ (f ω).toH1Function.toScalarL2))
    (hE₁ : AEStronglyMeasurable (fun ω ↦ homogErrorS (1 / 16) 1 y i
      (coeffField M.nu L ω) (Annealed.sigmaBar M L)) M.P.toMeasure)
    (hE₂ : AEStronglyMeasurable (fun ω ↦ homogErrorS (s / 8) 1 y i
      (coeffField M.nu L ω) (Annealed.sigmaBar M L)) M.P.toMeasure) :
    AEStronglyMeasurable (fun ω ↦ blkDefectR s (Annealed.sigmaBar M L) M.nu y i
      (coeffField M.nu L ω) (u ω).grad
      (partitionForcingBand ω L m x m (u ω).toFun)
      (partitionForcingBand ω L m x m (f ω).toH1Function.toFun)) M.P.toMeasure := by
  have ht := blk_measurable_foEnergy hWV (Annealed.sigmaBar M L) M.nu hug
    (fun ω ↦ (u ω).coeFn_gradToHilbertVectorL2)
  have hf' := (blk_measurable_partition_forcing_norms s x L m hWV hum
    (fun ω ↦ (u ω).coeFn_toScalarL2.symm)).2
  have hg' := (blk_measurable_partition_forcing_norms s x L m hWV hfm
    (fun ω ↦ (f ω).toH1Function.coeFn_toScalarL2.symm)).1
  have hf'' : Measurable (fun ω ↦ foForcing (Annealed.sigmaBar M L) s y i
      (partitionForcingBand ω L m x m (u ω).toFun)) :=
    (hf'.ennreal_toReal.const_mul _).const_mul _
  exact ((hE₁.mul ht.aestronglyMeasurable).add
    ((hE₂.mul (aestronglyMeasurable_const.add hE₂)).mul hf''.aestronglyMeasurable)).add
      (hg'.const_mul _).aestronglyMeasurable

/-- The moment bounds of AZ (e.blk.moments). The estimate
allows the bottom cell (i=L-1) and uses the infrared profile at every
higher scale. -/
theorem blk_exists_defect_step3_of_sqrt_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C K γ₀ : ℝ, 0 < C ∧ 0 < K ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p → p * Real.sqrt γ ≤ 1 →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (x y : Vec d) (L : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      ∀ ξ : Vec d, vecNorm ξ = 1 →
      let m := L + (g : ℤ)
      let V := cube x m
      y ∈ cube x (m - 2) →
      ∃ (ℓ : H1Function V) (f ψ : (ℤ → ShellField d) → H10Function V),
        (∀ z, ℓ.grad z = ξ) ∧
        (∀ ω, IsDivFormWeakSolutionOn (coeffField M.nu m ω) V (ℓ + (f ω).toH1Function) 0) ∧
        (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn
          (fun _ ↦ (Annealed.sigmaBar M L : ℝ) • (1 : Mat d)) V (ψ ω).toH1Function
            (fun z ↦ matVecMul (shellBand ω L m z) ξ)) ∧
        ∀ q : ℝ, 2 ≤ q → q ≤ 16 * p →
          (eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (f ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure +
          eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (ψ ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
          ∀ i : ℤ, L - 1 ≤ i → i ≤ m - 1 →
            eLpNorm (fun ω : ℤ → ShellField d ↦
              blkDefectR s (Annealed.sigmaBar M L) M.nu y i (coeffField M.nu L ω)
                (ℓ + (f ω).toH1Function).grad
                (partitionForcingBand ω L m x m (ℓ + (f ω).toH1Function).toFun)
                (partitionForcingBand ω L m x m (f ω).toH1Function.toFun))
              (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal
                (C * Real.sqrt (q * γ) * (if i < L then 1 else
                  (1 + ((i : ℝ) - L)) * Real.exp (-((i : ℝ) - L) / K) + Real.sqrt γ) +
                  C * (q * γ) * (1 + (g : ℝ)) ^ (5 / 2 : ℝ) * (3 : ℝ) ^ (s * g)) := by
  let s₀ : ℝ := min (1 / 32) (s / 8) / 2
  have hs₀ : 0 < s₀ := div_pos (lt_min (by norm_num) (by positivity)) two_pos
  have hs₀32 : s₀ ≤ 1 / 32 := by
    dsimp only [s₀]
    linarith [min_le_left (1 / 32 : ℝ) (s / 8)]
  have hs₀s : s₀ ≤ s / 8 := by
    dsimp only [s₀]
    linarith [min_le_right (1 / 32 : ℝ) (s / 8)]
  obtain ⟨Cf, δf, hCf, hδf, hδf256, hfam⟩ := blk_exists_defect_fields_of_sqrt_bound d hd cstar hcstar κ hκ J₀
  obtain ⟨Ce, A, δe, hCe, hA, hδe, henv⟩ := blk_exists_energy_majorant_of_one_le d cstar hcstar
  obtain ⟨Ch, Kh, δh, hCh, hKh, hδh, hfull⟩ := blk_exists_full_oscillation_moment d cstar hcstar
  obtain ⟨D, K, Ad, δd, hD, hK, hAd, hδd, hdecay⟩ :=
    blk_exists_error_decay_moment d cstar hcstar s₀ hs₀ hs₀32
  obtain ⟨Db, Ab, δb, hDb, hAb, hδb, hbottom⟩ :=
    blk_exists_bottom_error_moment d cstar hcstar s₀ hs₀ hs₀32
  obtain ⟨CL, δL, hCL, hδL, hL₂⟩ := blk_exists_l2_forcing_majorant d cstar hcstar
  obtain ⟨CR, δR, hCR, hδR, hfrac⟩ := blk_exists_frac_forcing_majorant d cstar hcstar
    (s := s) ⟨hs, hs8.trans (by norm_num)⟩
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨δσ, hδσ, hdiff⟩ := hdiff cstar hcstar
  let X := max Ce (max Kh (max Ad Ab))
  have hX : 0 < X := hCe.trans_le (le_max_left _ _)
  let ε := 1 / (16 * max 1 A)
  obtain ⟨δ, hδ, hδ256, hrange⟩ := blk_exists_range_smallness_of_sqrt_bound d κ hκ J₀ ε X (by dsimp only [ε]; positivity) hX
  let Ae := D * (K + 2) + 6 * Db
  let Be := 6 * Ce + CR * (Ch * Ce) + CL * Cf
  have hAe : 0 < Ae := by dsimp only [Ae]; positivity
  have hBe : 0 < Be := by dsimp only [Be]; positivity
  let AA := Ae * (K + 2)
  let C := Cf + 2 * AA * Be + (4 * AA * (1 + AA) * Be + Be)
  have hAA : 0 < AA := by dsimp only [AA]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCval : Cf ≤ C := by
    dsimp only [C]
    have h : 0 ≤ 2 * AA * Be + (4 * AA * (1 + AA) * Be + Be) := by positivity
    linarith
  have hCenergy : 2 * AA * Be ≤ C := by
    dsimp only [C]
    have h : 0 ≤ 4 * AA * (1 + AA) * Be + Be := by positivity
    linarith
  have hCforce : 4 * AA * (1 + AA) * Be + Be ≤ C := by
    dsimp only [C]
    have h : 0 ≤ Cf + 2 * AA * Be := by positivity
    linarith
  refine ⟨C, K, min δ (min δf (min δe (min δh
    (min (min δd δb) (min (min δL δR) (min δσ (s₀ / 16))))))), hC, hK,
    lt_min hδ (lt_min hδf (lt_min hδe (lt_min hδh (lt_min (lt_min hδd hδb)
      (lt_min (lt_min hδL hδR) (lt_min hδσ.1 (by positivity))))))),
    (min_le_left _ _).trans hδ256, ?_⟩
  intro γ p hγ hγle hp hpsγ M hM hrot x y L g hg hgh ξ hξ m V hyI
  have hγs := hγle
  simp only [le_min_iff] at hγs
  obtain ⟨hγδ, hγf, hγe, hγh, ⟨hγd, hγb⟩, ⟨hγL, hγR⟩, hγσ, hγs⟩ := hγs
  have hγ1 : γ ≤ 1 := hγδ.trans (hδ256.trans (by norm_num))
  obtain ⟨hsmall, h3, horders⟩ := hrange γ p hγ hγδ hpsγ g hgh
  let β := Real.sqrt (A * p * γ)
  obtain ⟨hβsmall, hβ2, hβg, hpγ64⟩ := blk_step3_smallness hA hγ hγ1 hp hsmall
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hghR : (g : ℝ) ≤ (J₀ : ℝ) * (blockLength κ γ : ℝ) := by exact_mod_cast hgh
  have hJ0 := (Nat.cast_nonneg (α := ℝ) g).trans hghR
  have horders' {K' : ℝ} (hK' : 0 < K') (hK'X : K' ≤ X) :
      1024 * (p + (d : ℝ) * J₀ * (blockLength κ γ : ℝ)) ≤ (K' * γ)⁻¹ := by
    norm_num only [show (2 : ℝ) ^ 10 = 1024 by norm_num] at horders
    exact horders.trans (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hK'X hγ.le))
  have horder {K' : ℝ} (hK' : 0 < K') (hK'X : K' ≤ X) : 1024 * p ≤ (K' * γ)⁻¹ := by
    refine le_trans ?_ (horders' hK' hK'X)
    rw [mul_assoc (d : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have hAdX : Ad ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAbX : Ab ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKhX : Kh ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hAd0 : 0 < Ad := zero_lt_one.trans_le hAd
  have hAb0 : 0 < Ab := zero_lt_one.trans_le hAb
  have hAdγ : Ad * γ ≤ 1 / 2 := by
    have hj : (2 : ℝ) ≤ (Ad * γ)⁻¹ := (by linarith : 2 ≤ 1024 * p).trans (horder hAd0 hAdX)
    have hh := (le_inv_comm₀ (by norm_num : 0 < (2 : ℝ)) (by positivity : 0 < Ad * γ)).1 hj
    norm_num at hh
    exact hh
  have hAbγ : Ab * γ ≤ 1 / 2 := by
    have hj : (2 : ℝ) ≤ (Ab * γ)⁻¹ := (by linarith : 2 ≤ 1024 * p).trans (horder hAb0 hAbX)
    have hh := (le_inv_comm₀ (by norm_num : 0 < (2 : ℝ)) (by positivity : 0 < Ab * γ)).1 hj
    norm_num at hh
    exact hh
  have hg' : m - L = (g : ℤ) := by dsimp only [m]; omega
  have hLm : L ≤ m := by omega
  obtain ⟨ℓ, f, ψ, hℓ, hℓg, hfm, hfgm, hf, hψ, hval, hosc⟩ :=
    hfam γ p hγ hγf hp hpsγ M hM hrot x L g hg hgh ξ hξ
  obtain ⟨Θ, hΘm, hΘ, henv⟩ :=
    henv γ p M hM hrot hγ hγe hp hβsmall (horder hCe (le_max_left _ _)) x m
  let u := fun ω ↦ ℓ + (f ω).toH1Function
  have hum : StronglyMeasurable (fun ω ↦ (u ω).toScalarL2) := by
    simp only [u, H1Function.toScalarL2_add]
    exact stronglyMeasurable_const.add hfm
  have henv' : ∀ᵐ ω ∂M.P.toMeasure, ∀ a ∈ V, ∀ j ≤ m,
      foEnergy (Annealed.sigmaBar M m) M.nu (cube a j ∩ V) (u ω).grad ≤
        (3 : ℝ) ^ (β * ((m : ℝ) - j)) * Θ ω :=
    henv.mono fun ω hω ↦ hω ξ hξ ℓ hℓ hℓg (f ω) (hf ω)
  refine ⟨ℓ, f, ψ, hℓg, hf, hψ, ?_⟩
  intro q hq hqp
  constructor
  · refine (hval q hq (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hCval (Real.sqrt_nonneg _)
  intro i hiL him
  have hy : y ∈ V := chainA_cube_subset x (by omega) hyI
  have hcent (z : Vec d) (hz : z ∈ cube y (m - 1)) : cube z (m - 1) ⊆ V :=
    blk_step3_interior_windows hyI hz
  have hyV : cube y (m - 1) ⊆ V :=
    hcent y (chain_mem_cube.2 (fun j ↦ by rw [sub_self, abs_zero]; positivity))
  let W := cube y i
  have hWi : W ⊆ cube y (m - 1) := chainA_cube_subset y him
  have hWV : W ⊆ V := hWi.trans hyV
  have hW := isBox_cube y i
  have hW0 : volume W ≠ 0 := (ENNReal.toReal_pos_iff.1 hW.volume_toReal_pos).1.ne'
  have hWfin : volume W ≠ ∞ := hW.isBounded.measure_lt_top.ne
  let μ := M.P.toMeasure
  have hΘq {r : ℝ} (hr : r ≤ 512 * p) :
      eLpNorm Θ (ENNReal.ofReal r) μ ≤ ENNReal.ofReal Ce :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hr)).trans hΘ
  have hfull' := hfull γ M hM hrot hγ hγh x m u hf hum β Θ henv'
  obtain ⟨F, _, hFae, hF⟩ := hfrac γ M hM hγ hγR L m g hg' h3 x y i hiL (by omega) hWV
    (fun ω ↦ (u ω).toFun) (fun ω ↦ (u ω).memL2) (2 * q) (Ch * Ce) (β + γ)
    (by linarith) (by positivity) (by positivity) hβ2 hβg fun l ↦
      blk_averagedOscillation_moment (μ := μ) x m l hW.measurableSet hWV hW0 hWfin
        hum (fun ω ↦ (u ω).coeFn_toScalarL2.symm) (by linarith) fun z hz ↦
          hfull' z (hWV hz) (hcent z (hWi hz)) l (2 * (2 * q)) (by linarith)
            ((show 2 * (2 * q) ≤ 1024 * p by linarith).trans (horder hKh hKhX)) Ce hCe.le
            (hΘq (by linarith))
  have hFb := hFae.mono fun _ h ↦ h.2
  obtain ⟨G, _, hGb, hG⟩ := hL₂ γ M hM hγ hγL L m g hg' h3 x y i hiL (by omega) hWV
    (fun ω ↦ (f ω).toH1Function.toFun) (fun ω ↦ (f ω).toH1Function.memL2) q Cf hq hCf.le
    fun l hl ↦ blk_averagedOscillation_moment (μ := μ) x m l hW.measurableSet hWV hW0 hWfin
      hfm (fun ω ↦ (f ω).toH1Function.coeFn_toScalarL2.symm) (by linarith) fun z hz ↦
        hosc z (hWV hz) (hcent z (hWi hz)) l hl (2 * q) (by linarith) (by linarith)
  let v : ℝ := if i < L then 1 else
    (1 + ((i : ℝ) - L)) * Real.exp (-((i : ℝ) - L) / K) + Real.sqrt γ
  have hv : 0 ≤ v := by
    dsimp only [v]
    split
    · norm_num
    · have h : (L : ℝ) ≤ i := by exact_mod_cast le_of_not_gt (by assumption : ¬ i < L)
      positivity
  let E a (ω : ℤ → ShellField d) := homogErrorS a 1 y i (coeffField M.nu L ω) (Annealed.sigmaBar M L)
  have hEm (a : ℝ) (ha : a ∈ Set.Icc s₀ (1 / 4)) (r : ℝ) (hr : 2 ≤ r) (hrq : r ≤ 4 * q) :
      eLpNorm (E a) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (Ae * Real.sqrt (r * γ) * v) := by
    by_cases h : i < L
    · have hx : i = L - 1 := by omega
      have hh := hbottom γ M hM hrot hγb (by linarith) hAbγ L a ha y r hr
        ((show r ≤ 1024 * p by linarith).trans (horder hAb0 hAbX))
      dsimp only [E, v]
      rw [ite_eq_left h, mul_one, hx]
      have hAeb : 6 * Db ≤ Ae := by
        dsimp only [Ae]
        exact le_add_of_nonneg_left (mul_nonneg hD.le (by positivity))
      exact hh.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hAeb (Real.sqrt_nonneg _)))
    · let t := (i - L).toNat
      have ht : i = L + (t : ℤ) := by dsimp only [t]; omega
      have htg : t ≤ g := by omega
      have htgR : (t : ℝ) ≤ g := by exact_mod_cast htg
      have hrA : r + 2 * (d : ℝ) * t ≤ (Ad * γ)⁻¹ := by
        refine le_trans ?_ (horders' hAd0 hAdX)
        have h := mul_le_mul_of_nonneg_left (htgR.trans hghR) (Nat.cast_nonneg (α := ℝ) d)
        rw [mul_assoc (d : ℝ)]
        linarith only [h, hrq, hqp, hp, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hJ0]
      have hh := hdecay γ M hM hrot hγd (by linarith) hAdγ L t a ha y r hr hrA
      have htR : (i : ℝ) - L = (t : ℝ) := by
        have he : i - L = (t : ℤ) := by omega
        exact_mod_cast he
      dsimp only [v]
      rw [ite_eq_right h, htR]
      have hh' : eLpNorm (E a) (ENNReal.ofReal r) μ ≤
          ENNReal.ofReal (D * Real.sqrt (r * γ) *
            ((1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) + Real.sqrt γ)) := by
        dsimp only [E]
        rw [ht]
        exact hh
      refine hh'.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      dsimp only [Ae]
      nlinarith only [mul_nonneg hD.le (show 0 ≤ K + 1 by positivity), hDb]
  have hvB : v ≤ K + 2 := by
    dsimp only [v]
    split
    · linarith
    · let t := (i - L).toNat
      have htR : (i : ℝ) - L = (t : ℝ) := by
        have he : i - L = (t : ℤ) := by dsimp only [t]; omega
        exact_mod_cast he
      rw [htR]
      exact blk_error_profile_le hK hγ1 t
  have hEq : (1 / 16 : ℝ) ∈ Set.Icc s₀ (1 / 4) := ⟨hs₀32.trans (by norm_num), by norm_num⟩
  have hHq : s / 8 ∈ Set.Icc s₀ (1 / 4) := ⟨hs₀s, by linarith⟩
  have hE0 a (ha : 0 < a) ω : 0 ≤ E a ω := homogErrorS_nonneg ha ..
  let E₁ := E (1 / 16)
  let E₂ := E (s / 8)
  let T := fun ω ↦ 6 * |Θ ω|
  have hT : eLpNorm T (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal Be := by
    change eLpNorm ((6 : ℝ) • fun ω ↦ |Θ ω|) (ENNReal.ofReal (2 * q)) μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      show (fun ω ↦ |Θ ω|) = (fun ω ↦ ‖Θ ω‖) from
        funext fun ω ↦ (Real.norm_eq_abs _).symm,
      eLpNorm_norm (hf := hΘm.aestronglyMeasurable)]
    refine (mul_le_mul' le_rfl (hΘq (by linarith))).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Be]
    linarith only [show 0 ≤ CR * (Ch * Ce) + CL * Cf by positivity]
  have hσ := ((hdiff γ M hM).2 hγσ L m hLm).2.1
  have hσ4 : (Annealed.sigmaBar M m : ℝ) ≤ 4 * (Annealed.sigmaBar M L : ℝ) := by
    have hh : (3 : ℝ) ^ (γ * ((m : ℝ) - L)) ≤ 2 := by
      have hgR : (m : ℝ) - L = (g : ℝ) := by exact_mod_cast hg'
      rw [hgR]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by linarith) hγ.le)).trans h3
    refine hσ.trans (mul_le_mul_of_nonneg_right ?_ (Annealed.sigmaBar M L).2.le)
    linarith
  let R := fun ω ↦ E₁ ω * T ω + E₂ ω * (1 + E₂ ω) * F ω + G ω
  have hE₁ := hEm (1 / 16) hEq (2 * q) (by linarith) (by linarith)
  have hE₂ := hEm (s / 8) hHq (4 * q) (by linarith) le_rfl
  have hme (Q : (ℤ → ShellField d) → ℝ) {r b : ℝ}
      (h : eLpNorm Q (ENNReal.ofReal r) μ ≤ ENNReal.ofReal b) :
      AEStronglyMeasurable Q μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have hT' := blk_step3_local_energy M hWV hy (by omega : i ≤ m) hg' hiL
    (show β * ((g : ℝ) + 2) ≤ 1 by
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hγ.le) (by positivity)).trans hβg)
    hβ0 hσ4 henv'
  let Z (ω : ℤ → ShellField d) := blkDefectR s (Annealed.sigmaBar M L) M.nu y i
    (coeffField M.nu L ω) (u ω).grad
    (partitionForcingBand ω L m x m (u ω).toFun)
    (partitionForcingBand ω L m x m (f ω).toH1Function.toFun)
  have hdom : ∀ᵐ ω ∂μ, Z ω ≤ R ω := by
    filter_upwards [hT', hFb] with ω ht hf'
    unfold Z blkDefectR
    dsimp only [R, E₁, E₂, E]
    gcongr
    · exact hE0 _ (by norm_num) _
    · exact mul_nonneg (hE0 _ (by positivity) _) (by linarith [hE0 (s / 8) (by positivity) ω])
    · exact hGb ω
  have hug : StronglyMeasurable (fun ω ↦ (u ω).gradToHilbertVectorL2) := by
    simp only [u, H1Function.gradToHilbertVectorL2_add]
    exact stronglyMeasurable_const.add hfgm
  have hZm : AEStronglyMeasurable Z μ :=
    blk_step3_remainder_measurable M x y L m i s hWV u f hum hug hfm (hme E₁ hE₁) (hme E₂ hE₂)
  change eLpNorm Z _ _ ≤ _
  have hZdom : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ R ω := hdom.mono fun ω hω ↦ by
    rw [Real.norm_of_nonneg (blkDefectR_nonneg hs (Annealed.sigmaBar M L).2.le ..)]
    exact hω
  have hA'A : Ae ≤ AA := le_mul_of_one_le_right hAe.le (by linarith)
  have hFC : CR * (Ch * Ce) ≤ Be := by
    dsimp only [Be]
    linarith only [show 0 ≤ 6 * Ce + CL * Cf by positivity]
  have hGC : CL * Cf ≤ Be := by
    dsimp only [Be]
    linarith only [show 0 ≤ 6 * Ce + CR * (Ch * Ce) by positivity]
  let P := (3 : ℝ) ^ (s * (g : ℝ))
  have hP : 1 ≤ P := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by positivity)
  have hEq' : eLpNorm E₁ (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (AA * Real.sqrt (2 * q * γ) * v) :=
    hE₁.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hHq' : eLpNorm E₂ (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (AA * Real.sqrt (4 * q * γ)) :=
    hE₂.trans (ENNReal.ofReal_le_ofReal (by
      calc _ ≤ Ae * Real.sqrt (4 * q * γ) * (K + 2) := by gcongr
           _ = _ := by dsimp only [AA]; ring))
  have hF' : eLpNorm F (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal
      (Be * Real.sqrt ((2 * q + g) * γ) * (1 + (g : ℝ)) ^ (3 / 2 : ℝ) * P) :=
    hF.trans (ENNReal.ofReal_le_ofReal (by dsimp only [P]; gcongr))
  have hG' : eLpNorm G (ENNReal.ofReal q) μ ≤ ENNReal.ofReal
      (Be * q * γ * (1 + (g : ℝ)) ^ (5 / 2 : ℝ)) :=
    hG.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hqγ : 4 * q * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : 4 * q ≤ 64 * p) hγ.le).trans hpγ64
  have hh := blk_defect_moment_of_factors hq hγ.le hAA.le hBe.le hv hP hqγ
    E₁ E₂ T F G Z hEq' hHq' hT hF' hG' hZdom hZm
  exact hh.trans (ENNReal.ofReal_le_ofReal (by dsimp only [v, P]; gcongr))

theorem blk_exists_defect_step3 (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C K γ₀ : ℝ, 0 < C ∧ 0 < K ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (x y : Vec d) (L : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      ∀ ξ : Vec d, vecNorm ξ = 1 →
      let m := L + (g : ℤ)
      let V := cube x m
      y ∈ cube x (m - 2) →
      ∃ (ℓ : H1Function V) (f ψ : (ℤ → ShellField d) → H10Function V),
        (∀ z, ℓ.grad z = ξ) ∧
        (∀ ω, IsDivFormWeakSolutionOn (coeffField M.nu m ω) V (ℓ + (f ω).toH1Function) 0) ∧
        (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn
          (fun _ ↦ (Annealed.sigmaBar M L : ℝ) • (1 : Mat d)) V (ψ ω).toH1Function
            (fun z ↦ matVecMul (shellBand ω L m z) ξ)) ∧
        ∀ q : ℝ, 2 ≤ q → q ≤ 16 * p →
          (eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (f ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure +
          eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (ψ ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
          ∀ i : ℤ, L - 1 ≤ i → i ≤ m - 1 →
            eLpNorm (fun ω : ℤ → ShellField d ↦
              blkDefectR s (Annealed.sigmaBar M L) M.nu y i (coeffField M.nu L ω)
                (ℓ + (f ω).toH1Function).grad
                (partitionForcingBand ω L m x m (ℓ + (f ω).toH1Function).toFun)
                (partitionForcingBand ω L m x m (f ω).toH1Function.toFun))
              (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal
                (C * Real.sqrt (q * γ) * (if i < L then 1 else
                  (1 + ((i : ℝ) - L)) * Real.exp (-((i : ℝ) - L) / K) + Real.sqrt γ) +
                  C * (q * γ) * (1 + (g : ℝ)) ^ (5 / 2 : ℝ) * (3 : ℝ) ^ (s * g)) := by
  obtain ⟨C, K, γ₀, hC, hK, hγ₀, hγ₀max, h⟩ := blk_exists_defect_step3_of_sqrt_bound d hd cstar hcstar κ hκ J₀ hs hs8
  refine ⟨C, K, γ₀, hC, hK, hγ₀, hγ₀max, fun c hc hc1 γ p hr ↦ ?_⟩
  obtain ⟨_, _, _, _, hpsγ, _⟩ := Proof.recurrence_blockLength_range hκ hc hc1 hγ₀max hr
  exact h γ p hr.1 hr.2.1 (one_le_two.trans hr.2.2.1) hpsγ

end AnomalousScaling.Block
