module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Root.Defs.Shell
public import Algsuperdiff.Section3.Cutoff.Control
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.FirstOrder.Good.Good
import AnomalousScaling.FirstOrder.OneShell3.Data
import AnomalousScaling.FirstOrder.OneShell3.Differences
import AnomalousScaling.FirstOrder.OneShell3.Tools
import AnomalousScaling.FirstOrder.OneShell4.Band
import AnomalousScaling.FirstOrder.OneShell4.GoodEvent
import AnomalousScaling.FirstOrder.OneShell4.GoodOscillation
import AnomalousScaling.FirstOrder.OneShell4.GoodResponse
import AnomalousScaling.FirstOrder.OneShell4.InnerForcing
import AnomalousScaling.FirstOrder.OneShell4.Readout
import AnomalousScaling.FirstOrder.OneShell4.SplitForcing
import AnomalousScaling.FirstOrder.OneShellA.Family
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.SolutionScaling
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport

/-!
# Deterministic estimate for an intermediate shell

Combine the propagation estimates above and below the child scale with the
forcing bounds on the good event, as in Step 4 of AZ Proposition p.oneshell(b).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open Algsuperdiff.Section5.Support (isDivFormWeakSolutionOn_congr_ae)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

private theorem band_geom_sum (S : Finset ℤ) (L : ℤ) (hS : ∀ t ∈ S, t ≤ L) :
    ∑ t ∈ S, (3 : ℝ) ^ (t - L) ≤ 2 := by
  classical
  let n (t : ℤ) := (L - t).toNat
  have hn t (ht : t ∈ S) : (n t : ℤ) = L - t := Int.toNat_of_nonneg (sub_nonneg.2 (hS t ht))
  calc
    _ = ∑ t ∈ S, ((3 : ℝ)⁻¹) ^ n t := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, hn t ht, neg_sub]
    _ = ∑ a ∈ S.image n, ((3 : ℝ)⁻¹) ^ a := by
      rw [Finset.sum_image (fun x hx y hy he ↦ by
        have h := congrArg (Int.ofNat) he
        change (n x : ℤ) = (n y : ℤ) at h
        rw [hn x hx, hn y hy] at h
        omega)]
    _ ≤ ∑' a : ℕ, ((3 : ℝ)⁻¹) ^ a :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
        (fun _ _ ↦ by positivity)
    _ ≤ 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private theorem band_weak_of_ae {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    {u v : H1Function U} {a : CoeffField d} {f : Vec d → Vec d}
    (huv : u.toFun =ᵐ[volume.restrict U] v.toFun) (hv : IsDivFormWeakSolutionOn a U v f) :
    IsDivFormWeakSolutionOn a U u f := by
  have h := Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU huv
  intro φ
  refine (integral_congr_ae (h.mono fun p hp ↦ ?_)).trans (hv φ)
  exact congrArg (fun q ↦ vecDot (matVecMul (a p) q) (φ.toH1Function.grad p)) hp

private theorem band_collect {N Cs Cd Co Cr B b Y S W T h q : ℝ}
    (hN : 0 ≤ N) (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd) (hCo : 0 ≤ Co) (hCr : 0 ≤ Cr)
    (hB : 0 ≤ B) (hb : 0 ≤ b) (hY : 0 ≤ Y) (hS : 0 ≤ S) (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hh : 1 ≤ h) (hq : 0 ≤ q) :
    let A := Cd * Co
    let θ := Cr * B * b
    let E := θ * h * Y
    let D := 3 * W * θ
    let F₀ := 3 * A * W * B * b
    let K := 1 + 5 * Cr + (18 * Cr + 6 * A) + N * A + 18 * Cd * Cr +
      ((2 + N) * Cs + 6 * Cd) * Cr
    q + (3 * S * (E + 2 * D) + (2 + N * h) * (Cs * B * E) + S * (2 * E + 2 * F₀) +
      N * h * (A * (B * (b * S + T))) + 6 * (Cd * B * (E + D))) ≤
        K * (q + h * B * b * Y * S + W * B * b * S + h * B * (b * S + T) +
          W * h * B ^ 2 * b + h ^ 2 * B ^ 2 * b * Y) := by
  intro A θ E D F₀ K
  let f₁ := h * B * b * Y * S
  let f₂ := W * B * b * S
  let f₃ := h * B * (b * S + T)
  let f₄ := W * h * B ^ 2 * b
  let f₅ := h ^ 2 * B ^ 2 * b * Y
  have hh₀ := zero_le_one.trans hh
  have h₁ : 0 ≤ f₁ := by dsimp only [f₁]; positivity
  have h₂ : 0 ≤ f₂ := by dsimp only [f₂]; positivity
  have h₃ : 0 ≤ f₃ := by dsimp only [f₃]; positivity
  have h₄ : 0 ≤ f₄ := by dsimp only [f₄]; positivity
  have h₅ : 0 ≤ f₅ := by dsimp only [f₅]; positivity
  have hcoef₄ : W * B ^ 2 * b ≤ f₄ := by
    dsimp only [f₄]
    nlinarith only [mul_nonneg (sub_nonneg.2 hh) (show 0 ≤ W * B ^ 2 * b by positivity)]
  have hcoef₅ : h * B ^ 2 * b * Y ≤ f₅ := by
    dsimp only [f₅]
    nlinarith only [mul_nonneg (sub_nonneg.2 hh) (show 0 ≤ h * B ^ 2 * b * Y by positivity)]
  have ha₁ : 0 ≤ 5 * Cr := by positivity
  have ha₂ : 0 ≤ 18 * Cr + 6 * A := by dsimp only [A]; positivity
  have ha₃ : 0 ≤ N * A := by dsimp only [A]; positivity
  have ha₄ : 0 ≤ 18 * Cd * Cr := by positivity
  have ha₅ : 0 ≤ ((2 + N) * Cs + 6 * Cd) * Cr := by positivity
  have hk_all : 1 ≤ K ∧ 5 * Cr ≤ K ∧ 18 * Cr + 6 * A ≤ K ∧ N * A ≤ K ∧
      18 * Cd * Cr ≤ K ∧ ((2 + N) * Cs + 6 * Cd) * Cr ≤ K := by
    dsimp only [K]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [ha₁, ha₂, ha₃, ha₄, ha₅]
  have hq' := le_mul_of_one_le_left hq hk_all.1
  have hreduce : 3 * S * (E + 2 * D) + (2 + N * h) * (Cs * B * E) + S * (2 * E + 2 * F₀) +
      N * h * (A * (B * (b * S + T))) + 6 * (Cd * B * (E + D)) ≤
      5 * Cr * f₁ + (18 * Cr + 6 * A) * f₂ + N * A * f₃ + 18 * Cd * Cr * f₄ +
        (((2 + N) * Cs + 6 * Cd) * Cr) * f₅ := by
    dsimp only [E, D, θ, F₀, f₁, f₂, f₃]
    have hP := mul_le_mul_of_nonneg_left hcoef₅ (show 0 ≤ 2 * Cs * Cr + 6 * Cd * Cr by positivity)
    have hQ := mul_le_mul_of_nonneg_left hcoef₄ (show 0 ≤ 18 * Cd * Cr by positivity)
    nlinarith only [hP, hQ, show N * h * (Cs * B * (Cr * B * b * h * Y)) =
      N * Cs * Cr * f₅ by dsimp only [f₅]; ring]
  have hreduce' := add_le_add_left hreduce q
  have e₁ := mul_le_mul_of_nonneg_right hk_all.2.1 h₁
  have e₂ := mul_le_mul_of_nonneg_right hk_all.2.2.1 h₂
  have e₃ := mul_le_mul_of_nonneg_right hk_all.2.2.2.1 h₃
  have e₄ := mul_le_mul_of_nonneg_right hk_all.2.2.2.2.1 h₄
  have e₅ := mul_le_mul_of_nonneg_right hk_all.2.2.2.2.2 h₅
  change _ ≤ K * (q + f₁ + f₂ + f₃ + f₄ + f₅)
  rw [mul_add, mul_add, mul_add, mul_add, mul_add]
  linarith only [hq', e₁, e₂, e₃, e₄, e₅, hreduce']

private theorem band_sum_terms {P Q : Finset ℤ} {L : ℤ}
    {p₀ v₀ e₀ e₁ q₀ q₁ H E F A D N S : ℝ} {ep qp pu pl : ℤ → ℝ}
    (hp₀ : p₀ ≤ e₀ * H + q₀ + E) (hv₀ : v₀ ≤ e₁ * H + q₁ + E)
    (hu : ∀ t ∈ P, pu t ≤ ep t * H + qp t + E)
    (hl : ∀ t ∈ Q, pl t ≤ ep t * F + A + 3 * D * (3 : ℝ) ^ (t - L))
    (hQ : ∀ t ∈ Q, t ≤ L) (hp : (P.card : ℝ) ≤ N) (hq : (Q.card : ℝ) ≤ N)
    (he₀ : e₀ ≤ S) (he₁ : e₁ ≤ S) (hεP : ∑ t ∈ P, ep t ≤ S) (hεQ : ∑ t ∈ Q, ep t ≤ S)
    (hH : 0 ≤ H) (hE : 0 ≤ E) (hF : 0 ≤ F) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    p₀ + (∑ t ∈ P, pu t) + v₀ + (∑ t ∈ Q, pl t) ≤
      q₀ + (∑ t ∈ P, qp t) + q₁ + 3 * S * H + (2 + N) * E + S * F + N * A + 6 * D := by
  have sumP := Finset.sum_le_sum hu
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul] at sumP
  have sumQ := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at sumQ
  have hsgeom := band_geom_sum Q L hQ
  nlinarith only [hp₀, hv₀, sumP, sumQ, mul_le_mul_of_nonneg_right he₀ hH,
    mul_le_mul_of_nonneg_right he₁ hH, mul_le_mul_of_nonneg_right hεP hH,
    mul_le_mul_of_nonneg_right hp hE, mul_le_mul_of_nonneg_right hεQ hF,
    mul_le_mul_of_nonneg_right hq hA, mul_le_mul_of_nonneg_left hsgeom (mul_nonneg zero_le_three hD)]

/-- Step 4 on the good event, before substituting the shell maximum for (B).
The three negative forcing contributions retained on the right are the
centred terms of AZ 13:381, one pair for each outer cube. -/
theorem oneShell_band_pathwise (d : ℕ) [NeZero d] (hd : 2 ≤ d) {κ : ℝ}
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar)
    {s : ℝ} (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 → ∀ h : ℕ, 1 ≤ h → (h : ℤ) = blockLength κ γ →
      ∀ σ ν : ℝ, 0 < σ → 0 < ν →
      ∀ n L' L m : ℤ, m - L' = (j + 1) * h → L' ≤ L - 6 → L + 2 ≤ m →
      ∀ (_hs' : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
        (k : ℤ), L' < k → k ≤ L →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω → ∀ J' J'' : ShellField d,
      let xV : Fin 2 → Vec d := ![latticePt n 0, latticePt n i.1.1]
      let mV : Fin 2 → ℤ := ![m, L]
      let ω₁ := Function.update ω k J'
      let ω₂ := Function.update ω k J''
      let η : Fin 3 × Fin 2 → CoeffField d := fun a ↦ coeffField ν (mV a.2) (![ω, ω₁, ω₂] a.1)
      let x := xV 0
      let z := xV 1
      let y := latticePt n i.1.2
      IsFoGood s σ L' (εbar / (2 * j * h)) (fun a : Fin 3 × Fin 2 ↦ xV a.2) (fun a : Fin 3 × Fin 2 ↦ mV a.2) η →
      ∀ B : ℝ, 0 ≤ B →
      (∀ J ∈ ({ω k, J', J''} : Set (ShellField d)),
        σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x m)) J).toReal ≤ B) →
      (∀ p ∈ cube z L, vecNorm (bandForcing ω m L p) ≤ σ * B * (3 : ℝ) ^ (-L)) →
      (∀ p ∈ cube z L, ∀ q ∈ cube z L, vecNorm (bandForcing ω m L p - bandForcing ω m L q) ≤
        σ * B * (3 : ℝ) ^ (-(2 * L)) * vecNorm (p - q)) →
      ∀ (ξ ζ : Vec d) (u : Fin 3 → H1Function (cube x m)) (v : Fin 3 → H1Function (cube z L)),
      (∀ a, IsDivFormWeakSolutionOn (η (a, 0)) (cube x m) (u a) 0 ∧
        ∃ w : H10Function (cube x m), w.toH1Function.toFun =ᵐ[volume.restrict (cube x m)]
          fun p ↦ (u a).toFun p - vecDot ξ p) →
      (∀ a, IsDivFormWeakSolutionOn (η (a, 1)) (cube z L) (v a) 0 ∧
        ∃ w : H10Function (cube z L), w.toH1Function.toFun =ᵐ[volume.restrict (cube z L)]
          fun p ↦ (v a).toFun p - vecDot ζ p) →
      let w := fun p ↦ ((u 0).toFun p - (u 1).toFun p) - ((v 0).toFun p - (v 1).toFun p)
      ∀ hw : MemLp w 2 (volume.restrict (cube y L')),
      let qP z₀ t := foNegForcing σ z₀ t (partitionForcing (ω k) k x m (u 1).toFun) +
        foNegForcing σ z₀ t (partitionForcing J' k x m (u 2).toFun)
      let qV := foNegForcing σ z L (partitionForcing (ω k) k z L (v 1).toFun) +
        foNegForcing σ z L (partitionForcing J' k z L (v 2).toFun)
      let S := foSigma s σ L' m (fun a : Fin 3 × Fin 2 ↦ xV a.2) (fun a : Fin 3 × Fin 2 ↦ mV a.2) η
      let W := γ ^ (-(1 / 128) : ℝ)
      let Y := 1 + W * S
      let b := vecNorm ξ + vecNorm ζ
      let T := vecNorm (ζ - ξ)
      vecNorm (affineSlope (cube y L') (cube_isDomain y L') (hw.toLp w)) ≤ C *
        (qP x m + (∑ t ∈ Finset.Ioc (L - 6) (m - 2), qP y t) + qV +
          h * B * b * Y * S + W * B * b * S + h * B * (b * S + T) +
          W * h * B ^ 2 * b + h ^ 2 * B ^ 2 * b * Y) := by
  have hN1 : 1 ≤ Nstar := by omega
  have hs8 : s ≤ 1 / 8 := by
    have := le_mul_of_one_le_right (show 0 ≤ s * 128 by positivity)
      (show (1 : ℝ) ≤ Nstar by exact_mod_cast hN1)
    linarith only [this, hsN]
  obtain ⟨Cg, εg, hCg, hεg, hεg1, HG⟩ := fo_good d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Cr, εr, hCr, hεr, -, HR⟩ := oneShell_band_good_response d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Co, εo, hCo, hεo, -, HO⟩ := exists_oneShell_band_good_osc_le d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Cd, hCd, HD⟩ := oneShell_band_inner_forcing d hs (hs8.trans (by norm_num))
  obtain ⟨Cs, hCs, HS⟩ := oneShell_band_split_forcing d hs (hs8.trans (by norm_num))
  obtain ⟨Cp, hCp, HP⟩ := exists_oneShell_band_readout_le d hd hs hs8
  let ε := min εg (min εr εo)
  let N := (Nstar : ℝ)
  let a₁ := 5 * Cr
  let a₂ := 18 * Cr + 6 * (Cd * Co)
  let a₃ := N * (Cd * Co)
  let a₄ := 18 * Cd * Cr
  let a₅ := ((2 + N) * Cs + 6 * Cd) * Cr
  let K := 1 + a₁ + a₂ + a₃ + a₄ + a₅
  refine ⟨Cp * K, ε, by dsimp only [K, a₁, a₂, a₃, a₄, a₅, N]; positivity,
    lt_min hεg (lt_min hεr hεo), (min_le_left _ _).trans hεg1, ?_⟩
  intro γ hγ hγ256 h hh1 hh σ ν hσ hν n L' L m hm hL6 hLm hs' i k hk' hk
    ω hω J' J'' xV mV ω₁ ω₂ η x z y hgood B hB hJs hf hlip ξ ζ u v hu hv
    w hw qP qV S W Y b T
  have hγ1 : γ ≤ 1 := hγ256.trans (by norm_num)
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hW : 1 ≤ W := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ hγ1 (by norm_num)
  have hW₀ := zero_le_one.trans hW
  have hS : 0 ≤ S := foSigma_nonneg hs ..
  have hY : 1 ≤ Y := le_add_of_nonneg_right (mul_nonneg hW₀ hS)
  have hY₀ := zero_le_one.trans hY
  have hhy : (1 : ℝ) ≤ h * Y := one_le_mul_of_one_le_of_one_le hhR hY
  have hξ := vecNorm_nonneg ξ
  have hζ := vecNorm_nonneg ζ
  have hb : 0 ≤ b := add_nonneg hξ hζ
  have hT := vecNorm_nonneg (ζ - ξ)
  have hlatV : ∀ a, ∃ p : Fin d → ℤ, xV a = latticePt (L' - 2) p := (osa_geometry hs' i).1
  have hrV (a : Fin 2) : L' ≤ mV a ∧ mV a ≤ m := by
    fin_cases a
    · exact ⟨hs'.2.1.trans hs'.2.2, le_rfl⟩
    · exact hs'.2
  have hη : ∀ a, IsUniformlyElliptic (cube (xV a.2) (mV a.2)) (η a) :=
    fun a ↦ coeffField_isUniformlyElliptic hν _ _ (cube_isDomain _ _).2.1
  have hsymm : ∀ a, ∀ᵐ p ∂volume.restrict (cube (xV a.2) (mV a.2)),
      symmPart (η a p) = ν • (1 : Mat d) :=
    fun a ↦ Filter.Eventually.of_forall (osa_symmPart_coeffField ν _ _)
  have good {ε' : ℝ} (he : ε ≤ ε') :
      IsFoGood s σ L' (ε' / (2 * j * h)) (fun a : Fin 3 × Fin 2 ↦ xV a.2) (fun a : Fin 3 × Fin 2 ↦ mV a.2) η :=
    hgood.mono_threshold (div_le_div_of_nonneg_right he (by positivity))
  have G := HG γ hγ hγ256 h hh σ ν hσ hν L' m hm (fun a : Fin 3 × Fin 2 ↦ xV a.2)
    (fun a : Fin 3 × Fin 2 ↦ mV a.2) η (fun a ↦ hlatV a.2) (fun a ↦ hrV a.2) hη hsymm (good (min_le_left ..))
  have R := HR γ hγ hγ256 h hh σ ν hσ hν L' m hm xV mV η hlatV hrV hη hsymm
    (good ((min_le_right εg _).trans (min_le_left εr εo)))
  have O := HO γ hγ hγ256 h hh σ ν hσ hν n L' L m hm hs' hLm i η hη hsymm
    (good ((min_le_right εg _).trans (min_le_right εr εo))) 1 ξ ζ (u 1) (v 1)
    (hu 1).1 (hv 1).1 (hu 1).2 (hv 1).2 k
  have hkm := hk.trans hs'.2.2
  have hsub := osa_sub₂ hs' i
  have hsize (a : Fin 2) J (hJ : J ∈ ({ω k, J', J''} : Set (ShellField d))) :
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (xV a) (mV a))) J).toReal ≤ B := by
    fin_cases a
    · exact hJs J hJ
    · exact (os3_shellSize_mono hσ k J hsub).trans (hJs J hJ)
  have hJ0 : ω k ∈ ({ω k, J', J''} : Set (ShellField d)) := Set.mem_insert _ _
  have hJ1 : J' ∈ ({ω k, J', J''} : Set (ShellField d)) := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hJ2 : J'' ∈ ({ω k, J', J''} : Set (ShellField d)) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h01 (a : Fin 2) (hka : k ≤ mV a) p :
      η (0, a) p = η (1, a) p + (ω k p - J' p) := by
    change coeffField ν (mV a) ω p = coeffField ν (mV a) ω₁ p + _
    have e := os3_coeffField_update ν hω hka (ω k) J' p
    simpa only [Function.update_eq_self, ω₁] using e
  have h12 (a : Fin 2) (hka : k ≤ mV a) p :
      η (1, a) p = η (2, a) p + (J' p - J'' p) :=
    os3_coeffField_update ν hω hka J' J'' p
  have get₀ a J (hJ : J ∈ ({ω k, J'} : Set (ShellField d))) :=
    (Set.mem_insert_iff.1 hJ).elim (fun h ↦ h ▸ hsize a _ hJ0)
      (fun h ↦ (Set.mem_singleton_iff.1 h) ▸ hsize a _ hJ1)
  have get₁ a J (hJ : J ∈ ({J', J''} : Set (ShellField d))) :=
    (Set.mem_insert_iff.1 hJ).elim (fun h ↦ h ▸ hsize a _ hJ1)
      (fun h ↦ (Set.mem_singleton_iff.1 h) ▸ hsize a _ hJ2)
  obtain ⟨du, hdu, equ, ampU, ampUi, eneU, energyU, _⟩ :=
    R 0 1 0 k hk' hkm (ω k) J' (h01 0 hkm) B hB (get₀ 0) ξ (u 0) (u 1)
      (hu 0).1 (hu 1).1 (hu 0).2 (hu 1).2
  obtain ⟨dv, hdv, eqv, ampV, ampVi, eneV, energyV, _⟩ :=
    R 0 1 1 k hk' hk (ω k) J' (h01 1 hk) B hB (get₀ 1) ζ (v 0) (v 1)
      (hv 0).1 (hv 1).1 (hv 0).2 (hv 1).2
  obtain ⟨du', hdu', _, _, _, oscU', _, osciU'⟩ :=
    R 1 2 0 k hk' hkm J' J'' (h12 0 hkm) B hB (get₁ 0) ξ (u 1) (u 2)
      (hu 1).1 (hu 2).1 (hu 1).2 (hu 2).2
  obtain ⟨dv', hdv', _, _, _, oscV', _, _⟩ :=
    R 1 2 1 k hk' hk J' J'' (h12 1 hk) B hB (get₁ 1) ζ (v 1) (v 2)
      (hv 1).1 (hv 2).1 (hv 1).2 (hv 2).2
  change du.toH1Function.toFun =ᵐ[volume.restrict (cube x m)] (u 0 - u 1).toFun at hdu
  change dv.toH1Function.toFun =ᵐ[volume.restrict (cube z L)] (v 0 - v 1).toFun at hdv
  let P := Finset.Ioc (L - 6) (m - 2)
  let Q := Finset.Ioc L' (L - 6)
  have hmax : L - 6 ≤ m - 2 := by omega
  obtain ⟨hcentres, _, _, hdist⟩ := osa_geometry hs' i
  have hinnerU t (ht : L' ≤ t) (htm : t ≤ m - 2) : IsFoInner 2 L' x m y t := by
    have H := (osa_isFoInner hs' (show L' + 2 ≤ L by omega) hLm i).1 t ht htm
    exact ⟨H.1, H.2.1, H.2.2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_three _))⟩
  have hinnerV t (ht : L' ≤ t) (htL : t ≤ L - 6) : IsFoInner 3 L' z L y t :=
    isFoInner_of (by decide) ht (by omega) (osa_geometry hs' i).2.1 (by
      refine hdist.trans ?_
      norm_num
      linarith only [zpow_nonneg (a := (3 : ℝ)) zero_le_three (L - 2)])
  have h3U t (ht : IsFoInner 2 L' x m y t) : IsFoInner 3 L' x m y t :=
    ⟨ht.1, ht.2.1, ht.2.2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_three _))⟩
  have hp (t : ℤ) (ht : t ∈ P) : IsFoInner 2 L' x m y t :=
    hinnerU t (by have := (Finset.mem_Ioc.1 ht).1; omega) (Finset.mem_Ioc.1 ht).2
  have hqu (t : ℤ) (ht : t ∈ Q) : IsFoInner 3 L' x m y t :=
    h3U t (hinnerU t (Finset.mem_Ioc.1 ht).1.le (by have := (Finset.mem_Ioc.1 ht).2; omega))
  have hqv (t : ℤ) (ht : t ∈ Q) : IsFoInner 3 L' z L y t :=
    hinnerV t (Finset.mem_Ioc.1 ht).1.le (Finset.mem_Ioc.1 ht).2
  have hPm : cube y (m - 2) ⊆ cube x m := (hinnerU _ (by omega) le_rfl).1.2.2.2
  have hV6 : cube y (L - 6) ⊆ cube z L := (hinnerV _ hL6 le_rfl).1.2.2.2
  let hPu : cube y (L - 6) ⊆ cube x m := (compare_cube_mono y hmax).trans hPm
  let ho (t : ℤ) := (isBox_cube y t).isDomain.isOpen
  let ww := du.toH1Function.restrict (ho (L - 6)) hPu -
    dv.toH1Function.restrict (ho (L - 6)) hV6
  have hsmall' : cube y L' ⊆ cube y (L - 6) := compare_cube_mono y hL6
  have hae : ww.toFun =ᵐ[volume.restrict (cube y L')] w := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsmall'.trans hPu) hdu,
      ae_restrict_of_ae_restrict_of_subset (hsmall'.trans hV6) hdv] with p hp hq
    simp only [ww, H1Function.sub_toFun, H1Function.restrict]
    rw [hp, hq]
    simp only [H1Function.sub_toFun, w]
  have hww := hw.ae_eq hae.symm
  have hLp : hww.toLp ww.toFun = hw.toLp w := MemLp.toLp_congr hww hw hae
  let gP := fun p ↦ partitionForcing (ω k) k x m (u 1).toFun p -
    partitionForcing J' k x m (u 1).toFun p
  let gV := fun p ↦ partitionForcing (ω k) k z L (v 1).toFun p -
    partitionForcing J' k z L (v 1).toFun p
  have hjN : ((j : ℤ) + 1) * h ≤ Nstar * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Int.natCast_nonneg _)
  have hΓ t (ht : t ≤ m) : (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0) ≤ 3 * W := by
    have hn : max (t - k) 0 ≤ (Nstar : ℤ) * h := max_le (by omega) (by positivity)
    have hcast : max ((t : ℝ) - k) 0 = ((max (t - k) 0 : ℤ) : ℝ) := by push_cast; rfl
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans
      (fo_three_rpow_le hγ hγ1 hκ1.le hh hs.le hN1 hsN hn)
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_two) hs.le
  let θ := Cr * B * b
  let E := θ * h * Y
  let D := 3 * W * θ
  let H := E + 2 * D
  let A := Cd * Co
  let R₀ := B * (b * S + T)
  let F₀ := 3 * A * W * B * b
  let D₀ := Cd * B * (E + D)
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hF₀ : 0 ≤ F₀ := by dsimp only [F₀, A]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hθb a (ha : 0 ≤ a) (hab : a ≤ b) :
      0 ≤ Cr * B * a ∧ Cr * B * a ≤ θ ∧ Cr * B * a * h * Y ≤ E :=
    ⟨by positivity, mul_le_mul_of_nonneg_left hab (by positivity),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hab (by positivity)) (Nat.cast_nonneg _)) hY₀⟩
  have hθU := hθb _ hξ (le_add_of_nonneg_right hζ)
  have hθV := hθb _ hζ (le_add_of_nonneg_left hξ)
  have hθE : θ ≤ E := by
    change θ ≤ θ * h * Y
    rw [mul_assoc]
    exact le_mul_of_one_le_right hθ hhy
  have eU : foEnergy σ ν (cube x m) du.toH1Function.grad ≤ E :=
    ((ENNReal.ofReal_le_ofReal_iff hθU.1).1 (le_self_add.trans eneU)).trans (hθU.2.1.trans hθE)
  have eV : foEnergy σ ν (cube z L) dv.toH1Function.grad ≤ E :=
    ((ENNReal.ofReal_le_ofReal_iff hθV.1).1 (le_self_add.trans eneV)).trans (hθV.2.1.trans hθE)
  have eUi t (ht : IsFoInner 3 L' x m y t) :
      foEnergy σ ν (cube y t) du.toH1Function.grad ≤ E :=
    (energyU y t ht).trans hθU.2.2
  have eVi t (ht : IsFoInner 3 L' z L y t) :
      foEnergy σ ν (cube y t) dv.toH1Function.grad ≤ E :=
    (energyV y t ht).trans hθV.2.2
  have hforce {a : ℝ} (ha : a ≤ θ) {z₀ : Vec d} {t : ℤ} {g : Vec d → Vec d}
      (ht : t ≤ m) (hg : HasFoAmplitude σ s a z₀ t k g) : foForcing σ s z₀ t g ≤ D :=
    (os3_forcing_le hγ hγ1 hκ1.le hh hs.le hσ hN hsN hm hk' ht hg).trans
      (mul_le_mul_of_nonneg_left ha (by positivity))
  let ep := fun z₀ t ↦ foError (s / 8) σ z₀ t (η (0, 0))
  let ev := foError (s / 8) σ z L (η (0, 1))
  have herror₀ (z₀ : Vec d) (t : ℤ) (η₀ : CoeffField d) :
      0 ≤ foError (s / 8) σ z₀ t η₀ := foError_nonneg (by positivity) σ z₀ t η₀
  have hwholeU : IsFoLatticeCube L' x m x m := ⟨(hrV 0).1, le_rfl, hcentres 0, subset_rfl⟩
  have hwholeV : IsFoLatticeCube L' z L z L := ⟨(hrV 1).1, le_rfl, hcentres 1, subset_rfl⟩
  have heu : ep x m ≤ S := le_foScaleMax (η := η) (i := (0, 0)) hwholeU |>.trans
    (Finset.single_le_sum (f := fun l ↦ foScaleMax s σ L' (fun a : Fin 3 × Fin 2 ↦ xV a.2) (fun a : Fin 3 × Fin 2 ↦ mV a.2) η l)
      (fun l _ ↦ foScaleMax_nonneg hs ..) (Finset.mem_Icc.2 ⟨(hrV 0).1, le_rfl⟩))
  have hev : ev ≤ S := le_foScaleMax (η := η) (i := (0, 1)) hwholeV |>.trans
    (Finset.single_le_sum (f := fun l ↦ foScaleMax s σ L' (fun a : Fin 3 × Fin 2 ↦ xV a.2) (fun a : Fin 3 × Fin 2 ↦ mV a.2) η l)
      (fun l _ ↦ foScaleMax_nonneg hs ..) (Finset.mem_Icc.2 hs'.2))
  have hεP : ∑ t ∈ P, ep y t ≤ S := (G (0, 0)).1.2.1 y P fun t ht ↦ (hp t ht).1
  have hεQ : ∑ t ∈ Q, ep y t ≤ S := (G (0, 0)).1.2.1 y Q fun t ht ↦ (hqu t ht).1
  let term (z₀ : Vec d) (t : ℤ) (η₀ : CoeffField d) (g₀ g : Vec d → Vec d) :=
    let ε := foError (s / 8) σ z₀ t η₀
    ε * foEnergy σ ν (cube z₀ t) g₀ + ε * (1 + ε) * foForcing σ s z₀ t g + foNegForcing σ z₀ t g
  have outer (z₀ : Vec d) (t : ℤ) (η₀ : CoeffField d) (g₀ g : Vec d → Vec d)
      (hε : foError (s / 8) σ z₀ t η₀ ≤ 1) (he : foEnergy σ ν (cube z₀ t) g₀ ≤ E)
      (hf : foForcing σ s z₀ t g ≤ D) {q : ℝ} (hq : foNegForcing σ z₀ t g ≤ q + Cs * B * E) :
      term z₀ t η₀ g₀ g ≤ foError (s / 8) σ z₀ t η₀ * H + q + Cs * B * E := by
    have h := os3_term (herror₀ z₀ t η₀) hε he (foForcing_nonneg hσ.le ..) hf
    dsimp only [term, H]
    linarith only [h, hq]
  have hSP := HS x m k hkm σ hσ (ω k) J' B hB (hsize 0 J' hJ1) _ _ _ hdu'
  have hSV := HS z L k hk σ hσ (ω k) J' B hB (hsize 1 J' hJ1) _ _ _ hdv'
  have hp0 : term x m (η (0, 0)) du.toH1Function.grad gP ≤ ep x m * H + qP x m + Cs * B * E :=
    outer x m _ _ _ ((G (0, 0)).1.1 x m hwholeU) eU (hforce hθU.2.1 le_rfl ampU)
      (hSP x m subset_rfl E hE (Or.inl ⟨rfl, rfl, le_add_self.trans (oscU'.trans
        (ENNReal.ofReal_le_ofReal (hθU.2.1.trans hθE)))⟩))
  have hv0 : term z L (η (0, 1)) dv.toH1Function.grad gV ≤ ev * H + qV + Cs * B * E :=
    outer z L _ _ _ ((G (0, 1)).1.1 z L hwholeV) eV (hforce hθV.2.1 hs'.2.2 ampV)
      (hSV z L subset_rfl E hE (Or.inl ⟨rfl, rfl, le_add_self.trans (oscV'.trans
        (ENNReal.ofReal_le_ofReal (hθV.2.1.trans hθE)))⟩))
  have hp' t (ht : t ∈ P) :
      term y t (η (0, 0)) du.toH1Function.grad gP ≤ ep y t * H + qP y t + Cs * B * E :=
    outer y t _ _ _ ((G (0, 0)).1.1 y t (hp t ht).1) (eUi t (h3U t (hp t ht)))
      (hforce hθU.2.1 (by have := (Finset.mem_Ioc.1 ht).2; omega) (ampUi y t (h3U t (hp t ht))))
      (hSP y t (hp t ht).1.2.2.2 E hE (Or.inr ((osciU' y t (hp t ht)).trans
        (ENNReal.ofReal_le_ofReal hθU.2.2))))
  let w' := (u 1).restrict (isBox_cube z L).isDomain.isOpen hsub - v 1
  have hI t (ht : t ∈ Q) :
      ∃ g : Vec d → Vec d, MemVectorL2 (cube y t) g ∧ fracSeminorm s (cube y t) g ≠ ∞ ∧
        (∀ htl : t ≤ L - 6, IsDivFormWeakSolutionOn (η (0, 0)) (cube y t)
          (ww.restrict (ho t) (compare_cube_mono y htl)) g) ∧
        term y t (η (0, 0)) ww.grad g ≤ ep y t * (2 * E + 2 * F₀) +
          A * R₀ + 3 * D₀ * (3 : ℝ) ^ (t - L) := by
    have ht' := Finset.mem_Ioc.1 ht
    have hyV := (hqv t ht).1.2.2.2
    have hyU := (hqu t ht).1.2.2.2
    have htl : t ≤ L := by omega
    obtain ⟨ho₀, ho₁⟩ := O t hk' hk ht'.1.le ht'.2
    obtain ⟨g, hg, hgL, hgf, hgq, hgF⟩ := HD z y L t k hk htl hyV (η (0, 1)) (hη (0, 1))
      ν σ hν hσ (hsymm (0, 1)) ((G (0, 1)).1.1 y t (hqv t ht).1)
      (ω k) J' B hB (hsize 1 _ hJ0) (hsize 1 _ hJ1) w' dv.toH1Function gV _
      hθV.1 eqv (ampVi y t (hqv t ht)) (3 * W) (hΓ t (by omega))
      (Co * (b * S + T)) (Co * b) (by positivity) (by positivity)
      (by simpa only [w', H1Function.sub_toFun, H1Function.restrict] using ho₀)
      (by simpa only [w', H1Function.sub_toFun, H1Function.restrict] using ho₁)
      (bandForcing ω m L) (continuous_bandForcing ω m L) hf hlip
    let R₁ := B * (3 : ℝ) ^ (t - L) * (foEnergy σ ν (cube y t) dv.toH1Function.grad +
      3 * W * (Cr * B * vecNorm ζ))
    have hR₁ : Cd * R₁ ≤ D₀ * (3 : ℝ) ^ (t - L) := by
      calc
        _ ≤ Cd * (B * (3 : ℝ) ^ (t - L) * (E + D)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add (eVi t (hqv t ht))
              (mul_le_mul_of_nonneg_left hθV.2.1 (by positivity)))
              (mul_nonneg hB (zpow_nonneg zero_le_three _))) hCd.le
        _ = _ := by dsimp only [D₀]; ring
    have hq : foNegForcing σ y t g ≤ A * R₀ + D₀ * (3 : ℝ) ^ (t - L) := by
      change _ ≤ Cd * (B * (Co * (b * S + T)) + R₁) at hgq
      dsimp only [A, R₀]
      linarith only [hgq, hR₁]
    have hF : foForcing σ s y t g ≤ F₀ + D₀ * (3 : ℝ) ^ (t - L) := by
      change _ ≤ Cd * (3 * W * B * (Co * b) + R₁) at hgF
      dsimp only [F₀, A]
      linarith only [hgF, hR₁]
    refine ⟨g, hgL, hgf, ?_, ?_⟩
    · intro htl'
      let c := volumeAverage (cube y t) (v 0 - v 1).toFun
      have eq := oneShell_band_equation hsub hk hs'.2.2 hν ω hω J' (u 0) (u 1) (v 0) (v 1)
        (hu 0).1 (hu 1).1 (hv 0).1 (hv 1).1 c
      have eqU := isDivFormWeakSolutionOn_restrict (ho t) hyV eq
      have hd' := ae_restrict_of_ae_restrict_of_subset hyV hdv
      have hc : volumeAverage (cube y t) dv.toH1Function.toFun = c := by
        dsimp only [c, volumeAverage]
        rw [integral_congr_ae hd']
      have hforceEq : g =ᵐ[volume.restrict (cube y t)] fun p ↦
          partitionForcing (ω k) k z L w'.toFun p -
            partitionForcing (Function.update ω k J' k) k z L w'.toFun p +
            ((v 0 - v 1).toFun p - c) • bandForcing ω m L p :=
        hg.trans (hd'.mono fun p hp ↦ by simp only [hp, hc, Function.update_self])
      have hsol := (isDivFormWeakSolutionOn_congr_ae hforceEq).2 eqU
      have hvalseq :
          (ww.restrict (ho t) (compare_cube_mono y htl')).toFun =ᵐ[volume.restrict (cube y t)]
            (((u 0).restrict (isBox_cube z L).isDomain.isOpen hsub -
              (u 1).restrict (isBox_cube z L).isDomain.isOpen hsub - (v 0 - v 1)).restrict
                (ho t) hyV).toFun := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hyU hdu, hd'] with p hp hq
        simp only [ww, H1Function.restrict, H1Function.sub_toFun]
        simpa only [H1Function.sub_toFun] using congrArg₂ (· - ·) hp hq
      exact band_weak_of_ae (ho t) hvalseq hsol
    · have henergy : foEnergy σ ν (cube y t) ww.grad ≤ 2 * E := by
        simp only [ww, H1Function.sub_grad, H1Function.restrict]
        change foEnergy σ ν (cube y t) (du.toH1Function.grad - dv.toH1Function.grad) ≤ _
        have hn := os3_normalizedL2On_vecNorm_sub_le
          (du.toH1Function.grad_memVectorL2.mono_measure (Measure.restrict_mono hyU le_rfl))
          (dv.toH1Function.grad_memVectorL2.mono_measure (Measure.restrict_mono hyV le_rfl))
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
          (inv_nonneg.2 (Real.sqrt_nonneg _))).trans ?_
        simp only [mul_add]
        exact (add_le_add (eUi t (hqu t ht)) (eVi t (hqv t ht))).trans_eq (by ring)
      have hε := (G (0, 0)).1.1 y t (hqu t ht).1
      have ha := os3_term (herror₀ y t _) hε henergy (foForcing_nonneg hσ.le ..) hF
      have hz : 0 ≤ D₀ * (3 : ℝ) ^ (t - L) := mul_nonneg hD₀ (zpow_nonneg zero_le_three _)
      have hab := mul_le_mul_of_nonneg_right hε (mul_nonneg zero_le_two hz)
      dsimp only [term, ep]
      linarith only [ha, hq, hab]
  classical
  choose gB hgBL hgBF hgBE hgBT using hI
  let g := fun t ↦ if ht : t ∈ Q then gB t ht else 0
  have hrem := HP x z y L' L m hL6 hmax hPm hV6 (η (0, 0)) (η (0, 1))
    (hη (0, 0)) (hη (0, 1)) ν σ hν hσ (hsymm (0, 0)) (hsymm (0, 1)) du dv gP gV g
    equ eqv ampU.1 ampU.2.1 ampV.1 ampV.2.1
    (fun t ht ↦ (ampUi y t (h3U t (hp t ht))).2.1)
    (fun t ht ↦ by
      have h : t ∈ Q := ht
      change MemVectorL2 (cube y t) (g t) ∧ fracSeminorm s (cube y t) (g t) ≠ ∞
      simpa only [g, dite_eq_left h] using And.intro (hgBL t h) (hgBF t h))
    (fun t ht htl ↦ by
      have h : t ∈ Q := ht
      change IsDivFormWeakSolutionOn (η (0, 0)) (cube y t)
        (ww.restrict (ho t) (compare_cube_mono y htl)) (g t)
      simpa only [g, dite_eq_left h] using hgBE t h htl) hww
  change vecNorm (affineSlope (cube y L') (cube_isDomain y L') (hww.toLp ww.toFun)) ≤ Cp *
    (term x m (η (0, 0)) du.toH1Function.grad gP +
      (∑ t ∈ P, term y t (η (0, 0)) du.toH1Function.grad gP) +
      term z L (η (0, 1)) dv.toH1Function.grad gV +
      ∑ t ∈ Q, term y t (η (0, 0)) ww.grad (g t)) at hrem
  rw [← hLp]
  rw [mul_assoc Cp K]
  refine hrem.trans (mul_le_mul_of_nonneg_left ?_ hCp.le)
  have hcard (a b : ℤ) (hab : b - a ≤ Nstar * h) :
      ((Finset.Ioc a b).card : ℝ) ≤ N * h := by
    have : (Finset.Ioc a b).card ≤ Nstar * h := by
      rw [Int.card_Ioc, Int.toNat_le]
      exact_mod_cast hab
    dsimp only [N]
    exact_mod_cast this
  have hcardP : (P.card : ℝ) ≤ N * h := hcard _ _ (by omega)
  have hcardQ : (Q.card : ℝ) ≤ N * h := hcard _ _ (by omega)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCBE : 0 ≤ Cs * B * E := by positivity
  have hSte : 0 ≤ H := by dsimp only [H]; positivity
  have hq0 : 0 ≤ qP x m + (∑ t ∈ P, qP y t) + qV := by
    have hP z₀ t : 0 ≤ qP z₀ t := add_nonneg (foNegForcing_nonneg hσ.le ..) (foNegForcing_nonneg hσ.le ..)
    exact add_nonneg (add_nonneg (hP x m) (Finset.sum_nonneg fun t _ ↦ hP y t))
      (add_nonneg (foNegForcing_nonneg hσ.le ..) (foNegForcing_nonneg hσ.le ..))
  calc
    _ ≤ qP x m + (∑ t ∈ P, qP y t) + qV +
        3 * S * H + (2 + N * h) * (Cs * B * E) + S * (2 * E + 2 * F₀) +
          N * h * (A * R₀) + 6 * D₀ :=
      band_sum_terms hp0 hv0 hp'
        (fun t ht ↦ by
          simpa only [g, dite_eq_left ht] using hgBT t ht)
        (fun t ht ↦ (hqv t ht).2.1.trans (by omega)) hcardP hcardQ heu hev hεP hεQ
        hSte hCBE (by positivity) (mul_nonneg hA hR₀) hD₀
    _ ≤ _ := by
      have h := band_collect (N := N) (Cs := Cs) (Cd := Cd) (Co := Co) (Cr := Cr)
        (B := B) (b := b) (Y := Y) (S := S) (W := W) (T := T) (Nat.cast_nonneg Nstar)
        hCs.le hCd.le hCo.le hCr.le hB hb hY₀ hS hW₀ hT hhR hq0
      refine le_trans (le_of_eq ?_) h
      dsimp only [H, R₀, D₀]
      ring

end AnomalousScaling.FirstOrder
