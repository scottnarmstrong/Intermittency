module

public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Constants
public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Sample
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import IntermittentField.Exponents.Second.Step
import QuenchedIntermittency.Ext.UpdB.Covariance.Spec
import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Comparison
import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Response

/-!
# One descent step

The three inequalities (e.bsD.exc), (e.bsD.slope) and (e.bsD.gain) of Step D6.1 of *Quenched intermittency*
(`sections/13-bshells.tex:268–273`), for one sample with the bounds collected in `GoodSample`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.ShellQuadrupole

namespace QuenchedIntermittency.QuadrupoleGrowth

/-- Collecting the constants. Here `T` is the comparison error, `e`, `s`, `g` are the excess, the
slope increment and the gain error of `u`, and the primed quantities those of the response. -/
private theorem collect {Cr Cb Ce Cs a t x y T W j N R ν i e e' s s' g g' k ε : ℝ}
    (hCr : 0 ≤ Cr) (hCb : 0 ≤ Cb) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hT : 0 ≤ T) (hW : 0 ≤ W) (hj : 1 ≤ j) (hR : 0 ≤ R) (hν : 0 ≤ ν)
    (hi0 : 0 ≤ i) (hi1 : i ≤ 1) (hyW : y ≤ W * T) (hN : N ≤ 5 / 4 * a)
    (hk : k ≤ Cs * (x + y) * N) (he' : e' ≤ Cs * (x + y) * N) (hε : ε ≤ (Cb * Ce + 2 * Cs) * T * a)
    (hs' : s' ≤ Cs * (j * x + y) * N) (hg' : g' ≤ Cs * ((1 + R) * x + y) * N + 1 / 100 * ν * N)
    (he : e ≤ e' + Cr * i * (t * a + k) + Cr * W * ε)
    (hs : s ≤ s' + Cs * (x + y) * N + Cr * (t * a + k) + Cr * W * ε)
    (hg : g ≤ g' + Cs * (x + y) * N + Cr * (t * a + k) + Cr * W * ε) :
    let C := 1 + Cr + 2 * Cs * (2 + Cr) + Cr * (Cb * Ce + 2 * Cs)
    e ≤ (C * i * t + C * x + C * y + C * W * T) * a ∧ s ≤ C * (t + j * x + W * T) * a ∧
      g ≤ (C * (t + x) + C * R * x + ν / 50 + C * W * T) * a := by
  intro C
  set K := Cb * Ce + 2 * Cs with hK
  have hK0 : 0 ≤ K := by positivity
  set w := W * T with hw
  have hw0 : 0 ≤ w := by positivity
  have hCC : 0 ≤ Cr * Cs := by positivity
  have hCK : 0 ≤ Cr * K := by positivity
  have c1 : Cr ≤ C := by simp only [C]; linarith only [hCC, hCK, hCs]
  have c2 : 4 * Cs + 2 * (Cr * Cs) ≤ C := by simp only [C]; linarith only [hCK, hCr]
  have c3 : 4 * Cs + 2 * (Cr * Cs) + Cr * K ≤ C := by simp only [C]; linarith only [hCr]
  have hC0 : 0 ≤ C := hCr.trans c1
  -- the response, in units of `a`
  have hz (z : ℝ) (h0 : 0 ≤ z) : Cs * z * N ≤ 2 * Cs * z * a := by
    have h1 := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ Cs * z)
    have h2 : 0 ≤ Cs * z * a := by positivity
    linarith only [h1, h2]
  have hk2 := hk.trans (hz (x + y) (by positivity))
  have hr2 := hz (x + y) (by positivity)
  have hrem : Cr * W * ε ≤ Cr * K * w * a := by
    have := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ Cr * W)
    refine this.trans_eq ?_
    rw [hw]; ring
  have hCk : Cr * k ≤ 2 * (Cr * Cs) * (x + y) * a := by
    have := mul_le_mul_of_nonneg_left hk2 hCr
    linarith only [this]
  have hik : Cr * i * k ≤ 2 * (Cr * Cs) * (x + y) * a := by
    have h1 := mul_le_mul_of_nonneg_left hCk hi0
    have h2 : i * (2 * (Cr * Cs) * (x + y) * a) ≤ 2 * (Cr * Cs) * (x + y) * a :=
      mul_le_of_le_one_left (by positivity) hi1
    linarith only [h1, h2]
  have hxj : x ≤ j * x := le_mul_of_one_le_left hx hj
  have hp : 0 ≤ 2 * (Cr * Cs) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h : e ≤ (Cr * (i * t) + (2 * Cs + 2 * (Cr * Cs)) * x + (2 * Cs + 2 * (Cr * Cs)) * y +
        Cr * K * w) * a := by linarith only [he, he', hr2, hik, hrem]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ha)
    have a1 := mul_le_mul_of_nonneg_right c1 (by positivity : 0 ≤ i * t)
    have c2' : 2 * Cs + 2 * (Cr * Cs) ≤ C := by linarith only [c2, hCs]
    have a2 := mul_le_mul_of_nonneg_right c2' hx
    have a3 := mul_le_mul_of_nonneg_right c2' hy
    have a4 := mul_le_mul_of_nonneg_right (by linarith only [c3, hCs, hCC] : Cr * K ≤ C) hw0
    linarith only [a1, a2, a3, a4, hw]
  · have h : s ≤ (Cr * t + 2 * Cs * (j * x) + (2 * Cs + 2 * (Cr * Cs)) * x +
        (4 * Cs + 2 * (Cr * Cs)) * y + Cr * K * w) * a := by
      linarith only [hs, hs', hz (j * x + y) (by positivity), hr2, hCk, hrem]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ha)
    have a1 := mul_le_mul_of_nonneg_right c1 ht
    have a2 := mul_le_mul_of_nonneg_left hxj (by positivity : 0 ≤ 2 * Cs + 2 * (Cr * Cs))
    have a3 := mul_le_mul_of_nonneg_left hyW (by positivity : 0 ≤ 4 * Cs + 2 * (Cr * Cs))
    have a4 := mul_le_mul_of_nonneg_right c2 (by positivity : 0 ≤ j * x)
    have a5 := mul_le_mul_of_nonneg_right c3 hw0
    linarith only [a1, a2, a3, a4, a5]
  · have h : g ≤ (Cr * t + 2 * Cs * (R * x) + (4 * Cs + 2 * (Cr * Cs)) * x + ν / 50 +
        (4 * Cs + 2 * (Cr * Cs)) * y + Cr * K * w) * a := by
      have h1 := mul_le_mul_of_nonneg_left hN hν
      have h2 : 0 ≤ ν * a := by positivity
      linarith only [hg, hg', hz ((1 + R) * x + y) (by positivity), hr2, hCk, hrem, h1, h2]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ha)
    have a1 := mul_le_mul_of_nonneg_right c1 ht
    have a2 := mul_le_mul_of_nonneg_right (by linarith only [c2, hCs, hCC] : 2 * Cs ≤ C)
      (by positivity : 0 ≤ R * x)
    have a3 := mul_le_mul_of_nonneg_left hyW (by positivity : 0 ≤ 4 * Cs + 2 * (Cr * Cs))
    have a4 := mul_le_mul_of_nonneg_right c2 hx
    have a5 := mul_le_mul_of_nonneg_right c3 hw0
    linarith only [a1, a2, a3, a4, a5]

/-- The ratios of the comparators, from (e.bsD.eta) at three scales. -/
theorem ratio_bounds {P σ σ₁ σ₂ η : ℝ} (hσ : 0 < σ) (h1 : 0 < σ₁) (h2 : 0 < σ₂)
    (hη : 0 < η) (e0 : |P / σ - η| ≤ 1 / 100 * η) (e1 : |P / σ₁ - η| ≤ 1 / 100 * η)
    (e2 : |P / σ₂ - η| ≤ 1 / 100 * η) : |σ / σ₁ - 1| ≤ 1 / 16 ∧ σ₂ ≤ 2 * σ := by
  rw [abs_le] at e0 e1 e2
  have b0 : P / σ * σ = P := div_mul_cancel₀ _ hσ.ne'
  have b1 : P / σ₁ * σ₁ = P := div_mul_cancel₀ _ h1.ne'
  have b2 : P / σ₂ * σ₂ = P := div_mul_cancel₀ _ h2.ne'
  have l0 : 99 / 100 * η * σ ≤ P := by
    rw [← b0]; exact mul_le_mul_of_nonneg_right (by linarith only [e0.1]) hσ.le
  have u0 : P ≤ 101 / 100 * η * σ := by
    rw [← b0]; exact mul_le_mul_of_nonneg_right (by linarith only [e0.2]) hσ.le
  have l1 : 99 / 100 * η * σ₁ ≤ P := by
    rw [← b1]; exact mul_le_mul_of_nonneg_right (by linarith only [e1.1]) h1.le
  have u1 : P ≤ 101 / 100 * η * σ₁ := by
    rw [← b1]; exact mul_le_mul_of_nonneg_right (by linarith only [e1.2]) h1.le
  have l2 : 99 / 100 * η * σ₂ ≤ P := by
    rw [← b2]; exact mul_le_mul_of_nonneg_right (by linarith only [e2.1]) h2.le
  have f1 : 99 * σ₁ ≤ 101 * σ := le_of_mul_le_mul_left (by linarith only [l1, u0]) hη
  have f2 : 99 * σ ≤ 101 * σ₁ := le_of_mul_le_mul_left (by linarith only [l0, u1]) hη
  have f3 : 99 * σ₂ ≤ 101 * σ := le_of_mul_le_mul_left (by linarith only [l2, u0]) hη
  refine ⟨?_, by linarith only [f3, hσ]⟩
  rw [abs_le]
  constructor
  · have : 15 / 16 ≤ σ / σ₁ := by rw [le_div_iff₀ h1]; linarith only [f1, h1]
    linarith only [this]
  · have : σ / σ₁ ≤ 17 / 16 := by rw [div_le_iff₀ h1]; linarith only [f2, h1]
    linarith only [this]

/-- `γ_g = κ_d log 3 σ₀² / (D₀^d √c_*)`. -/
@[expose] noncomputable def gainRate (d : ℕ) (cstar σ₀sq : ℝ) : ℝ :=
  quadConst d * Real.log 3 * σ₀sq / ((spacing d : ℝ) ^ d * √cstar)

private theorem gain_eq (d : ℕ) (cstar b β γ : ℝ) (r₀ J L : ℕ) :
    (√cstar)⁻¹ * √γ * tiltGain d (β * b) r₀ J L = mainGain d (gainRate d cstar b) β r₀ J L γ := by
  rw [tiltGain, mainGain, gainRate]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The remainder after the response `ψ_c` is absorbed. -/
private theorem remainder_le {d : ℕ} [NeZero d] {r : ℤ} {u : Vec d → ℝ}
    {ell ψ ψ' ψc h : H1Function (cube (0 : Vec d) r)}
    (hu : MemLp u 2 (volume.restrict (cube (0 : Vec d) r)))
    (hψ : ∀ x, ψ.toFun x = ψ'.toFun x + ψc.toFun x) :
    (3 : ℝ) ^ (-r) * normalizedL2On (cube 0 r)
        (fun x ↦ u x - ell.toFun x - ψ'.toFun x - h.toFun x) ≤
      (3 : ℝ) ^ (-r) * normalizedL2On (cube 0 r)
        (fun x ↦ u x - ell.toFun x - ψ.toFun x - h.toFun x) +
      (3 : ℝ) ^ (-r) * normalizedL2On (cube 0 r) ψc.toFun := by
  have h1 := normalizedL2On_add_le (((hu.sub ell.memL2).sub ψ.memL2).sub h.memL2) ψc.memL2
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (congrArg _ ?_)) h1)
    (zpow_nonneg three_pos.le _)
  funext x
  simp only [Pi.sub_apply]
  linarith only [hψ x]

private theorem sqrt_scale_le (d : ℕ) {J L : ℕ} (hJ : 1 ≤ J) {γ t : ℝ} (ht : 0 ≤ t) :
    √(J * L * γ) ≤ volumeLoss d J * comparisonError L γ t ∧
      √(L * γ) ≤ comparisonError L γ t := by
  have h1 : √(L * γ) ≤ comparisonError L γ t := by
    rw [comparisonError]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨?_, h1⟩
  rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg J)]
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  exact mul_le_mul ((Real.sqrt_le_self_iff.2 (Or.inr hj)).trans (natCast_le_volumeLoss d J)) h1
    (Real.sqrt_nonneg _) (zero_le_one.trans (one_le_volumeLoss d J))

private theorem mainGain_nonneg {d : ℕ} (hd : 2 ≤ d) {cstar b β γ : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {r₀ J L : ℕ} (hJ : quadJ₀ d + 4 ≤ J) (hL : r₀ + quadM d + J + 2 ≤ L) :
    0 ≤ mainGain d (gainRate d cstar b) β r₀ J L γ := by
  have hJ' : (quadJ₀ d : ℝ) + 4 ≤ J := by exact_mod_cast hJ
  have hL' : (r₀ : ℝ) + quadM d + J + 2 ≤ L := by exact_mod_cast hL
  have h1 : 0 ≤ (J : ℝ) - quadJ₀ d - 2 := by linarith only [hJ']
  have h2 : 0 ≤ effLength d r₀ J L := by
    rw [effLength]
    linarith only [hL', Nat.cast_nonneg (α := ℝ) (quadJ₀ d)]
  have h3 := quadConst_pos hd
  have h4 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have h5 : 0 ≤ gainRate d cstar b := by rw [gainRate]; positivity
  rw [mainGain]
  positivity

/-- **One descent step (Step D6.1).** For `r ∈ [n, m-2]`, with `ξ_r` in the cone about `e₁` and
`t = d_r ≤ 1`, the inequalities (e.bsD.exc), (e.bsD.slope) and (e.bsD.gain) hold with `comparisonError` in
place of `Θ_r`, under the stated conditions on the amplitude and on the smallness of the errors. -/
theorem exists_descent_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (Csh Cfl Cerr : ℝ) (hCsh : 0 ≤ Csh) (hCfl : 0 ≤ Cfl)
    (hCerr : 0 ≤ Cerr) :
    ∃ (C γ₀ : ℝ) (J₁ : ℕ), 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      ∀ β : ℝ, 0 < β → β ≤ 1 / 4 → ∀ r₀ J L : ℕ,
      quadR₀ d ≤ r₀ → quadJ₀ d + 4 ≤ J → J₁ ≤ J → r₀ + quadM d + J + 2 ≤ L →
      ∀ Z : Finset (Fin d → ℤ),
      (∀ z, z ∈ Z ↔ siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      ∀ f : Vec d → Mat d, IsTiltMean M β Z f →
      ∀ (n m : ℤ) (ω : ℤ → ShellField d), GoodSample M ω f γ n m L J Csh Cfl Cerr →
      C * (√L * (3 : ℝ) ^ (6 * L + 6) * √γ) ≤ 1 → Cerr * √(L * γ) ≤ 1 →
      Cerr * (L * √L * √γ) ≤ 1 / 4 →
      ∀ u : H1Function (cube (0 : Vec d) m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube 0 m) u 0 →
      ∀ r, n ≤ r → r + 2 ≤ m →
      (∀ i ∈ ({r - 3 * (L : ℤ) - 3, r, r + 2} : Set ℤ),
        |(3 : ℝ) ^ (γ * (r : ℝ)) / sigmaBar M i - (√cstar)⁻¹ * √γ| ≤
          1 / 100 * ((√cstar)⁻¹ * √γ)) →
      let ξ := fun l ↦ originSlope l u.toFun
      let E := fun l ↦ affineExcessScaled l (cube 0 l) u.toFun
      let t := E (r + 2) / ξ r 0
      let μ := mainGain d (gainRate d cstar (integratedCovariance ρ hρ)) β r₀ J L γ
      0 < ξ r 0 → vecNorm (ξ r - ξ r 0 • basisVec 0) ≤ ξ r 0 / 4 → t ≤ 1 →
      E (r - J + 2) ≤ excCoeff d C β J L γ t * ξ r 0 ∧
      vecNorm (ξ (r - J) - ξ r) ≤ slopeCoeff d C β J L γ t * ξ r 0 ∧
      vecNorm (ξ (r - J) - (ξ r + μ • matVecMul (quadStrain d) (ξ r))) ≤
        gainCoeff d C β r₀ J L γ μ t * ξ r 0 := by
  obtain ⟨Cs, hCs, hresp⟩ := exists_total_response d hd cstar hcstar Csh Cfl Cerr hCsh hCfl
  obtain ⟨Cb, γ₁, hCb, hγ₁, hcomp⟩ := exists_sample_comparison d hd hcstar.1
  obtain ⟨Cr, k₀, hCr, hread⟩ := exists_descent_readout d
  obtain ⟨_, -, hcov⟩ := integratedCovariance_spec d hd
  set Ce := Cerr + Csh + Csh / Cr with hCe
  have hCdiv : 0 ≤ Csh / Cr := by positivity
  have hCe0 : 0 ≤ Ce := by positivity
  refine ⟨1 + Cr + 2 * Cs * (2 + Cr) + Cr * (Cb * Ce + 2 * Cs), min γ₁ (1 / 4), k₀ + 3, ?_,
    lt_min hγ₁ (by norm_num), min_le_right _ _, ?_⟩
  · have : 0 ≤ Cr + 2 * Cs * (2 + Cr) + Cr * (Cb * Ce + 2 * Cs) := by positivity
    linarith only [this]
  intro γ hγ hγ₀ M hM hRot ρ hρ β hβ hβ4 r₀ J L hr₀ hJ hJ₁ hL Z hZ f hf n m ω hgood hA hE1 hE2 u hu
    r hnr hrm hamp ξ E t μ ha hcone ht
  have hγ4 : γ ≤ 1 / 4 := hγ₀.trans (min_le_right _ _)
  obtain ⟨-, -, -, hcov0, -⟩ := hcov cstar hcstar γ hγ hγ4 M hM hRot
  have hμ : 0 ≤ μ := mainGain_nonneg hd hcov0 hβ.le hJ hL
  set a := ξ r 0 with hadef
  have hη : 0 < (√cstar)⁻¹ * √γ :=
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 hcstar.1)) (Real.sqrt_pos.2 hγ)
  have hamp0 := hamp _ (Or.inl rfl)
  obtain ⟨hr1, hr2⟩ := ratio_bounds (Annealed.sigmaBar M _).2 (Annealed.sigmaBar M _).2
    (Annealed.sigmaBar M _).2 hη hamp0 (hamp r (Or.inr (Or.inl rfl)))
    (hamp (r + 2) (Or.inr (Or.inr rfl)))
  have ht0 : 0 ≤ t := div_nonneg (affineExcessScaled_nonneg' _ _ _) ha.le
  have hX : t * a = E (r + 2) := div_mul_cancel₀ _ ha.ne'
  have hXa : E (r + 2) ≤ a := by rw [← hX]; exact mul_le_of_le_one_left ha.le ht
  -- the response, the comparison and the readout
  obtain ⟨ψ, ψ', ψc, q0, q1, q2, q3, q4, q5, q6, q7⟩ := hresp γ hγ hγ4 M hM hRot β hβ hβ4 r₀ J L hr₀
    hJ hL Z hZ f hf n m ω hgood r hnr (by omega) hamp0 (ξ r)
  rw [gain_eq, abs_of_nonneg hμ] at q7
  have hA' : Cb * (Csh * √L * (3 : ℝ) ^ (6 * L + 6) * √γ) ≤ 1 := by
    refine le_trans ?_ hA
    have e1 : Cr * (Cb * (Csh / Cr)) = Cb * Csh := by field_simp
    have e2 : Cb * Csh ≤ 1 + Cr + 2 * Cs * (2 + Cr) + Cr * (Cb * Ce + 2 * Cs) := by
      have e3 : 0 ≤ 1 + Cr + 2 * Cs * (2 + Cr) + Cr * (Cb * (Cerr + Csh) + 2 * Cs) := by positivity
      rw [hCe]
      linarith only [e1, e3]
    have := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ √L * (3 : ℝ) ^ (6 * L + 6) * √γ)
    linarith only [this]
  obtain ⟨ell, h, c, p1, p2, p3, p4⟩ := hcomp γ M hM (hγ₀.trans (min_le_left _ _)) L r m hrm ω
    hgood.lowerTail (Csh * √L) (by positivity) (hgood.shell_le hnr) hA'
    ((hgood.fine r hnr (by omega)).trans hE1) hr1 hr2 ((hgood.centered r hnr (by omega)).trans hE2)
    ((hgood.centered (r + 2) (by omega) hrm).trans hE2) u hu ha hcone hXa ψ q0
  have R := fun b ↦ hread r J hJ₁
    (u.restrict (cube_isDomain 0 (r + 2)).1 (compare_cube_mono 0 hrm)) ell ψ' h c (ξ r) b p1 p2 p3
  have hW := zero_le_one.trans (one_le_volumeLoss d J)
  obtain ⟨y1, y2⟩ := sqrt_scale_le d (J := J) (L := L) (by omega) (γ := γ) ht0
  have hmem : MemLp u.toFun 2 (volume.restrict (cube (0 : Vec d) r)) :=
    u.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono 0 (by omega)) le_rfl)
  have hN : vecNorm (ξ r) ≤ 5 / 4 * a := by
    have h1 := chain_vecNorm_add_le (ξ r - a • basisVec 0) (a • basisVec 0)
    have hb : vecNorm (basisVec (0 : Fin d)) = 1 := IntermittentField.extwo_vecNorm_single 0
    rw [sub_add_cancel, chain_vecNorm_smul, abs_of_pos ha, hb, mul_one] at h1
    linarith only [h1, hcone]
  -- the remainder
  set T := comparisonError L γ t with hT
  have hT0 : 0 ≤ T := (Real.sqrt_nonneg _).trans y2
  have hcr := remainder_le (ell := ell) (h := h) hmem q1
  have hεψ : Cs * √(L * γ) * vecNorm (ξ r) ≤ 2 * Cs * T * a := by
    have e1 : Cs * √(L * γ) * vecNorm (ξ r) ≤ Cs * T * (5 / 4 * a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left y2 hCs.le) hN (vecNorm_nonneg _) (by positivity)
    have e2 : 0 ≤ Cs * T * a := by positivity
    linarith only [e1, e2]
  have hεc : Cb * (homogErrorS (1 / 64) 1 0 r (coeffField M.nu (r - 3 * L - 3) ω)
      (sigmaBar M (r - 3 * L - 3)) + Csh * √L * (3 : ℝ) ^ (6 * L + 6) * √γ * t) * a ≤
        Cb * Ce * T * a := by
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    rw [mul_assoc Cb Ce T]
    refine mul_le_mul_of_nonneg_left ?_ hCb.le
    have e1 := hgood.fine r hnr (by omega)
    have e2 := mul_le_mul_of_nonneg_left y2 hCerr
    have e3 : Csh * √L * (3 : ℝ) ^ (6 * L + 6) * √γ * t ≤ Csh * T := by
      rw [hT, comparisonError]
      have : 0 ≤ Csh * √(L * γ) := by positivity
      linarith only [this]
    have e4 : 0 ≤ Csh / Cr * T := by positivity
    rw [hCe]
    linarith only [e1, e2, e3, e4]
  have hε := hcr.trans ((add_le_add (p4.trans hεc) (q2.trans hεψ)).trans_eq
    (by ring : _ = (Cb * Ce + 2 * Cs) * T * a))
  have hx : 0 ≤ growthScale β L γ := by rw [growthScale]; positivity
  have hrest : 0 ≤ β ^ 2 * J + ((3 : ℝ) ^ r₀)⁻¹ + (J : ℝ) ^ 2 / L + γ * J * (L + J) := by positivity
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have hi : ((3 : ℝ) ^ J)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨R1, R2⟩ := R 0
  obtain ⟨R3, -⟩ := R (μ • matVecMul (quadStrain d) (ξ r))
  simp only [add_zero, sub_zero] at R1
  rw [zpow_neg, zpow_natCast] at R2
  have R1' := R1.trans (add_le_add_left (add_le_add_left (add_le_add_right q5 _) _) _)
  have R3' := R3.trans (add_le_add_left (add_le_add_left (add_le_add_right q5 _) _) _)
  obtain ⟨w1, w2, w3⟩ := collect hCr.le hCb.le hCe0 hCs.le ha.le ht0 hx (Real.sqrt_nonneg _) hT0 hW hj
    hrest hμ (by positivity) hi y1 hN q3 q4 hε q6 q7
    (e := E (r - J + 2)) (s := vecNorm (ξ (r - J) - ξ r))
    (g := vecNorm (ξ (r - J) - (ξ r + μ • matVecMul (quadStrain d) (ξ r))))
    (by rw [hX]; exact R2) (by rw [hX]; exact R1')
    (by rw [hX]; exact R3')
  exact ⟨w1, w2, w3⟩

end QuenchedIntermittency.QuadrupoleGrowth
