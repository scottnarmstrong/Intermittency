module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.TiltedStep
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import IntermittentField.Propagation.Law.Scales
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockErrors
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.Cone
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.StepError
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.Thresholds
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.TiltBounds
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.TopStep

/-! # The induction over the tilted blocks and the slope on `U_*`

Section 11, Step 6f (`12-order.tex:348–362`): for a sample with the bounds of Step 6d, the slope of a solution
for `a_0` with the affine data `e₁` on a cube `y + □_0` grows at least by the factor
`exp((1 - ε') c_K √γ S L_act)` from the scale `0` to the last block, and the same holds on every concentric
cube `U_*` at a bounded distance below it, (e.ord6.top).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open QuenchedIntermittency.OrderBlock QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderLowerBlock

/-- **The induction over the blocks and the slope on `U_*`, (e.ord6.top).** The constants are chosen in
the order `r`, `δ`, `(L_s, J)`, `(ε, L_hom)`, `D_sp`, `L_act`, `γ`; the bounds of Step 6d are hypotheses on
the sample `ω`. The first conclusion is `a_0 ≥ (9/10) exp((1-ε') c_K √γ S L_act)` on `W_0^+`. The second
is the slope and the excess on the cubes `□_i`, `l_0 + 2 - P ≤ i ≤ l_0 + 2`. -/
theorem exists_tilted_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {Λ₀ Λ₁ ε' δ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁)
    (hε' : 0 < ε') (hε'₁ : ε' ≤ 1 / 4) (hδ₀ : 0 < δ₀) :
    ∃ g₁ r₁ : ℕ, Real.sqrt d ≤ 3 ^ r₁ ∧ ∀ r : ℕ, r₁ ≤ r → ∀ C : ℝ, 1 ≤ C →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), δ ≤ δ₁ →
    ∃ o₁ : ℕ, r + 3 ≤ o₁ ∧ ∃ J₁ : ℕ, 1 ≤ J₁ ∧ ∀ outer inner : ℤ, o₁ ≤ outer → J₁ ≤ inner →
    ∀ T : ℝ, 1 ≤ T → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ D₁ : ℕ, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
    ∀ L hom : ℤ, 1 ≤ L → L + D₁ ≤ hom → ∀ spacer : ℤ, outer + inner + hom + g₁ + 2 ≤ spacer →
    ∃ a₁ : ℕ, 1 ≤ a₁ ∧ ∀ act : ℤ, a₁ ≤ act → ∀ P : ℕ, ∃ γ₁ ϱ₁ : ℝ, 0 < γ₁ ∧ 0 < ϱ₁ ∧
    ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₁ → IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ count : ℕ, let G : BlockScales := ⟨act, outer, inner, hom, spacer, count⟩
    ∀ K ∈ Set.Icc Λ₀ Λ₁, ∀ mean : ℤ → ShellField d,
      (∀ k x i j, mean k x i j = ∫ ω, ω k x i j ∂shellTilt M cstar r 0 G.active K) →
    molecularRatio M.nu γ cstar (G.cutoff 1) ≤ ϱ₁ →
    ∀ (hv : ∀ j, G.innerScale j ≤ G.outerScale j) (n : ℤ), n ≤ G.outerScale 0 + 2 →
    ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      SampleBounds M C T ε L n 0 ω → SampleBounds M C T ε L n 1 ω →
      (∀ j ∈ Finset.Icc (1 : ℤ) G.count, BlockFluctuationBound M C
        (δ * (1 - δ) ^ ((G.outerScale j - G.cutoff j).toNat + r + 4))
        (b := G.cutoff j) (hv j) mean ω) →
    ∀ y : Vec d, cube (0 : Vec d) (-1) ⊆ cube y 0 → cube y 0 ⊆ cube 0 1 →
    ∀ u : H1Function (cube y 0), IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube y 0) u 0 →
      (∃ w : H10Function (cube y 0), w.toH1Function.toFun =ᵐ[volume.restrict (cube y 0)]
        fun x ↦ u.toFun x - vecDot (basisVec 0) x) →
    let gain := (1 - ε') * tiltedMean M cstar r K * Real.sqrt γ * (count * act)
    9 / 10 * Real.exp gain ≤ cubeSlope 0 (G.outerScale 0 + 2) u.toFun 0 ∧
      ∀ i : ℤ, i ≤ G.outerScale 0 + 2 → G.outerScale 0 + 2 ≤ i + P →
        1 / 2 * Real.exp gain ≤ vecNorm (cubeSlope 0 i u.toFun) ∧
          cubeExcess 0 i u.toFun ≤ δ₀ * vecNorm (cubeSlope 0 i u.toFun) := by
  obtain ⟨g₀, C₉, hC₉, hstep⟩ := exists_tilted_block_step d hd
  obtain ⟨C₀, hC₀, htop⟩ := exists_tilted_top d hd
  obtain ⟨Cd, hCd, hderiv⟩ := exists_abs_deriv_logMGF_le d cstar hcstar.1
  obtain ⟨c, hc, r₂, hlow⟩ := exists_deriv_logMGF_ge d cstar hcstar.1 hΛ₀ hΛ
  have hC₉0 : 0 < C₉ := zero_lt_one.trans_le hC₉
  have hΛ₁ : 0 < Λ₁ := hΛ₀.trans_le hΛ
  -- the constants `δ_ind` and `κ`
  set δi : ℝ := ε' / (16 * C₉) with hδi
  have hδi0 : 0 < δi := by positivity
  have hδiC : C₉ * δi = ε' / 16 := by rw [hδi]; field_simp
  have hδiε : δi ≤ ε' / 16 := hδiC ▸ le_mul_of_one_le_left hδi0.le hC₉
  set κ : ℝ := δi * c / 18 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨r₁, hr₁, hstep⟩ := hstep cstar hcstar Λ₁ κ hΛ₁.le hκ0
  obtain ⟨g₂, hg₂⟩ := exists_mul_rpow_neg_le C₉ (c := 1 / 4) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨g₀ + g₂, max r₁ r₂, hr₁.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)),
    fun r hr C hC ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hstep⟩ := hstep r (by omega) C hC
  refine ⟨δ₁, hδ₁, fun δ hδ hδ' ↦ ?_⟩
  obtain ⟨o₁, ho₁, J₁, hJ₁, hstep⟩ := hstep δ hδ hδ'
  refine ⟨o₁, ho₁, J₁, hJ₁, fun outer inner ho hi T hT ↦ ?_⟩
  obtain ⟨ε₁, hε₁, D₁, hstep⟩ := hstep outer inner ho hi T hT
  refine ⟨ε₁, hε₁, D₁, fun ε hε L hom hL hh spacer hs ↦ ?_⟩
  obtain ⟨a₂, hstep⟩ := hstep ε hε L hom hL hh spacer (by omega)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨a₃, ha₃⟩ := exists_nat_ge (C₀ * (C * T ^ 2) / (δi * c / 2))
  refine ⟨a₂ + a₃ + 1, by omega, fun act hact P ↦ ?_⟩
  obtain ⟨γ₂, ϱ₂, hγ₂, hϱ₂, hstep⟩ := hstep act (by omega)
  obtain ⟨γ₃, ϱ₃, hγ₃, hϱ₃, hamp⟩ := exists_blockAmplitude d hd cstar hcstar
    (by positivity : 0 < ε' / 8) (act + inner + hom).toNat
  set V : ℝ := 14 * ((3 : ℝ) ^ (d + 1)) ^ P with hV
  have hV0 : 0 < V := by positivity
  obtain ⟨γ₄, hγ₄, h4⟩ := exists_mul_sqrt_le (C₀ * (C * T ^ 2)) (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨γ₅, hγ₅, h5⟩ := exists_mul_sqrt_le (Cd * (1 + Λ₁) ^ 2 * act)
    (by positivity : 0 < min (ε' / 2) (min (1 / 3 / V) (δ₀ / 2 / V)))
  refine ⟨min (min γ₂ γ₃) (min γ₄ γ₅), min ϱ₂ ϱ₃, by positivity, by positivity, ?_⟩
  intro γ M hγ hγ' hM hR count G K hK mean hmean hmol hv n hn ω hω hS₀ hS₁ hfl y hy hy' u hu hbc gain
  simp only [le_min_iff] at hγ' hmol
  obtain ⟨⟨hg2, hg3⟩, hg4, hg5⟩ := hγ'
  have hg : M.gamma = γ := hM.1
  have hsq := Real.sqrt_pos.2 hγ
  have hact0 : (0 : ℝ) < act := by exact_mod_cast (show 0 < act by omega)
  have hP0 : 0 ≤ G.period := by change 0 ≤ act + spacer; omega
  -- the size of `X = c_K x_*`
  have hmod : IsModelZeroShellLaw cstar (ShellField.zeroShellLaw M.P) :=
    ⟨hcstar, M, hg.symm ▸ hM, hR, rfl⟩
  set v := tiltedMean M cstar r K with hvK
  have hcv : c ≤ v := hlow _ hmod r (by omega) K hK
  have hv0 : 0 < v := hc.trans_le hcv
  have hK0 : 0 ≤ K := hΛ₀.le.trans hK.1
  have hvC : v ≤ Cd * (1 + Λ₁) ^ 2 := by
    refine (le_abs_self _).trans ((hderiv _ hmod r K hK0).trans ?_)
    have := hK.2
    gcongr
  set x : ℝ := act * Real.sqrt γ with hx
  have hx0 : 0 < x := by positivity
  set X : ℝ := v * x with hX
  have hX0 : 0 < X := by positivity
  have hXs : X ≤ min (ε' / 2) (min (1 / 3 / V) (δ₀ / 2 / V)) := by
    refine le_trans ?_ (h5 γ hg5)
    have := mul_le_mul_of_nonneg_right hvC hx0.le
    rw [hX, mul_assoc _ (act : ℝ)]
    exact this
  simp only [le_min_iff] at hXs
  obtain ⟨hX1, hX2, hX3⟩ := hXs
  have hδi1 : δi ≤ 1 := by linarith only [hδiε, hε'₁]
  have hcx : c * x ≤ X := mul_le_mul_of_nonneg_right hcv hx0.le
  have hRX : 9 / 4 * (κ * x) ≤ δi * X / 8 := by
    have := mul_le_mul_of_nonneg_left hcx hδi0.le
    rw [hκ]
    linarith only [this]
  -- the observations
  have hsubj (j : ℤ) (hj : j ≤ count) : G.outerScale j + 2 ≤ -1 := by
    have h1 := G.outerScale_mono hP0 hj
    have h2 : G.outerScale count + 2 = -1 := G.outerScale_count
    omega
  let w := u.restrict (cube_isDomain (0 : Vec d) (-1)).1 hy
  have hw := isDivFormWeakSolutionOn_restrict (cube_isDomain (0 : Vec d) (-1)).1 hy hu
  let ξ : ℕ → Vec d := fun j ↦ cubeSlope 0 (G.outerScale j + 2) u.toFun
  let E : ℕ → ℝ := fun j ↦ cubeExcess 0 (G.outerScale j + 2) u.toFun
  have hE0 (j : ℕ) : 0 ≤ E j := cubeExcess_nonneg _ _ _
  have he : vecNorm (basisVec (0 : Fin d)) = 1 := by
    apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec, one_pow]
  -- the top
  have htop' : vecNorm (ξ count - basisVec 0) + E count ≤ min (1 / 10) (δi * X / 2) := by
    have h1 := h4 γ hg4
    have h2 := htop M C T ε L n ω hC0 (by rw [hg]; linarith only [h1])
      (by have := hsubj 0 (by omega); omega) hS₁ y hy hy' (basisVec 0) he u hu hbc
    rw [hg] at h2
    have h3 : vecNorm (ξ count - basisVec 0) + E count ≤ C₀ * (C * T ^ 2) * Real.sqrt γ := by
      change vecNorm (cubeSlope 0 (G.outerScale count + 2) u.toFun - _) +
        cubeExcess 0 (G.outerScale count + 2) u.toFun ≤ _
      rw [G.outerScale_count,
        cubeSlope_eq (u.memL2.mono_measure (Measure.restrict_mono hy le_rfl))]
      exact h2
    refine le_min (h3.trans h1) (h3.trans ?_)
    have h4 := (div_le_iff₀ (by positivity)).1 (ha₃.trans
      (by exact_mod_cast (show (a₃ : ℤ) ≤ act by omega) : (a₃ : ℝ) ≤ act))
    have h5 := mul_le_mul_of_nonneg_right h4 hsq.le
    have h6 := mul_le_mul_of_nonneg_left hcx hδi0.le
    rw [hx] at h6
    linarith only [h5, h6]
  -- the amplitudes and the steps
  have hmolj (j : ℤ) (hj : 1 ≤ j) :
      molecularRatio M.nu γ cstar (G.cutoff j) ≤ molecularRatio M.nu γ cstar (G.cutoff 1) := by
    refine pglaw_molecular_anti M.nu hγ hcstar.1 ?_
    have h1 := G.outerScale_mono hP0 hj
    have h2 := G.outerScale_sub_cutoff j
    have h3 := G.outerScale_sub_cutoff 1
    omega
  have hcc : Real.sqrt cstar * cstar ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hcstar.1, add_neg_cancel, Real.rpow_zero]
  have hη (j : ℕ) (hj : j < count) :
      (1 - ε' / 8) * X ≤ blockAmplitude M G ((j : ℤ) + 1) * (Real.sqrt cstar * v) ∧
        blockAmplitude M G ((j : ℤ) + 1) * (Real.sqrt cstar * v) ≤ 1 := by
    obtain ⟨h1, h2⟩ := hamp γ M hγ hg3 hM hR G (by change 0 ≤ act; omega)
      (by change 0 ≤ inner; omega) (by change 0 ≤ hom; omega)
      (by change act + inner + hom ≤ _; rw [Int.toNat_of_nonneg (by omega)]) ((j : ℤ) + 1)
      ((hmolj _ (by omega)).trans hmol.2)
    have h0 : 0 ≤ Real.sqrt cstar * v := by positivity
    have h3 (t : ℝ) : t * (cstar ^ (-(1 / 2 : ℝ)) * x) * (Real.sqrt cstar * v) = t * X := by
      rw [hX]
      linear_combination (t * x * v) * hcc
    refine ⟨(h3 _).symm.trans_le (mul_le_mul_of_nonneg_right h1 h0),
      (mul_le_mul_of_nonneg_right h2 h0).trans ((h3 _).trans_le ?_)⟩
    have h4 := mul_le_mul_of_nonneg_left hX1 (by positivity : 0 ≤ 1 + ε' / 8)
    refine h4.trans ?_
    have h5 := mul_le_mul_of_nonneg_left hε'₁ hε'.le
    linarith only [h5, hε'₁]
  set q : ℝ := (3 : ℝ) ^ (-(((spacer : ℝ) - outer - inner - 1) / 4)) with hq
  have hqC : C₉ * q ≤ 1 / 4 := by
    have h1 := hg₂ ((spacer : ℝ) - outer - inner - 1) (by
      have : (g₂ : ℤ) ≤ spacer - outer - inner - 1 := by omega
      exact_mod_cast this)
    rwa [one_div_mul_eq_div] at h1
  have hblock (j : ℕ) (hj : j < count) (ha : 0 < ξ (j + 1) 0)
      (hcone : vecNorm (ξ (j + 1) - ξ (j + 1) 0 • basisVec 0) ≤ ξ (j + 1) 0 / 4)
      (hEj : E (j + 1) ≤ δi * X * ξ (j + 1) 0) :
      vecNorm (ξ j - (ξ (j + 1) + blockAmplitude M G ((j : ℤ) + 1) •
        matVecMul (tiltedStrainMatrix d cstar v) (ξ (j + 1)))) ≤
          C₉ * E (j + 1) + 9 / 4 * (κ * x) * ξ (j + 1) 0 ∧
        E j ≤ C₉ * q * E (j + 1) + 9 / 4 * (κ * x) * ξ (j + 1) 0 := by
    have hjm : (j : ℤ) + 1 ∈ Finset.Icc (1 : ℤ) G.count :=
      Finset.mem_Icc.2 ⟨by omega, by change (j : ℤ) + 1 ≤ count; omega⟩
    have hs := hstep γ M hγ hg2 hM hR count K ⟨hK0, hK.2⟩ mean hmean ((j : ℤ) + 1) hjm
      ((hmolj _ (by omega)).trans hmol.1) (hv _) n
      (by rw [add_sub_cancel_right]
          exact hn.trans (add_le_add_left (G.outerScale_mono hP0 (by omega)) 2))
      ω hω hS₀ (hfl _ hjm) (-1) (hsubj _ (by omega)) w hw
    rw [add_sub_cancel_right] at hs
    have hEa : E (j + 1) ≤ ξ (j + 1) 0 := by
      refine hEj.trans (mul_le_of_le_one_left ha.le ?_)
      exact (mul_le_of_le_one_left hX0.le hδi1).trans (by linarith only [hX1, hε'₁])
    have hcerr := cone_error_le (by positivity : 0 ≤ κ * x) ha hcone hEa
    exact ⟨hs.1.trans (add_le_add_right hcerr _), hs.2.trans (add_le_add_right hcerr _)⟩
  have hind := tilted_block_induction hd (q := q) hε' hε'₁ hX0 hX1 hC₉0.le (Real.rpow_nonneg three_pos.le _)
    hqC hδi0 hδiC.le hRX (hRX.trans (by
      have := mul_le_mul_of_nonneg_right (hδiε.trans (by linarith only [hε'] : ε' / 16 ≤ ε')) hX0.le
      linarith only [this])) count ξ E (fun j ↦ blockAmplitude M G (j : ℤ))
    (by exact_mod_cast hη) (hE0 _) htop' (by exact_mod_cast hblock) 0 (Nat.zero_le _)
  obtain ⟨hgain, ha0, -, hEz⟩ := hind
  have hgeq : (1 - ε') * X * ((count - 0 : ℕ) : ℝ) = gain := by
    rw [Nat.sub_zero, hX, hx]; change _ = (1 - ε') * v * Real.sqrt γ * (count * act); ring
  rw [hgeq] at hgain
  refine ⟨hgain, fun i hi hiP ↦ ?_⟩
  -- the slope on the smaller cube
  obtain ⟨m, hm⟩ : ∃ m : ℕ, G.outerScale 0 + 2 = i + m :=
    ⟨(G.outerScale 0 + 2 - i).toNat, by omega⟩
  have hL : MemLp u.toFun 2 (volume.restrict (cube (0 : Vec d) (G.outerScale 0 + 2))) :=
    u.memL2.mono_measure (Measure.restrict_mono
      ((compare_cube_mono 0 (hsubj 0 (by omega))).trans hy) le_rfl)
  have hmP : ((3 : ℝ) ^ (d + 1)) ^ m ≤ ((3 : ℝ) ^ (d + 1)) ^ P :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
  have hEz0 := hE0 0
  have h1 := mul_le_mul_of_nonneg_right hmP hEz0
  have h2 : 0 ≤ ((3 : ℝ) ^ (d + 1)) ^ m * E 0 := by positivity
  have h3 (t : ℝ) (ht : X ≤ t / V) : V * (δi * X) ≤ t := by
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hX0.le hδi1) hV0.le).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hV0).1 ht
  exact slope_of_smaller_cube (ξ := ξ 0) (E₀ := E 0) hV0.le hδ₀ ha0 hgain hEz
    ((cubeSlope_child_le hm hL).trans (by
      change 14 * (_ * E 0) ≤ _
      rw [hV]; linarith only [h1]))
    ((cubeExcess_child_le hm hL).trans (by
      change _ * E 0 ≤ _
      rw [hV]; linarith only [h1, h2])) (h3 _ hX2) (h3 _ hX3)

end QuenchedIntermittency.OrderLowerBlock
