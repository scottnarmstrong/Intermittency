module

public import AnomalousScaling.TwoLevel.B12.SlopePairingSplit
public import AnomalousScaling.TwoLevel.Defs.Config
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.TwoLevel.B12.DipoleCellBudgets
import AnomalousScaling.TwoLevel.B12.LowerBandMoments
import AnomalousScaling.TwoLevel.B12.UpperBandForcing
import AnomalousScaling.TwoLevel.B12.UpperFitBandMoment
import AnomalousScaling.Root.Defs.Sigma
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Algsuperdiff.Section5.Support.Translation
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# Moments of the entries of the linear slope

The upper fit, dipole difference, and mixed dipole terms give the three
contributions of AZ 09:506–526.
-/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open AnomalousScaling.Root AnomalousScaling.SubGaussian
open scoped ENNReal Real Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem eLpNorm'_sub_scaled_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hZ : AEStronglyMeasurable Z μ) {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) :
    eLpNorm' (fun ω ↦ X ω - t * (Y ω + Z ω)) q μ ≤
      eLpNorm' X q μ + ENNReal.ofReal t * (eLpNorm' Y q μ + eLpNorm' Z q μ) := by
  let W := t • (Y + Z)
  have hW : AEStronglyMeasurable W μ := (hY.add hZ).const_smul t
  change eLpNorm' (X + -W) q μ ≤ _
  refine (eLpNorm'_add_le hX hW.neg hq).trans ?_
  rw [eLpNorm'_neg]
  have hw := (eLpNorm'_const_smul_le (c := t) (f := Y + Z) (μ := μ)
    (zero_lt_one.trans_le hq)).trans (mul_le_mul_right (eLpNorm'_add_le hY hZ hq) _)
  rw [Real.enorm_of_nonneg ht] at hw
  exact add_le_add_right hw _

private theorem twoLevel_sigma_scale_bound (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) (N : ℕ) :
    ∃ S γ₀ : ℝ, 0 < S ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (h : ℕ), γ * h ≤ 1 →
      ∀ l k : ℤ, k - l ≤ (N : ℤ) * h →
        (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * k) ≤ S * √γ := by
  obtain ⟨_, γ₀, _, hγ₀, h⟩ := sigmaBar_root_bounds d hcstar
  refine ⟨2 * (√cstar)⁻¹ * (3 : ℝ) ^ (N : ℝ), γ₀, by positivity, hγ₀, ?_⟩
  intro M γ hM hγ h' hh l k hgap
  have hγp : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hσ := (h M hM.2.1 (hM.1.symm ▸ hγ) l l le_rfl).1
  rw [hM.1] at hσ
  have hk : (k : ℝ) - l ≤ (N : ℝ) * h' := by exact_mod_cast hgap
  have hb : (3 : ℝ) ^ (γ * ((k : ℝ) - l)) ≤ (3 : ℝ) ^ (N : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    exact (mul_le_mul_of_nonneg_left hk hγp.le).trans (by
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)).trans_eq (mul_one _))
  change (↑(Annealed.sigmaBar M l) : ℝ)⁻¹ * _ ≤ _
  rw [show γ * (k : ℝ) = γ * (l : ℝ) + γ * ((k : ℝ) - l) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← mul_assoc]
  exact (mul_le_mul hσ hb (by positivity) (by positivity)).trans_eq (by ring)

private theorem twoLevel_cell_sqrt_le {B C a : ℝ} (hB : B ≤ C * a ^ 2)
    (hC : 0 ≤ C) (ha : 0 ≤ a) : √B ≤ √C * a := by
  simpa only [Real.sqrt_mul hC, Real.sqrt_sq ha] using Real.sqrt_le_sqrt hB

/-- Entrywise moments, before applying the restriction `q γ h⁴ ≤ 1`. -/
theorem exists_eLpNorm'_twoLinearSlope_entry_le (d J0 N : ℕ) [NeZero d] {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (h h₃ : ℕ), 3 ≤ h → γ * h ≤ 1 →
      ∀ {n L' L m : ℤ} (hs : IsTwoScales n h J0 N h₃ L' L m) (i : pairIndex d n L' L m)
        (r s : Fin d) (q : ℝ), 2 ≤ q →
      let X (ω : ℤ → ShellField d) := twoLinearSlope M hs.order (L' - h₃) i ω r s
      AEStronglyMeasurable X M.P.toMeasure ∧
        eLpNorm' X q M.P.toMeasure ≤ ENNReal.ofReal (C * (√(q * γ) + q * γ * (h : ℝ) ^ 2)) := by
  obtain ⟨S, γ₀, hS, hγ₀, hscale⟩ := twoLevel_sigma_scale_bound d hcstar N
  obtain ⟨K, hK, hupper⟩ := exists_psi2Norm_upperTheta_sum_apply_le d
  obtain ⟨P, hP, hforce⟩ := exists_eLpNorm'_upperBandForcing_le d
  obtain ⟨Q, hQ, hlower⟩ := exists_eLpNorm'_twoLevel_lowerBandPairing_le d
  obtain ⟨E, hE, hdiff⟩ := azDipole_child_difference_energy d
  obtain ⟨D, hD, hparent⟩ := exists_twoLevel_parentDipole_cellBudget d
  let A := P * S * √(N : ℝ)
  let B := Q * √(2 * E) * S
  let H := Q * √D * (1 + (N : ℝ)) ^ 2 * S
  let C := 1 + 2 * K * S + B * d + (B + H) * A
  refine ⟨C, γ₀, by dsimp only [C, A, B, H]; positivity, hγ₀, ?_⟩
  intro M γ hM hγ₀' h h₃ hh hgamh n L' L m hs i r s q hq X
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hq1 : 1 ≤ q := by linarith
  let c : ℤ := L' - h₃
  have hLL := hs.1
  have hLm := hs.2.1
  have hc : c ≤ L := by dsimp only [c]; omega
  have hLc : L - c ≤ (N : ℤ) * h := by
    have hh := hs.2.2.2.2.2.2.2.2
    dsimp only [c]
    omega
  have hmL : m - L ≤ (N : ℤ) * h := by
    have hh := hs.2.2.2.2.2.2.2.2
    dsimp only [c] at hc
    omega
  have hgap : L' + 3 ≤ L := by
    have hg := hs.2.2.2.2.1
    omega
  let U := openCubeSet (originCube d m)
  let b := latticePt n (0 : Fin d → ℤ)
  let y := latticePt n i.1.1
  let z := latticePt n i.1.2
  let W := cube y L
  let V := cube z L'
  let I := cube y (L - 2)
  have hU : cube b m = U := by simp only [b, twoLevel_latticePt_zero, U, cube, zero_vadd]
  have hVW : V ⊆ W := (subcube_subset_cube le_rfl hs.order.2.1 i.2.2).2.1
  have hWU' : W ⊆ cube b m :=
    (subcube_subset_cube (x := 0) le_rfl hs.order.2.2 (by simpa using i.2.1)).2.1
  have hWU : W ⊆ U := hWU' |>.trans hU.subset
  have hI := subcube_subset_cube (x := 0) (k := L) (k' := L - 2) (by omega) hs.order.2.2
    (by simpa using i.2.1)
  have hIU : I ⊆ cube b m := hI.2.1
  have hIm : MeasurableSet I := hI.1
  have hI0 : 0 < volume I := hI.2.2
  have hctr := twoLevel_pairIndex_centre_bounds hs.2.1 i
  have he : vecNormSq (basisVec r : Vec d) = 1 := by simp [vecNormSq, vecDot, basisVec_apply]
  have hΦ (a : Fin d) := exists_twoLevel_dipole (hVW.trans hWU') (basisVec a)
  choose φ hφ using hΦ
  obtain ⟨φ₁, hφ₁⟩ := exists_twoLevel_dipole hVW (basisVec r)
  let w := φ r - h10ExtendToSuperset φ₁ (cube_isDomain y L).1.measurableSet hWU'
  let g := (φ r).toH1Function.grad
  let g₀ := w.toH1Function.grad
  let F (ω : ℤ → ShellField d) (x : Vec d) := matVecMul (upperBandGradient M b L m ω x) (basisVec s)
  let T (ω : ℤ → ShellField d) := matVecMul (volumeAverageMat I (upperBandGradient M b L m ω)) (basisVec s)
  let F₀ (p : (ℤ → ShellField d) × Vec d) := basisVec s + T p.1
  let F₁ (p : (ℤ → ShellField d) × Vec d) := F p.1 p.2 - T p.1
  let Y (ω : ℤ → ShellField d) := ∑ k ∈ Finset.Ioc L m,
    upperShellTheta (sigmaBar M L) (cube_isDomain b m) I
      (fun a ↦ (φ a).toH1Function.grad) (ω k) r s
  let Z₀ (ω : ℤ → ShellField d) := ∑ k ∈ Finset.Ioc c L,
    ∫ x in U, vecDot (g₀ x) (matVecMul (ω k x) (F₀ (ω, x)))
  let Z₁ (ω : ℤ → ShellField d) := ∑ k ∈ Finset.Ioc c L,
    ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F₁ (ω, x)))
  let μ := M.P.toMeasure
  have hsplit := twoLinearSlope_entry_ae_eq_three_pairings M hs.order c hc i r s
  have hX : X =ᵐ[μ] fun ω ↦ Y ω - (sigmaBar M c)⁻¹ * (Z₀ ω + Z₁ ω) :=
    by
      filter_upwards [hsplit φ φ₁ hφ hφ₁] with ω hω
      dsimp only [X, Y, Z₀, Z₁, g₀, g, F₀, F₁, F, T]
      rw [← hU]
      exact hω
  have hσc := (Annealed.sigmaBar M c).2
  have hσL := (Annealed.sigmaBar M L).2
  have hsci : 0 ≤ (sigmaBar M c)⁻¹ := inv_nonneg.2 hσc.le
  have hscaleL := hscale M γ hM hγ₀' h hgamh L m hmL
  have hscalec := hscale M γ hM hγ₀' h hgamh c L hLc
  have hlen : √((m - L : ℤ) : ℝ) ≤ √(N : ℝ) * √(h : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hmL)
  have hforce' := hforce M γ cstar hM b L m hs.order.2.2 I hIm hIU hI0 q hq1 s
  have hA : P * √q * (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m) * √((m - L : ℤ) : ℝ) ≤
      A * √q * √γ * √h := by
    calc
      _ = P * √q * ((sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m)) * √((m - L : ℤ) : ℝ) := by ring
      _ ≤ P * √q * (S * √γ) * (√(N : ℝ) * √h) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hscaleL (by positivity)) hlen (by positivity) (by positivity)
      _ = _ := by dsimp only [A]; ring
  obtain ⟨hm₀, hm₁, hL₀, hL₁⟩ := twoLevel_upperBandForcing_measurable_memLp M b L m I s
  simp only [hU] at hL₀ hL₁
  have hF₀ (x : Vec d) (_hx : x ∈ U) :
      eLpNorm' (fun ω ↦ vecNorm (F₀ (ω, x))) q μ ≤ ENNReal.ofReal ((d : ℝ) + A * √q * √γ * √h) :=
    hforce'.1.trans (ENNReal.ofReal_le_ofReal (add_le_add_right hA _))
  have hF₁ (x : Vec d) (hx : x ∈ U) :
      eLpNorm' (fun ω ↦ vecNorm (F₁ (ω, x))) q μ ≤ ENNReal.ofReal (A * √q * √γ * √h) :=
    (hforce'.2 x (hU.symm ▸ hx)).trans (ENNReal.ofReal_le_ofReal hA)
  have hY₀ := hupper M γ cstar hM b y z m L L' hVW hWU'
  have hYp : psi2Norm Y μ ≤ ENNReal.ofReal (K * (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m)) :=
    hY₀ φ hφ (sigmaBar M L) hσL r s
  have hYm : AEStronglyMeasurable Y μ := by
    refine (Finset.measurable_fun_sum _ fun k _ ↦ ?_).aestronglyMeasurable
    have hh (a : Fin d) : AEStronglyMeasurable ((φ a).toH1Function.grad) (volume.restrict (cube b m)) :=
      (φ a).toH1Function.grad_memVectorL2.aestronglyMeasurable
    exact (measurable_upperShellTheta_apply (cube_isDomain b m) hIm hIU hI0 (sigmaBar M L)
      hh r s).comp (measurable_pi_apply k)
  have hY : eLpNorm' Y q μ ≤ ENNReal.ofReal (2 * K * S * (√q * √γ)) := by
    refine (eLpNorm'_le_psi2Norm hq1).trans ((mul_le_mul_right hYp _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 2 * √q * K * ((sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * m)) := by ring
      _ ≤ 2 * √q * K * (S * √γ) := mul_le_mul_of_nonneg_left hscaleL (by positivity)
      _ = _ := by ring
  have hgL : MemVectorL2 U g := hU ▸ (φ r).toH1Function.grad_memVectorL2
  have hg₀L : MemVectorL2 U g₀ := hU ▸ w.toH1Function.grad_memVectorL2
  obtain ⟨hZ₀m, hZ₀⟩ := hlower M γ cstar hM c L m hs.order.2.2 g₀ hg₀L
    F₀ hm₀ hL₀ q hq _ hF₀
  obtain ⟨hZ₁m, hZ₁⟩ := hlower M γ cstar hM c L m hs.order.2.2 g hgL
    F₁ hm₁ hL₁ q hq _ hF₁
  let mass (f : Vec d → Vec d) := ∑ k ∈ Finset.Ioc c L, ((3 : ℝ) ^ (γ * k)) ^ 2 *
    ∑ a ∈ (descendantsAtScale (originCube d m) k).image TriadicCube.index,
      (∫ x in openCubeSet (⟨k, a⟩ : TriadicCube d), vecNorm (f x)) ^ 2
  let φU := castH10 hU (φ r)
  have hφU (v : H10Function U) :
      ∫ x in U, vecDot (φU.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in V, 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * L')) * vecDot (basisVec r) (x - z) * v x := by
    simpa only [hU, φU, castH10_grad, castH10_toFun] using hφ r (castH10 hU.symm v)
  have henergy := hdiff L' L m hgap y z hctr.2 hWU (basisVec r) he φU φ₁ hφU hφ₁
  let wU := φU - h10ExtendToSuperset φ₁ (cube_isDomain y L).1.measurableSet hWU
  have hwGrad (x : Vec d) : wU.toH1Function.grad x = w.toH1Function.grad x := by
    change ((φU.toH1Function - (h10ExtendToSuperset φ₁ _ hWU).toH1Function).grad x) =
      ((φ r).toH1Function - (h10ExtendToSuperset φ₁ _ hWU').toH1Function).grad x
    simp only [φU, H1Function.sub_grad, h10ExtendToSuperset_grad, castH10_grad]
  change ∫ x in U, vecNormSq (wU.toH1Function.grad x) ≤ _ at henergy
  simp only [hwGrad] at henergy
  have hn (x : Vec d) : vecNorm (g₀ x) = √(vecNormSq (w.toH1Function.grad x)) :=
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.vecNorm_eq_sqrt_vecNormSq _
  have hnL : MemLp (fun x ↦ vecNorm (g₀ x)) 2 (volume.restrict U) := by
    simp only [hn]
    exact hU ▸ azDipole_memLp_norm w.toH1Function
  have hnE : ∫ x in U, vecNorm (g₀ x) ^ 2 ≤ E * (3 : ℝ) ^ (-((d : ℤ) * L)) := by
    simpa only [hn, Real.sq_sqrt (vecNormSq_nonneg _)] using henergy
  have hmass₀ : √(mass g₀) ≤ √(2 * E) * (3 : ℝ) ^ (γ * L) :=
    twoLevel_cell_sqrt_le (twoLevel_parentGrid_weighted_sq_integral_le hs.order.2.2 hγ.le hE.le hnL hnE)
      (by positivity) (by positivity)
  have hpm := hparent (by omega) hs.order.2.1 (by omega)
    hctr.1 he φU hφU hγ.le c
  simp only [φU, castH10_grad] at hpm
  have hlN : (1 + (L - L' : ℝ)) ≤ (1 + (N : ℝ)) * h := by
    have hspan := hs.2.2.2.2.2.2.2.2
    have hi' : L - L' ≤ (N : ℤ) * h := by omega
    have hr : (L : ℝ) - L' ≤ (N : ℝ) * h := by exact_mod_cast hi'
    nlinarith only [hr, hh1]
  have hmass₁ : √(mass g) ≤ √D * (3 : ℝ) ^ (γ * L) * (1 + (N : ℝ)) ^ 2 * (h : ℝ) * √h := by
    have hC : 0 ≤ (1 + (N : ℝ)) := by positivity
    have h1 := (Real.sqrt_le_sqrt hpm).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        have hh : (L' : ℝ) ≤ L := by exact_mod_cast hs.order.2.1
        linarith) hlN 3) (by positivity)))
    rw [Real.sqrt_mul (by positivity : 0 ≤ D * ((3 : ℝ) ^ (γ * L)) ^ 2),
      Real.sqrt_mul hD.le, Real.sqrt_sq (by positivity), pow_succ _ 2,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hC] at h1
    have hhN : √(1 + (N : ℝ)) ≤ 1 + (N : ℝ) := Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_right (Nat.cast_nonneg N)))
    refine h1.trans ?_
    calc
      _ ≤ √D * (3 : ℝ) ^ (γ * L) * (((1 + (N : ℝ)) * h) * ((1 + (N : ℝ)) * √h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hhN (Real.sqrt_nonneg _)) (by positivity)) (by positivity)
      _ = _ := by ring
  have hZ₀' : ENNReal.ofReal ((sigmaBar M c)⁻¹) * eLpNorm' Z₀ q μ ≤
      ENNReal.ofReal (B * (√q * √γ) * ((d : ℝ) + A * √q * √γ * √h)) := by
    refine (mul_le_mul_right hZ₀ _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (sigmaBar M c)⁻¹ * (Q * √q * (√(2 * E) * (3 : ℝ) ^ (γ * L))) *
          ((d : ℝ) + A * √q * √γ * √h) := by
        change (sigmaBar M c)⁻¹ * ((Q * √q * √(mass g₀)) * ((d : ℝ) + A * √q * √γ * √h)) ≤ _
        rw [← mul_assoc ((sigmaBar M c)⁻¹)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass₀
            (show 0 ≤ Q * √q by positivity)) hsci)
          (show 0 ≤ ((d : ℝ) + A * √q * √γ * √h) by positivity)
      _ = Q * √(2 * E) * √q * ((sigmaBar M c)⁻¹ * (3 : ℝ) ^ (γ * L)) *
          ((d : ℝ) + A * √q * √γ * √h) := by ring
      _ ≤ Q * √(2 * E) * √q * (S * √γ) * ((d : ℝ) + A * √q * √γ * √h) := by gcongr
      _ = _ := by dsimp only [B]; ring
  have hZ₁' : ENNReal.ofReal ((sigmaBar M c)⁻¹) * eLpNorm' Z₁ q μ ≤
      ENNReal.ofReal (H * A * (q * γ * (h : ℝ) ^ 2)) := by
    refine (mul_le_mul_right hZ₁ _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (sigmaBar M c)⁻¹ * (Q * √q * (√D * (3 : ℝ) ^ (γ * L) * (1 + (N : ℝ)) ^ 2 * (h : ℝ) * √h)) *
          (A * √q * √γ * √h) := by
        change (sigmaBar M c)⁻¹ * ((Q * √q * √(mass g)) * (A * √q * √γ * √h)) ≤ _
        rw [← mul_assoc ((sigmaBar M c)⁻¹)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass₁
            (show 0 ≤ Q * √q by positivity)) hsci)
          (show 0 ≤ (A * √q * √γ * √h) by positivity)
      _ = Q * √D * (1 + (N : ℝ)) ^ 2 * A * (√q * √q) * (h : ℝ) * (√h * √h) *
          ((sigmaBar M c)⁻¹ * (3 : ℝ) ^ (γ * L)) * √γ := by ring
      _ ≤ Q * √D * (1 + (N : ℝ)) ^ 2 * A * (√q * √q) * (h : ℝ) * (√h * √h) *
          (S * √γ) * √γ := by gcongr
      _ = _ := by
        rw [Real.mul_self_sqrt (by linarith : 0 ≤ q), Real.mul_self_sqrt (Nat.cast_nonneg h)]
        dsimp only [H]
        calc
          _ = Q * √D * (1 + (N : ℝ)) ^ 2 * S * A * (q * (√γ * √γ) * (h : ℝ) ^ 2) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hγ.le]
  have hm₀' : AEStronglyMeasurable Z₀ μ := hZ₀m
  have hm₁' : AEStronglyMeasurable Z₁ μ := hZ₁m
  have hm' : AEStronglyMeasurable (fun ω ↦ Y ω - (sigmaBar M c)⁻¹ * (Z₀ ω + Z₁ ω)) μ :=
    hYm.sub ((hm₀'.add hm₁').const_smul (sigmaBar M c)⁻¹)
  refine ⟨hm'.congr hX.symm, ?_⟩
  rw [eLpNorm'_congr_ae hX]
  refine (eLpNorm'_sub_scaled_add_le hYm hm₀' hm₁' hq1 (by positivity)).trans ?_
  rw [mul_add]
  refine (add_le_add hY (add_le_add hZ₀' hZ₁')).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsqrtH : √(h : ℝ) ≤ (h : ℝ) ^ 2 := (Real.sqrt_le_self_iff.2 (Or.inr hh1)).trans
    (le_self_pow₀ hh1 two_ne_zero)
  have hsquare : (√q * √γ) * (√q * √γ) = q * γ := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ q), Real.mul_self_sqrt (by positivity)]
  have hmain : B * (√q * √γ) * (d + A * √q * √γ * √h) ≤
      B * d * (√q * √γ) + B * A * (q * γ * (h : ℝ) ^ 2) := by
    calc
      _ = B * d * (√q * √γ) + B * A * ((√q * √γ) * (√q * √γ)) * √h := by ring
      _ = B * d * (√q * √γ) + B * A * (q * γ) * √h := by rw [hsquare]
      _ ≤ B * d * (√q * √γ) + B * A * (q * γ) * (h : ℝ) ^ 2 := by
        dsimp only [B, A]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hsqrtH (by positivity)) _
      _ = _ := by ring
  rw [← Real.sqrt_mul (by linarith : 0 ≤ q)] at hmain ⊢
  let R := √(q * γ)
  let T' := q * γ * (h : ℝ) ^ 2
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hT' : 0 ≤ T' := by dsimp only [T']; positivity
  change 2 * K * S * R + (B * R * (d + A * √q * √γ * √h) + H * A * T') ≤ C * (R + T')
  calc
    _ ≤ 2 * K * S * R + (B * d * R + B * A * T' + H * A * T') :=
      add_le_add_right (add_le_add_left hmain _) _
    _ = (2 * K * S + B * d) * R + (B + H) * A * T' := by ring
    _ ≤ C * (R + T') := by
      dsimp only [C]
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by
          have hp : 0 ≤ (B + H) * A := by dsimp only [A, B, H]; positivity
          linarith only [hp]) hR)
        (mul_le_mul_of_nonneg_right (by
          have hp : 0 ≤ 2 * K * S + B * d := by dsimp only [B]; positivity
          linarith only [hp]) hT')

end AnomalousScaling.TwoLevel
