module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.FirstOrder.Good.Good
import AnomalousScaling.FirstOrder.OneShellA.Add
import AnomalousScaling.FirstOrder.Shell.Forcing
import AnomalousScaling.FirstOrder.Shell.Whole
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.TwoLevel.ChainB.Identity
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport

/-!
# The second difference of one shell

Step 2 of the proof of Proposition `p.oneshell`(a) (`sections/13-first-order.tex:448-479`),
deterministically: for the fields `η₀`, `η₀ + j`, `η₀ - j` of a good family on one domain `V`
and the solutions `u₀`, `u₁`, `u₂` with the same affine datum `ξ`, the slope of
`u₁ + u₂ - 2 u₀` on a one-inner cube of the smallest scale is quadratic in the shell `j`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.TwoLevel (partitionForcing)
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

/-- **Step 2 of `p.oneshell`(a)**:
`|∇ℓ(u₁ + u₂ - 2u₀, U)| ≤ C (σ⁻¹ S)² h² (1 + γ^{-1/128} ς)² |ξ|`, where `S` is the size of the
shell `j` near `V = X + □_M`. -/
theorem osa_second (d : ℕ) [NeZero d] (hd : 2 ≤ d) {κ : ℝ} (hκ : 2 / 3 < κ) (hκ1 : κ < 1)
    (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar) {s : ℝ} (hs : 0 < s)
    (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 → ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ → 1 ≤ h →
      ∀ σ ν : ℝ, 0 < σ → 0 < ν → ∀ L' m : ℤ, m - L' = (j + 1) * h →
      ∀ (X : Fin 2 → Vec d) (M : Fin 2 → ℤ) (η : Fin 3 → Fin 2 → CoeffField d),
      (∀ b, ∃ w : Fin d → ℤ, X b = latticePt (L' - 2) w) → (∀ b, L' ≤ M b ∧ M b ≤ m) →
      (∀ a b, IsUniformlyElliptic (cube (X b) (M b)) (η a b)) →
      (∀ a b, ∀ᵐ y ∂volume.restrict (cube (X b) (M b)),
        symmPart (η a b y) = ν • (1 : Mat d)) →
      IsFoGood s σ L' (εbar / (2 * j * h)) (fun p : Fin 3 × Fin 2 ↦ X p.2) (fun p ↦ M p.2)
        (fun p ↦ η p.1 p.2) →
      ∀ (b : Fin 2) (J : ShellField d) (k : ℤ), L' < k → k ≤ M b →
      (∀ y, η 1 b y = η 0 b y + J y) → (∀ y, η 2 b y = η 0 b y - J y) →
      ∀ (ξ : Vec d) (u : Fin 3 → H1Function (cube (X b) (M b))),
      (∀ a, IsDivFormWeakSolutionOn (η a b) (cube (X b) (M b)) (u a) 0) →
      (∀ a, ∃ w : H10Function (cube (X b) (M b)), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦ (u a).toFun y - vecDot ξ y) →
      ∀ (z : Vec d), IsFoInner 1 L' (X b) (M b) z L' →
      ∀ hF : MemLp (fun y ↦ (u 1).toFun y + (u 2).toFun y - 2 * (u 0).toFun y) 2
          (volume.restrict (cube z L')),
        vecNorm (affineSlope (cube z L') (AnomalousScaling.TwoLevel.isBox_cube z L').affineDomain
            (hF.toLp _)) ≤
          C * (σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (X b) (M b))) J).toReal) ^ 2 *
            (h : ℝ) ^ 2 *
            (1 + γ ^ (-(1 / 128) : ℝ) * foSigma s σ L' m (fun p : Fin 3 × Fin 2 ↦ X p.2)
              (fun p ↦ M p.2) (fun p ↦ η p.1 p.2)) ^ 2 * vecNorm ξ := by
  have hNr : (1 : ℝ) ≤ Nstar := by exact_mod_cast (show 1 ≤ Nstar by lia)
  have hs2 : s ≤ 1 / 2 := by
    have := le_mul_of_one_le_right (show 0 ≤ s * 128 by positivity) hNr
    linarith only [this, hsN, hs]
  obtain ⟨Cg, εbar, hCg, hεbar, hεbar1, Hg⟩ := fo_good d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Cc, hCc, Hc⟩ := fo_shell_forcing_cube d hs hs2
  obtain ⟨Cw, hCw, Hw⟩ := fo_shell_forcing_whole d hs hs2
  set Cf := max Cc Cw with hCf
  have hCf0 : 0 < Cf := lt_max_of_lt_left hCc
  refine ⟨8 * Cg ^ 3 * Cf ^ 2, εbar, by positivity, hεbar, hεbar1, ?_⟩
  intro γ hγ hγ256 h hh hh1 σ ν hσ hν L' m hm X M η hX hM hη hsymm hgood b J k hk hkM h1 h2
    ξ u hu hbc z hz hF
  have H := fun a : Fin 3 ↦ Hg γ hγ hγ256 h hh σ ν hσ hν L' m hm
    (fun p : Fin 3 × Fin 2 ↦ X p.2) (fun p ↦ M p.2) (fun p ↦ η p.1 p.2)
    (fun p ↦ hX p.2) (fun p ↦ hM p.2) (fun p ↦ hη p.1 p.2) (fun p ↦ hsymm p.1 p.2) hgood (a, b)
  set ς := foSigma s σ L' m (fun p : Fin 3 × Fin 2 ↦ X p.2) (fun p ↦ M p.2)
    (fun p ↦ η p.1 p.2) with hς
  have hς0 : 0 ≤ ς := foSigma_nonneg hs ..
  set Γ : ℝ := 1 + γ ^ (-(1 / 128) : ℝ) * ς with hΓ
  have hΓ1 : 1 ≤ Γ := le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hγ.le _) hς0)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hhΓ : (1 : ℝ) ≤ h * Γ := one_le_mul_of_one_le_of_one_le hhr hΓ1
  have hVc : IsOpenBoundedConvexDomain (cube (X b) (M b)) := (compare_cube_domain _ _).1
  have : IsFiniteMeasure (volumeMeasureOn (cube (X b) (M b))) :=
    hVc.isSobolevRegularDomain.2.isFiniteMeasure_restrict_volume
  set S : ℝ := (Root.shellSize 0 k (foNbhd k (cube (X b) (M b))) J).toReal with hS
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hbdd : Bornology.IsBounded (foNbhd k (cube (X b) (M b))) :=
    (hVc.isBoundedDomain.isBounded).add
      (Bornology.IsBounded.pi fun _ ↦ Metric.isBounded_Ioo _ _)
  have hsize : ∀ y t, cube y t ⊆ (cube (X b) (M b)) →
      (Root.shellSize 0 k (foNbhd k (cube y t)) J).toReal ≤ S := fun y t hsub ↦
    ENNReal.toReal_mono (AnomalousScaling.TwoLevel.chain_shellSize_ne_top k J hbdd)
      (mul_le_mul' le_rfl (biSup_mono fun _ hx ↦ Set.add_subset_add_right hsub hx))
  have hξ : 0 ≤ vecNorm ξ := vecNorm_nonneg ξ
  -- the amplitude of `G(φ)`, from bounds on `B̄_φ` and on `B_φ` of the `r`-inner cubes
  have hamp : ∀ (φ : H1Function (cube (X b) (M b))) (r : ℕ) (B : ℝ), 0 ≤ B →
      foBbar s (X b) (M b) k φ.toFun ≤ ENNReal.ofReal B →
      (∀ y l, IsFoInner r L' (X b) (M b) y l →
        foB s (X b) (M b) k y l φ.toFun ≤ ENNReal.ofReal B) →
      HasFoAmplitude σ s (Cf * σ⁻¹ * S * B) (X b) (M b) k
          (partitionForcing J k (X b) (M b) φ.toFun) ∧
        ∀ y l, IsFoInner r L' (X b) (M b) y l → HasFoAmplitude σ s (Cf * σ⁻¹ * S * B) y l k
          (partitionForcing J k (X b) (M b) φ.toFun) := by
    intro φ r B hB hbar hin
    have mono : ∀ {θ θ' : ℝ} {y : Vec d} {l : ℤ} {g : Vec d → Vec d},
        HasFoAmplitude σ s θ y l k g → θ ≤ θ' → HasFoAmplitude σ s θ' y l k g :=
      fun h hle ↦ ⟨h.1, h.2.1, h.2.2.1.trans hle, fun hk ↦ (h.2.2.2 hk).trans hle⟩
    refine ⟨mono (Hw (X b) (M b) k hkM φ J σ hσ) ?_,
      fun y l hy ↦ mono (Hc (X b) (M b) k hkM φ J σ hσ y l hy.1.2.2.2).2 ?_⟩
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (inv_nonneg.2 hσ.le)) hS0)
        (ENNReal.toReal_le_of_le_ofReal hB hbar) ENNReal.toReal_nonneg (by positivity)
    · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (inv_nonneg.2 hσ.le)) (hsize y l hy.1.2.2.2) ENNReal.toReal_nonneg (by positivity))
        (ENNReal.toReal_le_of_le_ofReal hB (hin y l hy)) ENNReal.toReal_nonneg (by positivity)
  -- the `H¹₀` representatives
  choose w hw using hbc
  set ℓ := H1Function.affineOnIsSobolevRegularDomain hVc.isSobolevRegularDomain ξ with hℓ
  have hℓfun : ∀ y, ℓ.toFun y = vecDot ξ y := fun y ↦
    H1Function.affineOnIsSobolevRegularDomain_apply hVc.isSobolevRegularDomain ξ y
  have hwg : ∀ a, (w a).toH1Function.grad =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦ (u a).grad y - ξ := by
    intro a
    have h : (w a).toH1Function.toFun =ᵐ[volume.restrict (cube (X b) (M b))] (u a - ℓ).toFun := by
      filter_upwards [hw a] with y hy
      rw [hy, H1Function.sub_toFun]
      exact congrArg ((u a).toFun y - ·) (hℓfun y).symm
    filter_upwards [Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hVc.isOpen h] with y hy
    rw [hy, H1Function.sub_grad]
    exact congrArg ((u a).grad y - ·)
      (H1Function.affineOnIsSobolevRegularDomain_grad hVc.isSobolevRegularDomain ξ y)
  have hflux : ∀ (a : CoeffField d), IsUniformlyElliptic (cube (X b) (M b)) a → ∀ (F : H1Function (cube (X b) (M b)))
      (φ : H10Function (cube (X b) (M b))), Integrable (fun y ↦ vecDot (matVecMul (a y) (F.grad y))
        (φ.toH1Function.grad y)) (volume.restrict (cube (X b) (M b))) := fun a ha F φ ↦
    integrable_finsetSum _ fun i _ ↦
      (MemLp.eval (compare_memVectorL2_flux ha F.grad_memVectorL2) i).integrable_mul
        (MemLp.eval φ.toH1Function.grad_memVectorL2 i)
  -- `∫ η_0 ∇u_a ⋅ ∇φ = ∓ ∫ J ∇u_a ⋅ ∇φ`
  have hJ : ∀ (a : Fin 3) (c : ℝ), (∀ y, η a b y = η 0 b y + c • J y) → ∀ φ : H10Function (cube (X b) (M b)),
      Integrable (fun y ↦ vecDot (matVecMul (J y) ((u a).grad y)) (φ.toH1Function.grad y))
          (volume.restrict (cube (X b) (M b))) ∧
        c ≠ 0 → ∫ y in (cube (X b) (M b)), vecDot (matVecMul (η 0 b y) ((u a).grad y)) (φ.toH1Function.grad y) =
          -(c * ∫ y in (cube (X b) (M b)), vecDot (matVecMul (J y) ((u a).grad y)) (φ.toH1Function.grad y)) := by
    intro a c hc φ ⟨hint, _⟩
    have hsol := hu a φ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hsol
    have he : (fun y ↦ vecDot (matVecMul (η a b y) ((u a).grad y)) (φ.toH1Function.grad y)) =
        fun y ↦ vecDot (matVecMul (η 0 b y) ((u a).grad y)) (φ.toH1Function.grad y) +
          c * vecDot (matVecMul (J y) ((u a).grad y)) (φ.toH1Function.grad y) := by
      funext y
      have hm : matVecMul (η 0 b y + c • J y) ((u a).grad y) =
          matVecMul (η 0 b y) ((u a).grad y) + c • matVecMul (J y) ((u a).grad y) :=
        (Matrix.add_mulVec _ _ _).trans (congrArg _ (Matrix.smul_mulVec _ _ _))
      rw [hc, hm]
      simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [he, integral_add (hflux _ (hη 0 b) _ _) (hint.const_mul c), integral_const_mul] at hsol
    exact eq_neg_of_add_eq_zero_left hsol
  have hJint : ∀ (F : H1Function (cube (X b) (M b))) (φ : H10Function (cube (X b) (M b))), Integrable (fun y ↦
      vecDot (matVecMul (J y) (F.grad y)) (φ.toH1Function.grad y)) (volume.restrict (cube (X b) (M b))) := by
    intro F φ
    refine ((hflux _ (hη 1 b) F φ).sub (hflux _ (hη 0 b) F φ)).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hm : matVecMul (η 0 b y + J y) (F.grad y) =
        matVecMul (η 0 b y) (F.grad y) + matVecMul (J y) (F.grad y) := Matrix.add_mulVec _ _ _
    simp only [Pi.sub_apply, h1, hm, vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      add_sub_cancel_left]
  have hu1 := fun φ : H10Function (cube (X b) (M b)) ↦
    hJ 1 1 (fun y ↦ by rw [h1, one_smul]) φ ⟨hJint _ _, one_ne_zero⟩
  have hu2 := fun φ : H10Function (cube (X b) (M b)) ↦
    hJ 2 (-1) (fun y ↦ by rw [h2, neg_one_smul, sub_eq_add_neg]) φ
      ⟨hJint _ _, neg_ne_zero.2 one_ne_zero⟩
  have hu0 : ∀ φ : H10Function (cube (X b) (M b)), ∫ y in (cube (X b) (M b)), vecDot (matVecMul (η 0 b y) ((u 0).grad y))
      (φ.toH1Function.grad y) = 0 := fun φ ↦ by
    have h := hu 0 φ
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using h
  -- the equation of a combination of the `u_a`
  have heq : ∀ (Ψ : H10Function (cube (X b) (M b))) (c : Fin 3 → ℝ),
      (Ψ.toH1Function.grad =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦ ∑ a, c a • (u a).grad y) →
      ∀ φ : H10Function (cube (X b) (M b)), ∫ y in (cube (X b) (M b)), vecDot (matVecMul (η 0 b y) (Ψ.toH1Function.grad y))
          (φ.toH1Function.grad y) =
        ∑ a, c a * ∫ y in (cube (X b) (M b)), vecDot (matVecMul (η 0 b y) ((u a).grad y))
          (φ.toH1Function.grad y) := by
    intro Ψ c hΨ φ
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun a _ ↦ (hflux _ (hη 0 b) (u a) φ).const_mul (c a)]
    refine integral_congr_ae (hΨ.mono fun y hy ↦ ?_)
    have hm : matVecMul (η 0 b y) (∑ a, c a • (u a).grad y) =
        ∑ a, c a • matVecMul (η 0 b y) ((u a).grad y) :=
      (Matrix.mulVec_sum _ _ _).trans (Finset.sum_congr rfl fun a _ ↦ Matrix.mulVec_smul _ _ _)
    simp only [hy, hm]
    simp only [vecDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  -- the forcing of `G(φ)` against `∇φ`
  have hG : ∀ (F : H1Function (cube (X b) (M b))) (c : Fin 3 → ℝ),
      (F.grad =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦ ∑ a, c a • (u a).grad y) →
      ∀ φ : H10Function (cube (X b) (M b)), ∫ y in (cube (X b) (M b)), vecDot (partitionForcing J k (X b) (M b) F.toFun y)
          (φ.toH1Function.grad y) =
        ∑ a, c a * ∫ y in (cube (X b) (M b)), vecDot (matVecMul (J y) ((u a).grad y))
          (φ.toH1Function.grad y) := by
    intro F c hF' φ
    rw [← (AnomalousScaling.TwoLevel.two_chain_forcing_div J k (X b) (M b) F φ).1]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun a _ ↦ (hJint (u a) φ).const_mul (c a)]
    refine integral_congr_ae (hF'.mono fun y hy ↦ ?_)
    have hm : matVecMul (J y) (∑ a, c a • (u a).grad y) =
        ∑ a, c a • matVecMul (J y) ((u a).grad y) :=
      (Matrix.mulVec_sum _ _ _).trans (Finset.sum_congr rfl fun a _ ↦ Matrix.mulVec_smul _ _ _)
    simp only [hy, hm]
    simp only [vecDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have gsub : ∀ (p q : H10Function (cube (X b) (M b))) (y : Vec d),
      (p - q).toH1Function.grad y = p.toH1Function.grad y - q.toH1Function.grad y := by
    intro p q y
    change p.toH1Function.grad y + (-q.toH1Function).grad y = _
    rw [H1Function.neg_grad]
    exact (sub_eq_add_neg _ _).symm
  have fsub : ∀ (p q : H10Function (cube (X b) (M b))) (y : Vec d),
      (p - q).toH1Function.toFun y = p.toH1Function.toFun y - q.toH1Function.toFun y := by
    intro p q y
    change p.toH1Function.toFun y + (-q.toH1Function).toFun y = _
    rw [H1Function.neg_toFun]
    exact (sub_eq_add_neg _ _).symm
  set Ψp := w 1 - w 0 with hΨp
  set Ψm := w 0 - w 2 with hΨm
  have hgp : Ψp.toH1Function.grad =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦
      ∑ a, (![-1, 1, 0] : Fin 3 → ℝ) a • (u a).grad y := by
    filter_upwards [hwg 0, hwg 1] with y h0 h1'
    rw [hΨp, gsub]
    rw [h0, h1']
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    module
  have hgm : Ψm.toH1Function.grad =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦
      ∑ a, (![1, 0, -1] : Fin 3 → ℝ) a • (u a).grad y := by
    filter_upwards [hwg 0, hwg 2] with y h0 h2'
    rw [hΨm, gsub]
    rw [h0, h2']
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    module
  have hvaleq : ∀ F : H1Function (cube (X b) (M b)), (F.toFun =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦ (u 1).toFun y -
      (u 2).toFun y) → F.grad =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦
        ∑ a, (![0, 1, -1] : Fin 3 → ℝ) a • (u a).grad y := by
    intro F hF'
    have h : F.toFun =ᵐ[volume.restrict (cube (X b) (M b))] (u 1 - u 2).toFun := by
      rw [H1Function.sub_toFun]
      exact hF'
    filter_upwards [Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hVc.isOpen h] with y hy
    rw [hy, H1Function.sub_grad]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    module
  -- step A: the first differences
  set θ₁ : ℝ := Cf * σ⁻¹ * S * (Cg * vecNorm ξ) with hθ₁
  have hθ₁0 : 0 ≤ θ₁ := by positivity
  have hfirst : ∀ (Ψ : H10Function (cube (X b) (M b))) (a : Fin 3),
      (∀ φ : H10Function (cube (X b) (M b)), ∫ y in (cube (X b) (M b)), vecDot (matVecMul (η 0 b y) (Ψ.toH1Function.grad y))
          (φ.toH1Function.grad y) =
        -∫ y in (cube (X b) (M b)), vecDot (partitionForcing J k (X b) (M b) (u a).toFun y)
          (φ.toH1Function.grad y)) →
      foBbar s (X b) (M b) k Ψ.toH1Function.toFun ≤ ENNReal.ofReal (Cg * θ₁) ∧
        ∀ y l, IsFoInner 2 L' (X b) (M b) y l →
          foB s (X b) (M b) k y l Ψ.toH1Function.toFun ≤
            ENNReal.ofReal (Cg * θ₁ * h * Γ) := by
    intro Ψ a hΨ
    obtain ⟨hb, -, -, hb3⟩ := ((H a).2 k hk hkM).1 ξ (u a) (hu a) ⟨w a, hw a⟩
    have hA := hamp (u a) 3 (Cg * vecNorm ξ) (by positivity)
      (le_add_self.trans hb) fun y l hy ↦ (hb3 y l hy).1
    have hc := ((H 0).2 k hk hkM).2 3 (Or.inr rfl) θ₁
      (partitionForcing J k (X b) (M b) (u a).toFun) Ψ hΨ hA.1 hA.2
    refine ⟨le_add_self.trans hc.1, fun y l hy ↦ ?_⟩
    have hy3 : IsFoInner 3 L' (X b) (M b) y l :=
      isFoInner_of (by norm_num) hy.1.1 hy.2.1 hy.1.2.2.1
        (hy.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_three _)))
    have hmem : MemLp Ψ.toH1Function.toFun 2 (volume.restrict (cube y l)) :=
      Ψ.toH1Function.memL2.mono_measure (Measure.restrict_mono hy.1.2.2.2 le_rfl)
    exact le_add_self.trans ((hc.2.2 y l hy3 hmem).2 hy)
  have hp := hfirst Ψp 1 fun φ ↦ by
    rw [heq Ψp _ hgp, hG (u 1) (![0, 1, 0]) (Filter.Eventually.of_forall fun y ↦ by
      simp [Fin.sum_univ_three]) φ]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hu0, hu1]
    ring
  have hq := hfirst Ψm 2 fun φ ↦ by
    rw [heq Ψm _ hgm, hG (u 2) (![0, 0, 1]) (Filter.Eventually.of_forall fun y ↦ by
      simp [Fin.sum_univ_three]) φ]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hu0, hu2]
    ring
  -- step B: the second difference
  set Φ : H1Function (cube (X b) (M b)) := Ψp.toH1Function + Ψm.toH1Function with hΦ
  have hΦfun : Φ.toFun = fun y ↦ Ψp.toH1Function.toFun y + Ψm.toH1Function.toFun y := by
    rw [hΦ, H1Function.add_toFun]
  have hval : ∀ a c : Fin 3, (w a - w c).toH1Function.toFun =ᵐ[volume.restrict (cube (X b) (M b))]
      fun y ↦ (u a).toFun y - (u c).toFun y := fun a c ↦ by
    filter_upwards [hw a, hw c] with y ha hc
    rw [fsub]
    rw [ha, hc]
    ring
  have hΦae : Φ.toFun =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦ (u 1).toFun y - (u 2).toFun y := by
    rw [hΦfun]
    filter_upwards [hval 1 0, hval 0 2] with y ha hc
    rw [hΨp, hΨm, ha, hc]
    ring
  set θ₂ : ℝ := Cf * σ⁻¹ * S * (8 * Cg * θ₁ * h * Γ) with hθ₂
  have hB2 : 0 ≤ 8 * Cg * θ₁ * h * Γ := by positivity
  have hbarΦ : foBbar s (X b) (M b) k Φ.toFun ≤ ENNReal.ofReal (8 * Cg * θ₁ * h * Γ) := by
    rw [hΦfun]
    refine (foBbar_add_le s (X b) (M b) k Ψp.toH1Function.memL2 Ψm.toH1Function.memL2).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add hp.1 hq.1)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := le_mul_of_one_le_right (show 0 ≤ 8 * Cg * θ₁ by positivity) hhΓ
    exact le_of_eq_of_le (by ring) (h.trans_eq (by ring))
  have hinΦ : ∀ y l, IsFoInner 2 L' (X b) (M b) y l →
      foB s (X b) (M b) k y l Φ.toFun ≤ ENNReal.ofReal (8 * Cg * θ₁ * h * Γ) := fun y l hy ↦ by
    rw [hΦfun]
    refine (foB_add_le s (X b) (M b) k y l Ψp.toH1Function.memL2 Ψm.toH1Function.memL2).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add (hp.2 y l hy) (hq.2 y l hy))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : 0 ≤ 4 * Cg * θ₁ * h * Γ := by positivity
    linear_combination h
  have hA := hamp Φ 2 _ hB2 hbarΦ hinΦ
  have hv : ∀ φ : H10Function (cube (X b) (M b)), ∫ y in (cube (X b) (M b)), vecDot (matVecMul (η 0 b y)
        ((Ψp - Ψm).toH1Function.grad y)) (φ.toH1Function.grad y) =
      -∫ y in (cube (X b) (M b)), vecDot (partitionForcing J k (X b) (M b) Φ.toFun y)
        (φ.toH1Function.grad y) := fun φ ↦ by
    have hg : (Ψp - Ψm).toH1Function.grad =ᵐ[volume.restrict (cube (X b) (M b))] fun y ↦
        ∑ a, (![-2, 1, 1] : Fin 3 → ℝ) a • (u a).grad y := by
      filter_upwards [hgp, hgm] with y ha hc
      rw [gsub]
      rw [ha, hc]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      module
    rw [heq _ _ hg, hG Φ _ (hvaleq Φ hΦae) φ]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hu0, hu1, hu2]
    ring
  have hc := ((H 0).2 k hk hkM).2 2 (Or.inl rfl) θ₂
    (partitionForcing J k (X b) (M b) Φ.toFun) (Ψp - Ψm) hv hA.1 hA.2
  have hz2 : IsFoInner 2 L' (X b) (M b) z L' :=
    isFoInner_of (by norm_num) hz.1.1 hz.2.1 hz.1.2.2.1
      (hz.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_three _)))
  have hmem : MemLp (Ψp - Ψm).toH1Function.toFun 2 (volume.restrict (cube z L')) :=
    (Ψp - Ψm).toH1Function.memL2.mono_measure (Measure.restrict_mono hz.1.2.2.2 le_rfl)
  have hfin := (hc.2.2 z L' hz2 hmem).1
  have heL : hF.toLp _ = hmem.toLp _ := by
    refine MemLp.toLp_congr hF hmem (ae_restrict_of_ae_restrict_of_subset hz.1.2.2.2 ?_)
    filter_upwards [hval 1 0, hval 0 2] with y ha hc
    rw [fsub]
    rw [hΨp, hΨm, ha, hc]
    ring
  rw [heL]
  refine le_trans ?_ (hfin.trans_eq ?_)
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_left (mul_nonneg
      (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _))) ?_
    exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))
  · rw [hθ₂, hθ₁]
    ring

end AnomalousScaling.FirstOrder
